"""`pia fibres` for gdb and lldb: the coroutines of a stopped Pia program.

    (gdb)  source tools/debug/pia_fibres.py
    (lldb) command script import tools/debug/pia_fibres.py

    pia fibres        lists the coroutines, each with its state, the function
                      it runs and the line it waits at
    pia fibre 2       makes the second one's stack the one `bt`, `frame` and
                      `info locals` (`frame variable`) see
    pia fibre off     goes back to the thread's own stack

A coroutine of Pia.Coro (ADR 0119) runs on a stack of its own, so a suspended
one has all its frames in memory, and its registers in the context the switch
left (lib/Pia/Coro/Switch.pia). Its words start with the ones `sign` writes
in lib/Pia/Coro.pia: a mark, their own address and the block's size.

The program keeps no list of its coroutines, which would cost every one of
them. They are found where their stacks are: in the used part of the default
heap of u64 (lib/Pia/Mem/Heap.pia), or, for a stack too large for its tiers,
at the start of a mapping. Nothing is written to the program and no code of
it is run, so this works on a core file too.

A kind of coroutine is a reader: a function in READERS that takes the target
and gives its Fibres. Each debugger is a Target (memory, symbols, frames) and
the commands on it.
"""

import struct

MARK = b"PiaCoro1"
# The words of a coroutine, as lib/Pia/Coro.pia lays them out.
RESUMER, OWN, STATE, SIGN, WORDS = 0, 8, 16, 17, 24
STATES = {0: "suspended", 1: "ended", 2: "cancelled"}
HEAP = "__pia_static_Pia$Mem$Heap$typed.default_usize_"
# A tier of the heap: its slab's bytes, then after 14 words how many spans it
# has and how many of them were ever used. A span is 64 units.
TIERS, TIER, SPANS, USED = 4, 19, 14, 15
UNITS = (8, 512, 32768, 2097152)
# The context's words: the stack pointer, the frame pointer, the register
# LLVM may keep a base pointer in, and the address to go on at.
REGISTERS = {
    "x86_64": ("rsp", "rbp", "rbx", "rip"),
    "arm64": ("sp", "x29", "x19", "pc"),
}
# Files whose frames are how a coroutine waits, not where.
INSIDE = ("lib/Pia/Coro.pia", "lib/Pia/Coro/Switch.pia")


class PiaError(Exception):
    pass


class Fibre:
    """One coroutine: where its words are, its state, its stack and the
    registers it goes on with, which a kind with no stack leaves None."""

    def __init__(self, kind, address, state, stack=None, registers=None):
        self.kind = kind
        self.address = address
        self.state = state
        self.stack = stack
        self.registers = registers

    def waits(self):
        """Whether it has frames of its own to show."""
        return self.registers is not None and \
            self.state not in ("ended", "cancelled")


def words(target, at, n):
    return struct.unpack("<%dQ" % n, target.read(at, 8 * n))


def heap_ranges(target):
    """The parts of u64's default heap that may hold blocks."""
    at = target.symbol(HEAP)
    if at is None:
        return
    made, *rest = words(target, at, 2 + TIERS * TIER)
    if made != 1:
        return
    for t in range(TIERS):
        tier = rest[1 + t * TIER:][:TIER]
        base, size, spans, used = tier[0], tier[1], tier[SPANS], tier[USED]
        if size != spans * 64 * UNITS[t] or used > spans:
            raise PiaError(
                "this program's heap is laid out in a way pia_fibres.py does "
                "not know; use the one that came with the piac that built it")
        # A tier is unmapped when it holds nothing.
        if used:
            yield base, used * 64 * UNITS[t]


def signed(target, at):
    """The coroutine whose words are at `at`, or None."""
    try:
        w = words(target, at, WORDS)
    except PiaError:
        return None
    if struct.pack("<Q", w[SIGN]) != MARK or w[SIGN + 1] != at:
        return None
    return Fibre("stack", at, STATES.get(w[STATE], "in an unknown state"),
                 (at + 8 * WORDS, at + 8 * w[SIGN + 2]), w[OWN:OWN + 4])


def stackful(target):
    """The coroutines of Pia.Coro."""
    found = {}
    for base, size in heap_ranges(target):
        for at in target.find(MARK, base, size):
            f = signed(target, at - 8 * SIGN)
            if f:
                found[f.address] = f
    # A stack over 128 MiB has a mapping of its own.
    for base in target.mappings():
        if base not in found:
            f = signed(target, base)
            if f:
                found[f.address] = f
    fibres = [found[a] for a in sorted(found)]
    # The context of one that runs is from before it was last resumed. A
    # thread's stack pointer is in its stack, or, where it resumed another
    # and waits for that one, the other's first context is.
    now = set(target.stack_pointers())
    for f in fibres:
        lo, hi = f.stack
        if any(lo <= sp < hi for sp in now):
            f.state, f.registers = "running", None
    waits = {}
    for f in fibres:
        if f.state == "running":
            waits[f.address] = words(target, f.address, 4)
    grew = True
    while grew:
        grew = False
        for f in fibres:
            if f.state == "suspended":
                for other in list(waits.values()):
                    if f.stack[0] <= other[0] < f.stack[1]:
                        f.state, f.registers = "resuming another", other
                        waits[f.address] = words(target, f.address, 4)
                        grew = True
    return fibres


READERS = [stackful]


def fibres(target):
    return [f for reader in READERS for f in reader(target)]


def inside(path):
    return path is not None and path.replace("\\", "/").endswith(INSIDE)


def place(target, f):
    """The function a coroutine runs and where it is, from its frames."""
    if f.state == "running":
        return "on a thread's stack now"
    if not f.waits():
        return ""
    frames = [(n, p, l) for n, p, l in target.frames(f)
              if p is not None and not inside(p)]
    if not frames:
        return "not started, or built without -g"
    name, path, line = frames[0]
    return "in %s at %s:%d" % (name, path.rsplit("/", 1)[-1], line)


def listing(target):
    found = fibres(target)
    if not found:
        return ["No coroutines."]
    out = []
    for i, f in enumerate(found, 1):
        out.append("%3d  0x%x  %-9s  %s" % (i, f.address, f.state,
                                            place(target, f)))
    return [line.rstrip() for line in out]


def chosen(target, arg):
    """The coroutine `arg` names, by its number in the list or its address,
    or None for `off`."""
    arg = arg.strip()
    if arg == "off":
        return None
    found = fibres(target)
    try:
        n = int(arg, 0)
    except ValueError:
        raise PiaError("usage: pia fibre <number from 'pia fibres'>, or off")
    for i, f in enumerate(found, 1):
        if n in (i, f.address):
            if not f.waits():
                raise PiaError("coroutine %d is %s, so it has no stack of its "
                               "own to show" % (i, f.state)
                               if f.state != "running" else
                               "coroutine %d is running: its frames are on "
                               "the thread that runs it" % i)
            return f
    raise PiaError("there is no coroutine %s; 'pia fibres' lists them" % arg)


try:
    import gdb
except ImportError:
    gdb = None
try:
    import lldb
except ImportError:
    lldb = None


if gdb:
    from gdb.unwinder import Unwinder, register_unwinder

    class Id:
        def __init__(self, sp, pc):
            self.sp, self.pc = sp, pc

    class Fibres(Unwinder):
        """Makes the chosen coroutine's innermost frame the caller of frame
        0, so gdb unwinds the rest by its debug info."""

        def __init__(self):
            super().__init__("pia fibres")
            self.fibre = None

        def __call__(self, pending):
            if self.fibre is None or pending.level() != 0:
                return None
            names = registers()
            long = gdb.lookup_type("unsigned long")
            # gdb stops at a caller whose stack is below its callee's, so
            # frame 0 says it is just below the coroutine's innermost frame.
            info = pending.create_unwind_info(
                Id(gdb.Value(self.fibre.registers[0] - 16).cast(long),
                   pending.read_register(names[3])))
            for name, value in zip(names, self.fibre.registers):
                info.add_saved_register(name, gdb.Value(value).cast(long))
            return info

    unwinder = Fibres()
    register_unwinder(None, unwinder, replace=True)

    def registers():
        name = gdb.selected_inferior().architecture().name()
        if "x86-64" in name:
            return REGISTERS["x86_64"]
        if "aarch64" in name:
            return REGISTERS["arm64"]
        raise PiaError("pia fibres does not know the registers of " + name)

    class Target:
        def read(self, at, n):
            try:
                return bytes(gdb.selected_inferior().read_memory(at, n))
            except gdb.MemoryError:
                raise PiaError("no memory at 0x%x" % at)

        def symbol(self, name):
            try:
                return int(gdb.parse_and_eval("(unsigned long)&'%s'" % name))
            except gdb.error:
                return None

        def find(self, what, at, size):
            end = at + size
            while at < end:
                try:
                    hit = gdb.selected_inferior().search_memory(
                        at, end - at, what)
                except gdb.error:
                    return
                if hit is None:
                    return
                yield hit
                at = hit + len(what)

        def mappings(self):
            try:
                lines = gdb.execute("info proc mappings", to_string=True)
            except gdb.error:
                return []
            out = []
            for line in lines.splitlines():
                f = line.split()
                # Anonymous ones only: start, end, size, offset, permissions.
                if len(f) == 5 and f[0].startswith("0x") and "w" in f[4]:
                    out.append(int(f[0], 16))
            return out

        def stack_pointers(self):
            name, here = registers()[0], gdb.selected_thread()
            for t in gdb.selected_inferior().threads():
                t.switch()
                yield int(gdb.newest_frame().read_register(name)) % 2**64
            here.switch()

        def frames(self, f):
            before = unwinder.fibre
            show(f)
            try:
                frame = gdb.newest_frame().older()
                while frame is not None and frame.is_valid():
                    sal = frame.find_sal()
                    path = sal.symtab.fullname() if sal.symtab else None
                    yield frame.name(), path, sal.line
                    frame = frame.older()
            finally:
                show(before)

    def show(fibre):
        unwinder.fibre = fibre
        gdb.invalidate_cached_frames()

    def resumed(_):
        unwinder.fibre = None

    gdb.events.cont.connect(resumed)

    def command(run):
        def invoke(self, arg, from_tty):
            if gdb.selected_thread() is None:
                raise gdb.GdbError("The program is not being run.")
            try:
                run(arg)
            except PiaError as e:
                raise gdb.GdbError(str(e))
        return invoke

    def list_them(arg):
        before = unwinder.fibre
        show(None)
        try:
            print("\n".join(listing(Target())))
        finally:
            show(before)

    def choose(arg):
        show(None)
        f = chosen(Target(), arg)
        show(f)
        if f:
            print("Frame 0 is the thread's; from frame 1 on is the "
                  "coroutine at 0x%x." % f.address)
            level = 1
            for i, (_, path, _) in enumerate(Target().frames(f), 1):
                if path is not None and not inside(path):
                    level = i
                    break
            gdb.execute("frame %d" % level)

    class Pia(gdb.Command):
        """Commands for Pia programs."""

        def __init__(self):
            super().__init__("pia", gdb.COMMAND_STACK, prefix=True)

    class PiaFibres(gdb.Command):
        """List the coroutines, with the function each runs and its line."""

        def __init__(self):
            super().__init__("pia fibres", gdb.COMMAND_STACK)

        invoke = command(list_them)

    class PiaFibre(gdb.Command):
        """Show a coroutine's stack: pia fibre <number>, or off."""

        def __init__(self):
            super().__init__("pia fibre", gdb.COMMAND_STACK)

        invoke = command(choose)

    Pia()
    PiaFibres()
    PiaFibre()


if lldb:
    # lldb shows a stack that is no thread's through an operating system
    # plug-in, which adds threads to the ones it finds. lldb loads this file
    # a second time for that, so what the commands chose is kept on `lldb`,
    # with the debuggers that have the commands.
    SETTING = "target.process.python-os-plugin-path"
    DWARF = {"x86_64": (7, 6, 3, 16), "arm64": (31, 29, 19, 32)}
    GENERIC = ("sp", "fp", None, "pc")
    if not hasattr(lldb, "pia_shown"):
        lldb.pia_shown = (None, [])
        lldb.pia_commands = set()

    def architecture(target):
        name = target.GetTriple().split("-")[0]
        name = {"aarch64": "arm64", "arm64e": "arm64"}.get(name, name)
        if name not in REGISTERS:
            raise PiaError("pia fibres does not know the registers of " + name)
        return name

    class OperatingSystemPlugIn:
        def __init__(self, process):
            self.process = process
            self.arch = architecture(process.GetTarget())

        def get_register_info(self):
            registers = []
            for i, name in enumerate(REGISTERS[self.arch]):
                r = {"name": name, "bitsize": 64, "offset": 8 * i,
                     "encoding": "uint", "format": "hex", "set": 0,
                     "ehframe": DWARF[self.arch][i],
                     "dwarf": DWARF[self.arch][i]}
                if GENERIC[i]:
                    r["generic"] = GENERIC[i]
                registers.append(r)
            return {"sets": ["General Purpose Registers"],
                    "registers": registers}

        def get_thread_info(self):
            stop, shown = lldb.pia_shown
            if stop != self.process.GetStopID():
                return []
            return [{"tid": f.address, "name": "coroutine",
                     "queue": "", "state": "stopped", "stop_reason": "none"}
                    for f in shown]

        def get_register_data(self, tid):
            for f in lldb.pia_shown[1]:
                if f.address == tid:
                    return struct.pack("<4Q", *f.registers)
            return None

    class LldbTarget:
        def __init__(self, debugger):
            self.debugger = debugger
            self.target = debugger.GetSelectedTarget()
            self.process = self.target.GetProcess()
            if self.process.GetState() not in (lldb.eStateStopped,
                                               lldb.eStateCrashed,
                                               lldb.eStateSuspended):
                raise PiaError("the program is not stopped")

        def show(self, shown):
            """Makes the coroutines in `shown` threads, and only them."""
            lldb.pia_shown = (self.process.GetStopID(), shown)
            self.debugger.HandleCommand("settings clear " + SETTING)
            if shown:
                self.debugger.HandleCommand(
                    'settings set %s "%s"' % (SETTING, __file__))

        def read(self, at, n):
            error = lldb.SBError()
            data = self.process.ReadMemory(at, n, error)
            if not error.Success() or len(data) != n:
                raise PiaError("no memory at 0x%x" % at)
            return data

        def symbol(self, name):
            for c in self.target.FindSymbols(name):
                at = c.GetSymbol().GetStartAddress().GetLoadAddress(
                    self.target)
                if at != lldb.LLDB_INVALID_ADDRESS:
                    return at
            return None

        def find(self, what, at, size):
            # In pieces, each with the next one's first bytes.
            step = 1 << 22
            for start in range(at, at + size, step):
                n = min(step + len(what) - 1, at + size - start)
                try:
                    data = self.read(start, n)
                except PiaError:
                    continue
                i = data.find(what)
                while i >= 0:
                    yield start + i
                    i = data.find(what, i + 1)

        def mappings(self):
            regions = self.process.GetMemoryRegions()
            info = lldb.SBMemoryRegionInfo()
            for i in range(regions.GetSize()):
                if regions.GetMemoryRegionAtIndex(i, info) and \
                        info.IsWritable():
                    yield info.GetRegionBase()

        def stack_pointers(self):
            shown = {f.address for f in lldb.pia_shown[1]}
            return [t.GetFrameAtIndex(0).GetSP() for t in self.process
                    if t.GetThreadID() not in shown]

        def frames(self, f):
            thread = self.process.GetThreadByID(f.address)
            for frame in thread:
                entry = frame.GetLineEntry()
                spec = entry.GetFileSpec()
                path = spec.fullpath if spec.IsValid() else None
                yield frame.GetFunctionName(), path, entry.GetLine()

    def on_lldb(run):
        def command(debugger, arg, result, _):
            try:
                target = LldbTarget(debugger)
                run(target, arg, result)
            except PiaError as e:
                result.SetError(str(e))
        return command

    def list_in(target, arg, result):
        here = target.process.GetSelectedThread().GetThreadID()
        before = lldb.pia_shown[1]
        target.show([f for f in fibres(target) if f.waits()])
        try:
            result.PutCString("\n".join(listing(target)))
        finally:
            target.show(before)
            target.process.SetSelectedThreadByID(here)

    def choose_in(target, arg, result):
        threads = [t.GetThreadID() for t in target.process]
        f = chosen(target, arg)
        target.show([f] if f else [])
        if not f:
            for t in threads:
                if target.process.GetThreadByID(t).IsValid():
                    target.process.SetSelectedThreadByID(t)
                    break
            return
        target.process.SetSelectedThreadByID(f.address)
        thread = target.process.GetSelectedThread()
        for i, (_, path, _) in enumerate(target.frames(f)):
            if path is not None and not inside(path):
                thread.SetSelectedFrame(i)
                break
        result.PutCString("The coroutine at 0x%x is a thread until the "
                          "program goes on." % f.address)

    pia_fibres_command = on_lldb(list_in)
    pia_fibre_command = on_lldb(choose_in)
    pia_fibres_command.__doc__ = \
        "List the coroutines, with the function each runs and its line."
    pia_fibre_command.__doc__ = \
        "Show a coroutine's stack: pia fibre <number>, or off."

    def __lldb_init_module(debugger, _):
        # lldb runs this too when a command makes it load the plug-in. Adding
        # the commands again would free the one that is running (#2025).
        if debugger.GetID() in lldb.pia_commands:
            return
        lldb.pia_commands.add(debugger.GetID())
        for line in (
                'command container add --overwrite --help '
                '"Commands for Pia programs." pia',
                "command script add --overwrite -f "
                "pia_fibres.pia_fibres_command pia fibres",
                "command script add --overwrite -f "
                "pia_fibres.pia_fibre_command pia fibre"):
            debugger.HandleCommand(line)
