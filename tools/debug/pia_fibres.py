"""`pia fibres` for gdb and lldb: the coroutines of a stopped Pia program.

    (gdb)  source tools/debug/pia_fibres.py
    (lldb) command script import tools/debug/pia_fibres.py

    pia fibres        lists the coroutines, each with its state, the function
                      it runs and the line it waits at
    pia fibre 2       makes the second one's stack the one `bt`, `frame` and
                      `info locals` (`frame variable`) see
    pia fibre off     goes back to the thread's own stack

There are two kinds of coroutine, and both commands know both.

A coroutine of Pia.Coro (ADR 0119) runs on a stack of its own, so a suspended
one has all its frames in memory, and its registers in the context the switch
left (lib/Pia/Coro/Switch.pia). Its words start with the ones `sign` writes
in lib/Pia/Coro.pia: a mark, their own address and the block's size.

The program keeps no list of its coroutines, which would cost every one of
them. They are found where their stacks are: in the used part of the pool that
every type's blocks up to 32 KiB are cut from (lib/Pia/Mem/Spans.pia), in that
of the process's heap of larger blocks (lib/Pia/Mem/Heap.pia), or, for a stack
too large for either, at the start of a mapping. Nothing is written to the
program and no code of it is run, so this works on a core file too.

A task of Pia.Task (#77) has no stack. While it is stopped, all of it is in a
frame, which the debug info describes, and `pia fibre 3` prints the third one's
instead of showing a stack. Its cell (lib/Pia/Task.pia, and Scope.pia for a
scope's) is lent by the object cache of its type, which holds nothing else, so
each block that the cache's books say is lent is a task. One over 32 KiB is in
the heap all types share, where the function that runs it tells it apart.

A kind of coroutine is a reader: a function in READERS that takes the target
and gives its Fibres. Each debugger is a Target (memory, symbols, frames) and
the commands on it.
"""

import re
import struct

MARK = b"PiaCoro1"
SWITCH = "__pia$Pia$Coro$Switch$switch"
# The words of a coroutine, as lib/Pia/Coro.pia lays them out.
RESUMER, OWN, STATE, SIGN, WORDS = 0, 8, 16, 17, 24
STATES = {0: "suspended", 1: "ended", 2: "cancelled"}
# The memory blocks are cut from: a static that is 0 until it is made, then its
# slabs, by the bytes of a unit of each. A global holds each field of a static:
# 12 for a slab, of which the first is its bytes, an address and a length, and
# two say how many spans of 64 units it has and how many were ever used.
# Each with the field its first slab starts at: the far heap's record has
# its word of free blocks and the word's span and class first (#1300).
POOL = "__pia_state_Pia$Mem$Spans$runs.pool$", (16384,), 1
FAR = "__pia_state_Pia$Mem$Heap$local.far$", (8, 512, 32768, 2097152), 3
SLAB, SPANS, USED = 12, 7, 8
# In a slab, also where the free blocks of each span are, a bit for each, and
# the span's class: its blocks are 1 << class units. Class 7 has none.
FREE, CLASS = 1, 2
# Each thread's heap of a type, in a static that has ENTRY bytes for each of
# THREADS threads (docs/codegen.md, "A state for each thread").
# An entry is a block of words: 1 once the heap is made, a word it does not use
# then, and its tiers, by the bytes of a unit of each.
# A tier has the words of its slab, then where each of its runs starts in the
# pool, in units of RUN bytes, plus one: an address and a length. 32 spans of
# the first tier are a run, and one of the second.
TIERS, TIER, RUN = ((8, 32), (512, 1)), 25, 16384
ENTRY, THREADS = 768, 1024
TIER_FREE, TIER_CLASS, TIER_USED, TIER_RUNS = 2, 4, 15, 19
# The object caches of tasks' cells, one for each type of frame.
CELLS = "__pia_static_Pia$Mem$Cache$objects.cache_Pia.Task."
CELL = ("cell_", "Scope.cell_")
# A cell starts with the queue's node (lib/Pia/Task/Queue.pia): the function
# that runs the task, the next in the queue, who joins it, and its state, to
# which 8 is added for each line that it stands in.
# Where the frame is depends on that function.
RUNNERS = {"Pia.Task.step<": 32, "Pia.Task.Scope.turn<": 48,
           "Pia.Task.Scope.turn_in<": 32}
TASK_STATES = {0: "ready", 1: "waiting", 2: "ready", 3: "ended", 4: "waiting",
               5: "waiting"}
# How a frame's parts lie in a cell, and in a variable (DebugInfo.cpp).
STORED = "pia$stored$"
# The context's words: the stack pointer, the frame pointer, the register
# LLVM may keep a base pointer in, and the address to go on at.
REGISTERS = {
    "x86_64": ("rsp", "rbp", "rbx", "rip"),
    "arm64": ("sp", "x29", "x19", "pc"),
}
# Files whose frames are how a coroutine waits, not where.
INSIDE = ("lib/Pia/Coro.pia", "lib/Pia/Coro/Switch.pia")


UNKNOWN = ("this program's heap is laid out in a way pia_fibres.py does not "
           "know; use the one that came with the piac that built it")


class PiaError(Exception):
    pass


class Fibre:
    """One coroutine: where its words are, its state, its stack and the
    registers it goes on with, which a kind with no stack leaves None. That
    kind has the name of its frame's type, the frame's bytes as a variable of
    that type holds them, and perhaps the address of the one it joins."""

    def __init__(self, kind, address, state, stack=None, registers=None,
                 name=None, frame=None):
        self.kind = kind
        self.address = address
        self.state = state
        self.stack = stack
        self.registers = registers
        self.name = name
        self.frame = frame
        self.waiter = 0
        self.joins = None

    def waits(self):
        """Whether it has frames of its own to show."""
        return self.registers is not None and \
            self.state not in ("ended", "cancelled")


def words(target, at, n):
    return struct.unpack("<%dQ" % n, target.read(at, 8 * n))


def slabs(target):
    """The slabs in use that the types share, each as its bytes, how many of
    its spans were ever used, where their free blocks and their classes are,
    and the bytes of a unit."""
    for name, units, start in (POOL, FAR):
        def field(which):
            # LLVM names a field's global anew when it splits one.
            at = target.symbol(name + which) or \
                target.symbol(name + which + ".0")
            if at is None:
                raise PiaError(UNKNOWN)
            return at

        try:
            made = target.read(field("0"), 1)
        except PiaError:
            # A program that switches stacks has both. Without their names
            # (#2157), coroutines would be missing from the list.
            if target.symbol(SWITCH) is not None:
                raise PiaError(UNKNOWN)
            continue
        if made != b"\1":
            continue
        for t, unit in enumerate(units):
            first = start + t * SLAB
            base, size, free, classes, spans, used = (
                words(target, field("%d%s" % (first + n, part)), 1)[0]
                for n, part in ((0, "$a"), (0, "$l"), (FREE, "$a"),
                                (CLASS, "$a"), (SPANS, ""), (USED, "")))
            if size != spans * 64 * unit or used > spans:
                raise PiaError(UNKNOWN)
            # A slab is unmapped when it holds nothing.
            if used:
                yield base, used, free, classes, unit


def heap_ranges(target):
    """The memory that may hold blocks."""
    for base, used, _, _, unit in slabs(target):
        yield base, used * 64 * unit


def blocks(target, used, free, classes, unit):
    """The blocks lent of a slab's first `used` spans: each one's span, and
    how many bytes into it the block is."""
    if not used:
        return
    free = words(target, free, used)
    classes = target.read(classes, used)
    for span, (bits, c) in enumerate(zip(free, classes)):
        for j in range(64 >> c if c < 7 else 0):
            if not bits >> j & 1:
                yield span, (j << c) * unit


def lent(target, at):
    """The address of each block that the heaps whose static is at `at` lend
    out of their own tiers. A thread that ended leaves its heap to the next one
    that has its number, so every entry counts."""
    static = target.read(at, ENTRY * THREADS)
    for entry in range(0, len(static), ENTRY):
        made, _, *tiers = struct.unpack_from(
            "<%dQ" % (2 + len(TIERS) * TIER), static, entry)
        if made == 1:
            yield from lent_by(target, tiers)
        elif made:
            raise PiaError(UNKNOWN)


def lent_by(target, tiers):
    """The address of each block that a heap with these tiers lends."""
    for t, (unit, spans) in enumerate(TIERS):
        tier = tiers[t * TIER:][:TIER]
        used, runs = tier[TIER_USED], tier[TIER_RUNS:TIER_RUNS + 2]
        if used > runs[1] * spans:
            raise PiaError(UNKNOWN)
        count = (used + spans - 1) // spans
        starts = struct.unpack("<%dI" % count, target.read(runs[0], 4 * count))\
            if count else ()
        for span, inner in blocks(target, used, tier[TIER_FREE],
                                  tier[TIER_CLASS], unit):
            run = tier[0] + (starts[span // spans] - 1) * RUN
            yield run + span % spans * 64 * unit + inner


def lent_far(target):
    """The address of each block of the heap that all types share, which has
    those over 32 KiB."""
    for base, used, free, classes, unit in slabs(target):
        if unit in FAR[1]:
            for span, inner in blocks(target, used, free, classes, unit):
                yield base + span * 64 * unit + inner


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


def first_argument(types):
    """The first of a generic's arguments, `a<b, c>` of `a<b, c>, d>`."""
    depth, before = 0, ""
    for i, c in enumerate(types):
        if c in "<([{":
            depth += 1
        elif c in ")]}" or c == ">" and before != "-":
            depth -= 1
        if depth < 0 or c == "," and depth == 0:
            return types[:i]
        before = c
    return types


def runner(target, go):
    """What the function at `go`, which runs a task, says of it: the name of
    its frame's type, and where in the cell the frame is."""
    return runs(target.name_at(go) or "")


def runs(name):
    for start, offset in RUNNERS.items():
        i = name.find(start)
        if i >= 0:
            return first_argument(name[i + len(start):]), offset
    return None, None


def frame_of(target, name, at):
    """The frame of type `name` that is in memory at `at`, as the bytes of a
    variable, or None in a program built without -g."""
    table, size = target.symbol(STORED + name), target.size_of(name)
    if table is None or size is None:
        return None
    n, = struct.unpack("<I", target.read(table, 4))
    parts = struct.unpack("<%dI" % (4 * n), target.read(table + 4, 16 * n))
    out = bytearray(size)
    for shown, stored, length, array in zip(*[iter(parts)] * 4):
        data = struct.pack("<Q", at + stored) if array else \
            target.read(at + stored, length)
        out[shown:shown + len(data)] = data
    return bytes(out)


def stackless(target):
    """The tasks of Pia.Task and Pia.Task.Scope."""
    found = {}
    heaps = [static for symbol, static in target.symbols(CELLS)
             if symbol[len(CELLS):].startswith(CELL)]
    for cells in [lent(target, h) for h in heaps] + \
            ([lent_far(target)] if heaps else []):
        for at in cells:
            go, _, waiter, state = words(target, at, 4)
            name, offset = runner(target, go)
            if name is None:
                continue
            f = Fibre("frame", at, TASK_STATES.get(state % 8, "in an unknown state"),
                      name=name)
            f.waiter = waiter
            f.frame = frame_of(target, name, at + offset)
            found[at] = f
    # A task that joins another is out of the queue, which only the other's
    # node says.
    for f in found.values():
        other = found.get(f.waiter)
        if other and f.state != "ended":
            other.state, other.joins = "waiting", f.address
    # Its frame is in the hands of what runs it. Optimised code may not keep
    # the cell's address, and then only the type of the frame is known.
    for function, at in target.running() if found else ():
        name, _ = runs(function)
        of = [f for f in found.values()
              if f.address == at or at is None and f.name == name and
              f.state == "ready"]
        if len(of) == 1:
            of[0].state, of[0].frame = "running", None
    return [found[a] for a in sorted(found)]


READERS = [stackful, stackless]


def fibres(target):
    return [f for reader in READERS for f in reader(target)]


def inside(path):
    return path is not None and path.replace("\\", "/").endswith(INSIDE)


def place(target, f):
    """The function a coroutine runs and where it is, from its frames."""
    if f.state == "running":
        return "on a thread's stack now"
    if f.kind == "frame":
        return stopped(target, f)
    if not f.waits():
        return ""
    frames = [(n, p, l) for n, p, l in target.frames(f)
              if p is not None and not inside(p)]
    if not frames:
        return "not started, or built without -g"
    name, path, line = frames[0]
    return "in %s at %s:%d" % (name, path.rsplit("/", 1)[-1], line)


def made_of(function):
    """The names of the code piac makes of a function that waits, one of which
    is left in an optimised program."""
    base, args = re.match(r"([^<]*)(.*)$", function).groups()
    return (function + "'next", base + ".body" + args, function + "'task",
            function)


def stopped(target, f):
    """Where a task is, from the state of its frame. That is `line_9`, or with
    the functions it waits on, `line_9_next_4`: in line 4 of `next`."""
    function = f.name[:-len("'frame")]
    if f.frame is None:
        return "in %s, built without -g" % function
    state = dict(target.fields(f))["state"]
    if state == "ended":
        return "%s has returned" % function
    m = re.match(r"line_(\d+)(?:_(.+?)_\d+(?:_.*)?)?$", state)
    if not m:
        return "%s has not started" % function
    path = target.file_of(function)
    where = "in %s at %s%s" % (
        function, path.rsplit("/", 1)[-1] + ":" if path else "line ", m[1])
    if m[2] and not m[2].startswith("col"):
        # What it waits on is a function, or another task that has a number.
        where += "" if f.joins else ", waiting on " + m[2].split("<")[0]
    return where


def shown_frame(target, f):
    """A stopped task's frame, a line for each part of it."""
    if f.frame is None:
        raise PiaError("the program was built without -g, so nothing says what "
                       "is in the frame of %s" % f.name)
    out = ["The task at 0x%x has no stack: this is its %s." %
           (f.address, f.name)]
    fields = dict(target.fields(f))
    # What it returned is there once it has.
    if fields["state"] != "ended":
        fields.pop("value", None)
    return out + ["%s = %s" % part for part in fields.items()]


def listing(target):
    found = fibres(target)
    if not found:
        return ["No coroutines."]
    out = []
    number = {f.address: i for i, f in enumerate(found, 1)}
    for i, f in enumerate(found, 1):
        where = place(target, f)
        if f.joins:
            where += ", waiting for %d" % number[f.joins]
        out.append("%3d  0x%x  %-9s  %s" % (i, f.address, f.state, where))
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
            if not f.waits() and (f.kind != "frame" or
                                  f.state == "running"):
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
            # gdb quotes a name, so one with a quote in it is looked for.
            if "'" in name:
                return dict(self.symbols(name)).get(name)
            try:
                return int(gdb.parse_and_eval("(unsigned long)&'%s'" % name))
            except gdb.error:
                return None

        def symbols(self, start):
            lines = gdb.execute("info variables ^" + re.escape(start),
                                to_string=True)
            for line in lines.splitlines():
                at, _, name = line.partition("  ")
                if at.startswith("0x") and name.startswith(start):
                    yield name, int(at, 16)

        def name_at(self, at):
            text = gdb.execute("info symbol %d" % at, to_string=True)
            name, there, _ = text.rpartition(" in section ")
            return name if there else None

        def type_of(self, name):
            try:
                return gdb.lookup_type("struct " + name)
            except gdb.error:
                return None

        def size_of(self, name):
            t = self.type_of(name)
            return t.sizeof if t else None

        def file_of(self, function):
            for name in made_of(function):
                s = gdb.lookup_static_symbol(name) or \
                    gdb.lookup_global_symbol(name)
                if s and s.symtab:
                    return s.symtab.filename
            return None

        def fields(self, f):
            v = gdb.Value(f.frame, self.type_of(f.name))
            state = str(v["state"])
            gdb.set_convenience_variable("task", v)
            for field in v.type.fields():
                if field.name != "locals":
                    part = v[field.name]
                elif state in [m.name for m in v["locals"].type.fields()]:
                    part = v["locals"][state]
                else:
                    continue
                yield field.name, str(part)

        def running(self):
            here = gdb.selected_thread()
            for t in gdb.selected_inferior().threads():
                t.switch()
                frame = gdb.newest_frame()
                while frame is not None and frame.is_valid():
                    if (frame.name() or "").startswith(tuple(RUNNERS)):
                        try:
                            yield frame.name(), int(frame.read_var("at"))
                        except (ValueError, gdb.error):
                            yield frame.name(), None
                    frame = frame.older()
            here.switch()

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
        if f and f.kind == "frame":
            print("\n".join(shown_frame(Target(), f)))
            return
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

    def text_of(v):
        """A value on one line, as lldb writes it but for a byte, which it
        takes for a character."""
        t = v.GetType()
        if t.GetTypeClass() in (lldb.eTypeClassStruct, lldb.eTypeClassUnion):
            return "(%s)" % ", ".join(
                "%s = %s" % (c.GetName(), text_of(c)) for c in v)
        if t.GetTypeClass() == lldb.eTypeClassBuiltin and \
                t.GetByteSize() == 1 and t.GetName() != "bool":
            return str(v.GetValueAsSigned() if t.GetTypeFlags() &
                       lldb.eTypeIsSigned else v.GetValueAsUnsigned())
        return v.GetValue() or ""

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

        def symbols(self, start):
            for module in self.target.module_iter():
                for s in module:
                    if (s.GetName() or "").startswith(start):
                        at = s.GetStartAddress().GetLoadAddress(self.target)
                        if at != lldb.LLDB_INVALID_ADDRESS:
                            yield s.GetName(), at

        def name_at(self, at):
            a = self.target.ResolveLoadAddress(at)
            return a.GetSymbol().GetName() if a.IsValid() else None

        def size_of(self, name):
            t = self.target.FindFirstType(name)
            return t.GetByteSize() if t.IsValid() else None

        def file_of(self, function):
            for name in made_of(function):
                for c in self.target.FindFunctions(name):
                    spec = c.GetFunction().GetStartAddress().GetLineEntry() \
                        .GetFileSpec()
                    if spec.IsValid():
                        return spec.fullpath
            return None

        def fields(self, f):
            data = lldb.SBData()
            data.SetData(lldb.SBError(), f.frame, self.target.GetByteOrder(),
                         self.target.GetAddressByteSize())
            v = self.target.CreateValueFromData(
                "task", data, self.target.FindFirstType(f.name))
            state = v.GetChildMemberWithName("state").GetValue()
            out = []
            for part in v:
                name = part.GetName()
                if name == "locals":
                    part = part.GetChildMemberWithName(state)
                    if not part.IsValid():
                        continue
                out.append((name, text_of(part)))
            return out

        def running(self):
            for thread in self.process:
                for frame in thread:
                    name = frame.GetFunctionName() or ""
                    if name.startswith(tuple(RUNNERS)):
                        v = frame.FindVariable("at")
                        known = v.IsValid() and v.GetValue() is not None
                        yield name, v.GetValueAsUnsigned() if known else None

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
        if f and f.kind == "frame":
            result.PutCString("\n".join(shown_frame(target, f)))
            return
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
