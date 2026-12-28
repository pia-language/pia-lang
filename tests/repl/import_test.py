"""`import` in a REPL session (ADR 0139, step 2; docs/repl.md, "Imports").

Compiles modules with piac, as a build does, and imports them in cells.

    python3 tests/repl/import_test.py path/to/pia path/to/piac inputs-dir \
        [piac target flags...]
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest

PIA = PIAC = INPUTS = None
TARGET = []


def compile_module(out, source, object_name=None):
    """The object of `source`, whose interfaces join `out`."""
    obj = os.path.join(out, (object_name or os.path.basename(source)) + ".o")
    for flags in (["--emit=interface", "-o", out],
                  ["--emit=obj", *TARGET, "-o", obj]):
        subprocess.run([PIAC, *flags, "--iface-path=" + out, source],
                       check=True, stderr=subprocess.PIPE, text=True)
    return obj


def session(cells, *flags):
    """The result of each cell, and what the session printed on exit."""
    text = "".join(json.dumps({"id": i, "code": c}) + "\n"
                   for i, c in enumerate(cells))
    out = subprocess.run([PIA, "repl", "--json", *flags], input=text,
                         stdout=subprocess.PIPE, text=True).stdout
    lines = out.splitlines()
    return [json.loads(l) for l in lines[:len(cells)]], lines[len(cells):]


def value(reply):
    assert reply["ok"], reply
    return [e["value"] for e in reply["events"] if e["kind"] == "value"][0]


def errors(reply):
    return " ".join(e["text"] for e in reply["events"] if e["kind"] == "error")


class ImportTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = cls.tmp.name
        cls.objects = {
            m: compile_module(cls.dir, os.path.join(INPUTS, m + ".pia"))
            for m in ("pixels", "tally_statics", "init_zulu", "init_mid",
                      "init_alpha", "init_fails")}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def flags(self, *modules):
        return ["--iface-path=" + self.dir,
                *("--module=" + self.objects[m] for m in modules)]

    # A cell calls the module's code, and is proved against its contracts.
    def test_calls(self):
        r, _ = session([
            "import Image.Pixels.Ops as P",
            "P.mix 10 20",
            "let grey (v : u8) : u8 requires v <= 200 = P.luma v v v",
            "grey 9",
            "let bad (v : u8) : u8 = P.luma v v v",
            "import Image.Pixels.Ops",
            ":redef import Image.Pixels.Ops",
            ":env",
        ], *self.flags("pixels"))
        self.assertEqual([e["name"] for e in r[0]["events"]],
                         ["Image.Pixels.Ops"])
        self.assertEqual(value(r[1]), "15")
        self.assertEqual(value(r[3]), "8")
        self.assertIn("1 obligation failed", errors(r[4]))
        self.assertIn("already imported in cell [1]", errors(r[5]))
        self.assertIn(":forget it first", errors(r[6]))
        self.assertEqual(r[7]["events"][0]["text"],
                         "[1] import Image.Pixels.Ops")

    # An import that something uses stays, and one that nothing uses goes.
    def test_forget(self):
        r, _ = session([
            "import Image.Pixels.Ops",
            "let half (v : u8) : u8 = Image.Pixels.mix v v",
            ":forget Image.Pixels.Ops",
            ":forget half",
            ":forget Image.Pixels.Ops",
            "Image.Pixels.mix 1 2",
        ], *self.flags("pixels"))
        self.assertEqual([x["ok"] for x in r],
                         [True, True, False, True, True, False])

    # Modules start in the order their inits need and stop in reverse, and
    # their state lasts from cell to cell.
    def test_state(self):
        r, rest = session(["import Alpha.Top", "Alpha.seen"],
                          *self.flags("init_alpha", "init_zulu", "init_mid"))
        self.assertEqual(value(r[1]), "118")
        self.assertEqual(rest, ["A", "M", "Z"])
        r, _ = session(["import Fails.Fails"], *self.flags("init_fails"))
        self.assertFalse(r[0]["ok"])

    # One instance of a static, whether a cell or the object names it.
    def test_statics(self):
        r, _ = session([
            "import Demo.Tally.Tallies",
            "Demo.Tally.tick 1u8", "Demo.Tally.tick 2u8",
            "Demo.Tally.tick 3u16", "Demo.Tally.count8 0",
            ":reset", "import Demo.Tally.Tallies", "Demo.Tally.count8 0",
        ], *self.flags("tally_statics"))
        self.assertEqual([value(r[i]) for i in (1, 2, 3, 4, 7)],
                         ["1", "2", "1", "2", "0"])

    # `print` needs no import (#2238), brings in no names of its own, and a
    # session that has used it cannot give the name another meaning.
    def test_print(self):
        source = os.path.join(self.dir, "console.pia")
        with open(source, "w") as f:
            f.write("""module Pia.Io.Console : Console

interface Console = sig
  let print : (text : [u8]) -> usize ensures result = len text
end

let print (text : [u8]) : usize = len text
""")
        flags = ("--iface-path=" + self.dir,
                 "--module=" + compile_module(self.dir, source))
        r, _ = session([
            'print "Hello"', 'let hail () = print "Hello!"', "hail ()",
            "let print (x : u8) : u8 = x",
        ], *flags)
        self.assertEqual([value(r[0]), value(r[2])], ["5", "6"])
        self.assertEqual({e["name"] for e in r[1]["events"]}, {"hail"})
        self.assertIn("'print' is the library's in cell [2]",
                      str(r[3]["events"]))
        r, _ = session(["let print (x : u8) : u8 = x", "print 3"], *flags)
        self.assertEqual(value(r[1]), "3")

    # A state that each thread has its own of, `@per_thread`, in an object, in
    # another object that uses the same instance, and in a cell.
    def test_per_thread(self):
        modules = {"first": """module Demo.First : Firsts

interface Firsts = sig
  let mark = type { n : u64 }
  let see : (t : type) -> (x : t) -> u64
  let see8 : (x : u8) -> u64
end

let mark = type { n : u64 }
let mark.seen (t : type) : mutable u64 @per_thread = 0
let see (t : type) (x : t) : u64
= mark.seen t <- mark.seen t +| 1; mark.seen t
let see8 (x : u8) : u64 = see x
""", "second": """module Demo.Second : Seconds
import Demo.First.Firsts

interface Seconds = sig
  let again : (x : u8) -> u64
end

let again (x : u8) : u64 = Demo.First.see x
"""}
        objects = []
        for name, text in modules.items():
            source = os.path.join(self.dir, name + ".pia")
            with open(source, "w") as f:
                f.write(text)
            objects.append(compile_module(self.dir, source))
        r, _ = session([
            "import Demo.First.Firsts", "import Demo.Second.Seconds",
            "Demo.First.see8 1", "Demo.Second.again 1", "Demo.First.see 1u8",
            "Demo.First.see 1u16",
        ], "--iface-path=" + self.dir, *("--module=" + o for o in objects))
        self.assertEqual([value(x) for x in r[2:]], ["1", "2", "3", "1"])
        r, _ = session([
            "let mark = type { n : u64 }",
            "let mark.seen (t : type) : mutable u64 @per_thread = 4",
            "let see (t : type) (x : t) : u64 "
            "= mark.seen t <- mark.seen t +| 1; mark.seen t",
            "see 1u8", "see 2u8",
            "let seen : mutable u64 @per_thread = 0",
        ])
        self.assertEqual([value(x) for x in r[3:5]], ["5", "6"])
        self.assertFalse(r[5]["ok"])

    # State that every thread uses, `@locked` or made of atomic cells: in an
    # object, in another object and a cell that use the same table, and from a
    # `spread` in a cell.
    def test_shared_state(self):
        modules = {"desk": """module Demo.Desk : Desks

interface Desks = sig
  let desk = type { n : u64 }
  let ticket : () -> u64
  let sit : (t : type) -> (x : t) -> u64
  let sit8 : (x : u8) -> u64
end

let desk = type { n : u64 }
let last : mutable u64 @locked = 0
let desk.sits (t : type) : [atomic u64; 4] = zeros
let ticket () : u64 = last <- last +| 1; last
let sit (t : type) (x : t) : u64
= @wrap (atomic_add relaxed (desk.sits t).[3] 1)
let sit8 (x : u8) : u64 = sit x
""", "room": """module Demo.Room : Rooms
import Demo.Desk.Desks

interface Rooms = sig
  let again : (x : u8) -> u64
end

let again (x : u8) : u64 = Demo.Desk.sit x
"""}
        objects = []
        for name, text in modules.items():
            source = os.path.join(self.dir, name + ".pia")
            with open(source, "w") as f:
                f.write(text)
            objects.append(compile_module(self.dir, source))
        r, _ = session([
            "import Demo.Desk.Desks", "import Demo.Room.Rooms",
            "Demo.Desk.sit8 1", "Demo.Room.again 1", "Demo.Desk.sit 1u8",
            "Demo.Desk.sit 1u16",
            "let all (n : usize) : unit = spread i in 0 .. n do "
            "let _ = Demo.Desk.ticket () in () done",
            "all 5000", "Demo.Desk.ticket ()",
        ], "--iface-path=" + self.dir, *("--module=" + o for o in objects))
        self.assertEqual([value(x) for x in r[2:6]], ["0", "1", "2", "0"])
        self.assertEqual(value(r[8]), "5001")
        r, _ = session([
            "let last : mutable u64 @locked = 0",
            "let hits : atomic u64 = atomic_new 0",
            "let mark = type { n : u64 }",
            "let mark.seen (t : type) : [atomic u64; 4] = zeros",
            "let see (t : type) (x : t) : u64 "
            "= @wrap (atomic_add relaxed (mark.seen t).[1] 1)",
            "see 1u8", "see 2u8", "see 1u16",
        ])
        self.assertEqual([x["ok"] for x in r[:2]], [False, False])
        self.assertEqual([value(x) for x in r[5:]], ["0", "1", "0"])

    # An imported generic is looked at only in a cell that uses an instance
    # of it, and so is a definition of the session's own (#1783).
    def test_unused_imports_cost_no_goals(self):
        source = os.path.join(self.dir, "keep.pia")
        with open(source, "w") as f:
            f.write("""module Demo.Keep : Keeps

interface Keeps = sig
  let first : (t : type) -> (xs : [t]) -> usize ensures result <= len xs
end

let first (t : type) (xs : [t]) : usize ensures result <= len xs
= let i : mutable usize = 0 in
  while i < len xs invariant i <= len xs decreases len xs - i
  do i <- i + 1 done; i
""")
        obj = compile_module(self.dir, source)
        r, _ = session([
            "1 + 1",
            "import Demo.Keep.Keeps",
            "1 + 1",
            "let own (xs : [u8]) : usize ensures result <= len xs "
            "= Demo.Keep.first xs",
            "1 + 1",
        ], *self.flags(), "--module=" + obj)
        self.assertTrue(all(x["ok"] for x in r), r)
        goals = [x["stats"]["goals"] for x in r]
        self.assertGreater(goals[3], goals[0])
        self.assertEqual(goals[2], goals[0])
        self.assertEqual(goals[4], goals[0])

    # A module that spreads: its object calls __pia_spread (#2019).
    def test_spread(self):
        source = os.path.join(self.dir, "fill.pia")
        with open(source, "w") as f:
            f.write("""module Demo.Fill : Fills

interface Fills = sig
  let last_of : (v : u32) -> u32
end

let fill (dst : out mutable [u32]) (v : u32) : unit
= spread i in 0 .. len dst do dst.[i] <- v done

let last_of (v : u32) : u32
= let xs : mutable [u32; 64] = zeros in (fill xs v; xs.[63])
""")
        obj = compile_module(self.dir, source)
        r, _ = session(["import Demo.Fill.Fills", "Demo.Fill.last_of 9"],
                       *self.flags(), "--module=" + obj)
        self.assertEqual(value(r[1]), "9")

    # What a session cannot link, it does not import.
    def test_refused(self):
        cell = ["import Image.Pixels.Ops"]
        for flags, why in (
                ([], "on the interface path"),
                (self.flags(), "no compiled module provides"),
                (["--iface-path=" + self.dir, "--module=" + __file__],
                 "cannot use the module")):
            r, _ = session(cell, *flags)
            self.assertFalse(r[0]["ok"])
            self.assertIn(why, errors(r[0]))
        r, _ = session(["import Alpha.Top"], *self.flags("init_alpha"))
        self.assertIn("which no object provides", errors(r[0]))
        # Proving alone needs no object.
        r, _ = session(cell, *self.flags(), "--no-run")
        self.assertTrue(r[0]["ok"], r[0])

    # The object must be of the interface the cells are proved against.
    def test_changed_interface(self):
        with tempfile.TemporaryDirectory() as other:
            source = os.path.join(other, "pixels.pia")
            with open(os.path.join(INPUTS, "pixels.pia")) as f:
                text = f.read()
            with open(source, "w") as f:
                f.write(text.replace("requires r <= 250", "requires r <= 240"))
            obj = compile_module(other, source)
            r, _ = session(["import Image.Pixels.Ops"],
                           "--iface-path=" + self.dir, "--module=" + obj)
            self.assertIn("provides another", errors(r[0]))

    # The session's own statics: one state per instance, which starts again
    # when its type changes.
    def test_own_statics(self):
        r, _ = session([
            "let box = let (t : type) => type { v : t }",
            "let box.n (t : type) : mutable u32 invariant box.n t <= 9 = 0",
            "let tick (t : type) (x : t) : u32 = "
            "(if box.n t < 9 then box.n t <- box.n t + 1 else ()); box.n t",
            "let node = type { id : u8 }",
            "let visit (n : node) : u32 = tick n",
            "tick 1u8", "tick 1u8", "visit { id = 1 }", "visit { id = 1 }",
            ":redef let node = type { id : u16 }",
            "visit { id = 1 }", "tick 1u8",
            "let node.seen : mutable u32 = 5",
            "node.seen <- 7", "node.seen",
        ])
        self.assertEqual([value(r[i]) for i in (5, 6, 7, 8, 10, 11, 14)],
                         ["1", "2", "1", "2", "1", "3", "7"])

    # Module state is not safe to share between threads, and an interface
    # does not say which functions touch it, so a task has modules alone.
    def test_tasks(self):
        r, _ = session([
            "import Image.Pixels.Ops",
            "let spin (n : u64) (x : u8) : u8 = let y : mutable = x in "
            "for i in 0 .. n do y <- Image.Pixels.mix y 9 done; y",
            ":spawn spin 1000000000 9",
            "Image.Pixels.mix 1 2",
            "1 + 1",
            ":wait 1",
            "Image.Pixels.mix 1 2",
        ], *self.flags("pixels"))
        self.assertIn("belong to a running task (task 1)", errors(r[3]))
        self.assertEqual(value(r[4]), "2")
        self.assertEqual(r[5]["events"][0]["value"], "8")
        self.assertEqual(value(r[6]), "1")


if __name__ == "__main__":
    PIA, PIAC, INPUTS = (os.path.abspath(p) for p in sys.argv[1:4])
    TARGET = sys.argv[4:]
    unittest.main(argv=sys.argv[:1])
