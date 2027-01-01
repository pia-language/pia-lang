"""End-to-end tests for `pia repl` (ADR 0031, docs/repl.md).

Drives the REPL through its JSON protocol, one session per test, and
checks the events each cell returns. Also checks the text front end on a
pipe.

    python3 tests/repl/repl_test.py path/to/pia
"""

import json
import subprocess
import sys
import time
import unittest

PIA = None


class Repl:
    """A `pia repl --json` process."""

    def __init__(self, *flags):
        self.proc = subprocess.Popen(
            [PIA, "repl", "--json", *flags], stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.next_id = 0

    def run(self, code):
        self.next_id += 1
        self.proc.stdin.write(json.dumps({"id": self.next_id, "code": code}) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            raise AssertionError("pia repl exited: " + self.proc.stderr.read())
        reply = json.loads(line)
        assert reply["id"] == self.next_id, reply
        return reply

    def close(self):
        self.proc.stdin.close()
        self.proc.wait(timeout=60)


def kinds(reply, kind):
    return [e for e in reply["events"] if e["kind"] == kind]


class ReplTest(unittest.TestCase):
    def setUp(self):
        self.repl = Repl()

    def tearDown(self):
        self.repl.close()

    # A goal is solved once in a session (#334).
    def test_proofs_are_kept(self):
        code = "let diff (a : u8) (b : u8) : u8 requires a <= b = b - a"
        s = self.repl.run(code)["stats"]
        self.assertEqual((s["kept"], s["smt"]), (0, 1), s)
        s = self.repl.run("diff 1 3")["stats"]
        self.assertEqual((s["kept"], s["smt"]), (1, 1), s)
        # A cell that does not reach it does not even look at the proof.
        s = self.repl.run("1 + 1")["stats"]
        self.assertEqual((s["kept"], s["smt"], s["cost"]), (0, 0, 0), s)
        self.assertEqual(kinds(self.repl.run(":type diff"), "type")[0]["type"],
                         "(a : u8) -> (b : u8) -> u8")
        # A new contract makes a new goal, and the old one is still known.
        s = self.repl.run(":redef " + code.replace("a <= b", "a < b"))["stats"]
        self.assertGreater(s["smt"], 0, s)
        s = self.repl.run(":redef " + code)["stats"]
        self.assertEqual(s["smt"], 0, s)
        # A proof outlives the definition, but not a contract it needed.
        self.assertTrue(self.repl.run(":forget diff")["ok"])
        r = self.repl.run(code.replace("a <= b", "a <= 9"))
        self.assertFalse(r["ok"], r)

    # A cell compiles the definitions it runs, not the environment (#334).
    def test_compiles_what_it_runs(self):
        for code in ("let inc (a : u8) : u16 = a + 1",
                     "let twice (a : u8) : u32 = inc a + inc a",
                     "let other (a : u8) : u8 = a"):
            s = self.repl.run(code)["stats"]
            self.assertEqual(s["compiled"], 0, s)
        for code, value, compiled in (("1 + 1", "2", 0), ("other 2", "2", 1),
                                      ("twice 3", "8", 2)):
            r = self.repl.run(code)
            self.assertEqual(kinds(r, "value")[0]["value"], value, r)
            self.assertEqual(r["stats"]["compiled"], compiled, r)
        # A redefinition reaches a caller an earlier cell compiled.
        self.assertTrue(self.repl.run(
            ":redef let inc (a : u8) : u16 = a + 2")["ok"])
        [v] = kinds(self.repl.run("twice 3"), "value")
        self.assertEqual(v["value"], "10")

    # A definition is compiled once, until something may change its code
    # (#1783).
    def test_keeps_compiled_code(self):
        def run(code):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
            values = [v["value"] for v in kinds(r, "value")]
            return "".join(values), r["stats"]["compiled"]
        self.repl.run("let inc (a : u8) : u16 = a + 1")
        self.repl.run("let twice (a : u8) : u32 = inc a + inc a")
        self.assertEqual(run("twice 3"), ("8", 2))
        self.assertEqual(run("twice 4"), ("10", 0))
        # New code calls the old, directly and through a reference.
        self.repl.run("let apply (f : u8 -> u16) (a : u8) : u16 = f a")
        self.assertEqual(run("inc 7"), ("8", 0))
        self.assertEqual(run("apply inc 9")[0], "10")
        self.repl.run("let four (a : u8) : u32 = twice a")
        self.assertEqual(run("four 5"), ("12", 1))
        run(":redef let inc (a : u8) : u16 = a + 2")
        self.assertEqual(run("four 5"), ("14", 3))
        # A task runs code that counts its calls, which cells do not share.
        self.assertTrue(self.repl.run(":spawn twice 1")["ok"])
        self.assertTrue(self.repl.run(":wait 1")["ok"])
        self.assertEqual(run("four 6"), ("16", 3))
        self.assertEqual(run("four 7"), ("18", 0))
        # A new `drop` is part of code that was compiled without it.
        for code in ("let token = type { id : u8 }",
                     "let id_of (t : moved token) : u8 = t.id",
                     "let wrap (n : u8) : u8 = id_of { id = n }"):
            self.assertTrue(self.repl.run(code)["ok"], code)
        self.assertEqual(run("wrap 9")[0], "9")
        self.assertEqual(run("wrap 8"), ("8", 0))
        run("let drop (t : moved token) : unit = match t with | { id } -> ()")
        value, compiled = run("wrap 7")
        self.assertEqual(value, "7")
        self.assertGreater(compiled, 0)

    # A `drop` runs where a value of its type ends, which no source names.
    def test_unnamed_drop_is_kept(self):
        for code in ("let token = type { id : u8 }",
                     "let drop (t : moved token) : unit requires t.id < 5 = "
                     "match t with | { id } -> ()"):
            self.assertTrue(self.repl.run(code)["ok"], code)
        self.assertFalse(self.repl.run("(let t : token = { id = 7 } in t.id)")["ok"])
        self.assertTrue(self.repl.run("(let t : token = { id = 3 } in t.id)")["ok"])

    # A cell that only adds functions looks at the ones it uses (#1783).
    def test_new_functions_cost_what_they_use(self):
        def goals(code):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
            return r["stats"]["goals"], r["stats"]["smt"]
        half = "let half (x : u8) : u8 ensures result <= x = x / 2"
        n, smt = goals(half)
        self.assertGreater(smt, 0)
        self.assertEqual(goals("let inc (a : u8) : u16 = a + 1")[0], 1)
        # It counts what it uses, by the proofs that still stand.
        self.assertEqual(goals("let use (y : u8) : u8 ensures result <= y "
                               "= half y")[0], n + 1)
        self.assertEqual(goals("use 9")[1], 0)
        # A new contract is what later definitions are proved against.
        self.assertTrue(self.repl.run(
            ":redef let inc (a : u8) : u16 requires a < 9 = a + 1")["ok"])
        r = self.repl.run("let far (b : u8) : u16 = inc b")
        self.assertFalse(r["ok"], r)
        # A definition that was left out still has its names.
        r = self.repl.run("let y : u8 = 3")
        self.assertIn("shadows", kinds(r, "error")[0]["text"])

    # A refused cell leaves no proof that a later one could take for its own.
    def test_refused_functions_are_not_known(self):
        self.assertTrue(self.repl.run(
            "let inc (a : u8) : u16 = a + 1")["ok"])
        bad = "let bad (x : u8) : u8 = x + 1"
        for _ in range(2):
            r = self.repl.run(bad + "\nlet good (x : u8) : u16 = inc x")
            self.assertFalse(r["ok"], r)
        self.assertFalse(self.repl.run("good 3")["ok"])
        r = self.repl.run("let good (x : u8) : u8 = inc x")
        self.assertFalse(r["ok"], r)

    # A new `drop` changes functions that were proved without it.
    def test_new_drop_is_proved_where_it_runs(self):
        for code in ("let token = type { id : u8 }",
                     "let id_of (t : moved token) : u8 = t.id",
                     "let wrap (n : u8) : u8 = id_of { id = n }"):
            self.assertTrue(self.repl.run(code)["ok"], code)
        drop = ("let drop (t : moved token) : unit requires t.id < 5 = "
                "match t with | { id } -> ()")
        r = self.repl.run(drop)
        self.assertFalse(r["ok"], r)
        self.assertTrue(self.repl.run("wrap 9")["ok"])
        self.assertTrue(self.repl.run(
            drop.replace(" requires t.id < 5", ""))["ok"])
        self.assertTrue(self.repl.run("wrap 9")["ok"])

    # The limit is Z3's resource count, not the clock (#332).
    def test_solver_limit(self):
        code = ("let ordered (a : int{0..59999}) (b : int{0..59999}) "
                "(c : int{0..59999}) : bool requires a <= b ensures result "
                "= let x : u32 = a * c in let y : u32 = b * c in x <= y")
        [now] = kinds(self.repl.run(":limit"), "info")
        self.assertIn("200000000", now["text"])
        self.assertTrue(self.repl.run(":limit 1000")["ok"])
        r = self.repl.run(code)
        self.assertFalse(r["ok"], r)
        self.assertIn(":limit", kinds(r, "error")[-1]["text"])
        self.assertTrue(self.repl.run(":limit 200000000")["ok"])
        self.assertTrue(self.repl.run(code)["ok"])
        # A proof made under one limit answers under a smaller one.
        self.repl.run(":limit 1000")
        r = self.repl.run("1 + 1")
        self.assertTrue(r["ok"], r)
        self.assertFalse(self.repl.run(":limit -3")["ok"])

    def test_define_and_evaluate(self):
        r = self.repl.run("let sum (a : u8) (b : u8) : u16 = a + b")
        self.assertTrue(r["ok"], r)
        [d] = kinds(r, "defined")
        self.assertEqual(d["name"], "sum")
        self.assertEqual(d["type"], "(a : u8) -> (b : u8) -> u16")
        self.assertTrue(all(p["status"] == "proved" for p in kinds(r, "proof")))
        r = self.repl.run("sum 200 100")
        self.assertTrue(r["ok"], r)
        [v] = kinds(r, "value")
        self.assertEqual((v["type"], v["value"]), ("u16", "300"))

    def test_bare_expressions_evaluate(self):
        # An expression at column 1 is any expression, not only a
        # metaprogram's invocation as in a file: on its own, after a
        # definition in the same cell, and several to a cell.
        r = self.repl.run("1 + 2")
        self.assertTrue(r["ok"], r)
        self.assertEqual([(v["type"], v["value"]) for v in kinds(r, "value")],
                         [("i32", "3")])
        r = self.repl.run("let three : u8 = 3\nthree + 1")
        self.assertTrue(r["ok"], r)
        self.assertEqual([v["value"] for v in kinds(r, "value")], ["4"])
        r = self.repl.run("three * 2\nif three < 5 then 1 else 0")
        self.assertTrue(r["ok"], r)
        self.assertEqual([v["value"] for v in kinds(r, "value")], ["6", "1"])
        # A `-` at column 1 starts a new expression; an indented one carries
        # the subtraction on.
        r = self.repl.run("three\n-1")
        self.assertEqual([v["value"] for v in kinds(r, "value")], ["3", "-1"])
        r = self.repl.run("three\n  - 1")
        self.assertEqual([v["value"] for v in kinds(r, "value")], ["2"])

    def test_environment_builds_up(self):
        self.repl.run("let double (x : u8) : u16 = x + x")
        self.repl.run("let quad (x : u8) : u32 = double x + double x")
        r = self.repl.run("quad 255")
        self.assertEqual(kinds(r, "value")[0]["value"], "1020")

    def test_function_parameter_passed_to_a_generic(self):
        # A function that passes its own function parameter to a generic
        # higher-order function leaves the environment able to run (#1694).
        r = self.repl.run(
            "let any (t : type) (n : t) (p : t -> bool) : bool = p n\n"
            "let wrap (n : u8) (p : u8 -> bool) : bool = any n p")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("1 + 1")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "value")[0]["value"], "2")
        r = self.repl.run("wrap 5 (let (x : u8) => x > 3)")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "value")[0]["value"], "true")

    def test_constants_show_their_value(self):
        r = self.repl.run("let limit : u8 = 200")
        [d] = kinds(r, "defined")
        self.assertEqual((d["name"], d["type"], d["value"]), ("limit", "u8", "200"))

    def test_failed_obligation_is_not_committed(self):
        r = self.repl.run("let bad (a : u8) (b : u8) : u8 = a + b")
        self.assertFalse(r["ok"])
        [p] = [p for p in kinds(r, "proof") if p["status"] == "failed"]
        self.assertIn("overflow", p["text"])
        self.assertEqual(p["where"]["cell"], 1)
        self.assertIn("a", p["counterexample"])
        r = self.repl.run(":env")
        self.assertIn("empty", kinds(r, "info")[0]["text"])

    def test_call_outside_precondition_fails_before_running(self):
        self.repl.run("let small (a : u8) : u8 requires a < 10 = a")
        r = self.repl.run("small 20")
        self.assertFalse(r["ok"])
        self.assertTrue(any(p["status"] == "failed" for p in kinds(r, "proof")))
        self.assertEqual(kinds(r, "value"), [])

    def test_theory_and_trusting(self):
        # A theory, and `import T trusting`, work in the REPL as in a file
        # (ADR 0036): the import changes nothing in the module that declares
        # T, and a lemma over T is proved from its axioms.
        r = self.repl.run("@trusted\n"
                          "let theory T @allow(trivial_model) = sig\n"
                          "  let sort s\n"
                          "  let spec f : (x : s) -> u8\n"
                          "  let axiom small (x : s) ensures f x < 10\n"
                          "end")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("import T trusting")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("let lemma l (x : T.s) : unit ensures T.f x < 11 = ()")
        self.assertTrue(r["ok"], r)
        self.assertTrue(kinds(r, "proof"), r)
        self.assertTrue(all(p["status"] == "proved" for p in kinds(r, "proof")))

    def test_no_shadowing(self):
        self.repl.run("let f (a : u8) : u8 = a")
        r = self.repl.run("let f (a : u8) : u8 = 0")
        self.assertFalse(r["ok"])
        self.assertIn("f'", kinds(r, "error")[0]["text"])
        self.assertIn(":redef", kinds(r, "error")[0]["text"])

    def test_redefinition_reverifies_dependents(self):
        r = self.repl.run("let step (a : u8) : u8\n"
                          "  requires a < 100\n"
                          "  ensures result > a && result <= a + 2\n"
                          "= a + 1")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("let twice (a : u8) : u8 requires a < 50 = step (step a)")
        self.assertTrue(r["ok"], r)
        self.assertEqual(self.repl.run("twice 3")["events"][-1]["value"], "5")
        # A stronger precondition breaks twice's proof, so it is refused.
        r = self.repl.run(":redef let step (a : u8) : u8\n"
                          "  requires a < 10\n"
                          "  ensures result > a && result <= a + 2\n"
                          "= a + 1")
        self.assertFalse(r["ok"], r)
        self.assertTrue(any(p["status"] == "failed" and p["name"] == "twice"
                            for p in kinds(r, "proof")), r)
        self.assertEqual(self.repl.run("twice 3")["events"][-1]["value"], "5")
        # A new body that keeps the contract is committed, and callers use it.
        r = self.repl.run(":redef let step (a : u8) : u8\n"
                          "  requires a < 100\n"
                          "  ensures result > a && result <= a + 2\n"
                          "= a + 2")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "redefined")[0]["name"], "step")
        self.assertEqual(self.repl.run("twice 3")["events"][-1]["value"], "7")

    def test_redefining_nothing(self):
        r = self.repl.run(":redef let ghost (a : u8) : u8 = a")
        self.assertFalse(r["ok"])
        self.assertIn("no 'ghost'", kinds(r, "error")[0]["text"])

    def test_type_command(self):
        self.repl.run("let sum (a : u8) (b : u8) : u16 = a + b")
        r = self.repl.run(":type sum")
        self.assertEqual(kinds(r, "type")[0]["type"], "(a : u8) -> (b : u8) -> u16")
        r = self.repl.run(":type sum 1 2")
        self.assertEqual(kinds(r, "type")[0]["type"], "u16")

    def test_proof_command(self):
        self.repl.run("let sum (a : u8) (b : u8) : u16 = a + b")
        r = self.repl.run(":proof sum")
        self.assertTrue(kinds(r, "proof"))
        self.assertTrue(all(p["name"] == "sum" for p in kinds(r, "proof")))

    def test_forget(self):
        self.repl.run("let f (a : u8) : u8 = a")
        self.repl.run("let g (a : u8) : u8 = f a")
        r = self.repl.run(":forget f")
        self.assertFalse(r["ok"])
        self.assertTrue(any("'g'" in e["text"] for e in kinds(r, "info")), r)
        self.assertTrue(self.repl.run(":forget g")["ok"])
        self.assertTrue(self.repl.run(":forget f")["ok"])
        self.assertIn("empty", kinds(self.repl.run(":env"), "info")[0]["text"])

    def test_reset(self):
        self.repl.run("let f (a : u8) : u8 = a")
        self.repl.run(":reset")
        self.assertTrue(self.repl.run("let f (a : u8) : u8 = a")["ok"])

    def test_records(self):
        self.repl.run("let pixel = type { r : u8; g : u8 }")
        r = self.repl.run("let make (v : u8) : pixel = { r = v; g = 7 }")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("make 3")
        self.assertEqual(kinds(r, "value")[0]["value"], "{ r = 3; g = 7 }")
        # A one-field record comes back from codegen as its one scalar, in
        # a register, not through a pointer.
        self.repl.run("let wrap = type { a : u8 }")
        r = self.repl.run("let five : wrap = { a = 5 }")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "defined")[0]["value"], "{ a = 5 }")
        self.repl.run("let deep = type { w : wrap }")
        r = self.repl.run("let inner (v : u8) : deep = { w = { a = v } }\ninner 9")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "value")[0]["value"], "{ w = { a = 9 } }")

    def test_distinct_types(self):
        # A distinct type shows as the conversion that makes it, and the
        # conversions the expander writes, `length#of`, are not echoed.
        r = self.repl.run("let length = type u32")
        self.assertTrue(r["ok"], r)
        self.assertEqual([e["name"] for e in kinds(r, "defined")], ["length"])
        r = self.repl.run("let l : length = length 5")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "defined")[0]["value"], "length 5")
        # Each cell defines a distinct type with the one it wraps, since
        # `pixels` adds an unwrapping overload to `size#of`.
        r = self.repl.run("let temp = type i16")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("let size = type u16\nlet pixels = type size")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("temp (-3)\npixels (size 7)")
        self.assertTrue(r["ok"], r)
        self.assertEqual([v["value"] for v in kinds(r, "value")],
                         ["temp (-3)", "pixels (size 7)"])

    def test_floats(self):
        # f32 and f64 values show as the shortest literal that reads back
        # as the same value, without the suffix: the type says which.
        r = self.repl.run("let third (x : f32) : f32 = x / 3.0")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("third 1.0f32\n0.1 + 0.2f64\n-0.0f32\n1.0e30 * 1.0e10f32")
        self.assertTrue(r["ok"], r)
        self.assertEqual([(v["type"], v["value"]) for v in kinds(r, "value")],
                         [("f32", "0.33333334"), ("f64", "0.30000000000000004"),
                          ("f32", "-0.0"), ("f32", "inf")])
        self.repl.run("let point = type { x : f32; y : f64 }")
        r = self.repl.run("let make (s : f32) : point = { x = s; y = 2.0e-3 }")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("make 0.5f32")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "value")[0]["value"], "{ x = 0.5; y = 0.002 }")

    def test_metaprograms_extend_the_environment(self):
        self.repl.run("let pixel = type { r : u8; g : u8 } @derive(eq)")
        r = self.repl.run("eq_pixel { r = 1; g = 2 } { r = 1; g = 2 }")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "value")[0]["value"], "true")

    def test_user_operator(self):
        r = self.repl.run("let meta operator ( ** ) : prec 8 right = "
                          "let (a) (b) => `( mul $a $b )")
        self.assertTrue(r["ok"], r)
        r = self.repl.run("let six : u8 = 1 + 2 ** 3")
        self.assertTrue(r["ok"], r)
        self.assertEqual(kinds(r, "defined")[0]["value"], "7")

    def test_unproved_needs_allow(self):
        loop = ("let spin (n : u8) : u8 =\n"
                "  let i : mutable u8 = 0 in\n"
                "  while i < n do i <- i + 1 done; i")
        r = self.repl.run(loop)
        self.assertFalse(r["ok"], r)
        self.assertTrue(any(p["status"] == "unproved" for p in kinds(r, "proof")), r)
        self.repl.run(":allow spin")
        r = self.repl.run(loop)
        self.assertTrue(r["ok"], r)

    def test_errors_point_into_the_cell(self):
        self.repl.run("let f (a : u8) : u8 = a")
        r = self.repl.run("let g (a : u8) : u8 =\n  f a b")
        self.assertFalse(r["ok"])
        [e] = kinds(r, "error")[:1]
        self.assertEqual(e["where"]["cell"], 2)
        self.assertEqual(e["where"]["line"], 2)

    def test_bad_request(self):
        self.repl.proc.stdin.write("not json\n")
        self.repl.proc.stdin.flush()
        reply = json.loads(self.repl.proc.stdout.readline())
        self.assertFalse(reply["ok"])


STEP = ("let step (a : u64) : u64\n"
        "  requires a < 1000\n"
        "  ensures result = 1\n"
        "= 1")
TOTAL = ("let total (n : u64) : u64\n"
         "  requires n <= 8000000000\n"
         "= let s : mutable u64 = 0 in\n"
         "  for i in 0 .. n\n"
         "    invariant s <= 2 * i\n"
         "  do s <- s + step 5 done;\n"
         "  s")
# Long enough to still be running while the next few cells are checked:
# code a task runs counts its calls, which costs a few nanoseconds each.
LONG = 1000000000
# step is called by chunk, which many calls, so a change to step's contract
# swaps step and chunk together, between two calls of chunk.
CHUNK = ("let chunk (k : u64) : u64\n"
         "  requires k <= 1000\n"
         "  ensures result <= 2 * k\n"
         "= let s : mutable u64 = 0 in\n"
         "  for i in 0 .. k\n"
         "    invariant s <= 2 * i\n"
         "  do s <- s + step 5 done;\n"
         "  s")
MANY = ("let many (n : u64) : u64\n"
        "  requires n <= 8000000\n"
        "= let s : mutable u64 = 0 in\n"
        "  for i in 0 .. n\n"
        "    invariant s <= 2000 * i\n"
        "  do s <- s + chunk 1000 done;\n"
        "  s")
WEAKER = (":redef let step (a : u64) : u64 requires a < 1000 "
          "ensures result <= 2 = 2")


class LiveTest(unittest.TestCase):
    """Tasks, and redefinition while they run (ADR 0031)."""

    def setUp(self):
        self.repl = Repl()
        self.assertTrue(self.repl.run(STEP)["ok"])
        self.assertTrue(self.repl.run(TOTAL)["ok"])

    def tearDown(self):
        self.repl.close()

    def spawn(self):
        r = self.repl.run(f":spawn total {LONG}")
        self.assertTrue(r["ok"], r)
        [t] = kinds(r, "task")
        self.assertEqual(t["status"], "running")
        return t["name"]

    def test_tasks_finish_with_a_value(self):
        r = self.repl.run(":spawn total 1000")
        self.assertEqual(kinds(r, "task")[0]["name"], "1")
        r = self.repl.run(":wait 1")
        [t] = kinds(r, "task")
        self.assertEqual((t["status"], t["type"], t["value"]), ("done", "usize", "1000"))
        self.assertEqual(kinds(self.repl.run(":tasks"), "task")[0]["value"], "1000")

    # A recursion that is a loop in a cell is one in a task too, where every
    # call is counted (#1784).
    def test_deep_recursion_in_a_task(self):
        for code in ("let rec down (n : u32) (x : u8) : u8 decreases n = "
                     "if n = 0 then x else down (n - 1) (x ^ 1)",
                     "let rec even (n : u32) : bool decreases n = "
                     "if n = 0 then true else odd (n - 1)\n"
                     "let rec odd (n : u32) : bool decreases n = "
                     "if n = 0 then false else even (n - 1)"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
        for n, (expr, value) in enumerate((("down 20000001 6", "7"),
                                           ("even 20000001", "false")), 1):
            self.assertTrue(self.repl.run(f":spawn {expr}")["ok"])
            [t] = kinds(self.repl.run(f":wait {n}"), "task")
            self.assertEqual((t["status"], t["value"]), ("done", value))
        # And with a record as the result, in a cell as well.
        self.repl.run("let pair = type { a : u32; b : u32 }")
        r = self.repl.run("let rec walk (n : u32) (x : u32) : pair "
                          "decreases n = if n = 0 then { a = x; b = n } "
                          "else walk (n - 1) (x ^ 1)")
        self.assertTrue(r["ok"], r)
        [v] = kinds(self.repl.run("walk 20000001 6"), "value")
        self.assertEqual(v["value"], "{ a = 7; b = 0 }")

    # The code a call started in stays until the call ends, however often
    # the definition changes meanwhile (#1795).
    def test_code_in_use_is_not_freed(self):
        def work(k):
            return ("let work (k : u64) : u64 requires k <= 4000000000 "
                    "ensures result <= 100 = let s : mutable u64 = 0 in "
                    "for i in 0 .. k invariant s <= 96 "
                    f"do s <- (s * 31 + i) % 97 done; (s & 1) + {k}")
        for code in (work(1),
                     "let outer (n : u64) : u64 requires n <= 1000 = "
                     "let s : mutable u64 = 0 in "
                     "for i in 0 .. n invariant s <= 100 * i "
                     "do s <- s + work 20000000 done; s"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
        self.assertTrue(self.repl.run(":spawn outer 60")["ok"])
        for k in range(2, 12):
            r = self.repl.run(":redef " + work(k))
            self.assertTrue(r["ok"], r)
            time.sleep(0.15)
        [t] = kinds(self.repl.run(":wait 1"), "task")
        self.assertEqual(t["status"], "done", t)

    # The counts stay right when a call is a definition's last act: a change
    # that does not refine gets in between two of them, and only there.
    def test_swap_between_last_calls(self):
        for code in ("let unit_of (a : u64) : u64 requires a < 1000 "
                     "ensures result = 1 = 1",
                     "let via (a : u64) : u64 requires a < 1000 "
                     "ensures result <= 2 = unit_of a",
                     "let sum (n : u64) : u64 requires n <= 8000000000 = "
                     "let s : mutable u64 = 0 in "
                     "for i in 0 .. n invariant s <= 2 * i "
                     "do s <- s + via 5 done; s"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
        self.assertTrue(self.repl.run(f":spawn sum {LONG // 4}")["ok"])
        r = self.repl.run(":redef let unit_of (a : u64) : u64 "
                          "requires a < 1000 ensures result <= 2 = 2")
        self.assertTrue(r["ok"], r)
        [t] = kinds(self.repl.run(":wait 1"), "task")
        self.assertGreater(int(t["value"]), LONG // 4)

    def test_refinement_swaps_into_a_running_task(self):
        task = self.spawn()
        # The same contract and a new body: proved against the old contract,
        # so it is swapped in while the task runs.
        r = self.repl.run(":redef let step (a : u64) : u64 requires a < 1000 "
                          "ensures result = 1 = 2 - 1")
        self.assertTrue(r["ok"], r)
        [d] = kinds(r, "redefined")
        self.assertIn("swapped into running task " + task, d["text"])
        self.assertEqual(self.repl.run("total 10")["events"][-1]["value"], "10")
        r = self.repl.run(":wait " + task)
        self.assertEqual(kinds(r, "task")[0]["value"], str(LONG))

    def test_a_change_that_does_not_refine_waits_for_the_task(self):
        task = self.spawn()
        # total still verifies with this step, but the running task was
        # proved against `result = 1`, which the new body breaks.
        # It would have to be swapped together with total, which the task
        # never leaves.
        r = self.repl.run(WEAKER)
        self.assertFalse(r["ok"], r)
        text = kinds(r, "error")[0]["text"]
        self.assertIn("can only be swapped together", text)
        self.assertRegex(text, r"stayed inside [^;]*'total'")
        self.assertEqual(self.repl.run("total 10")["events"][-1]["value"], "10")
        self.repl.run(":wait " + task)
        r = self.repl.run(WEAKER)
        self.assertTrue(r["ok"], r)
        self.assertEqual(self.repl.run("total 10")["events"][-1]["value"], "20")

    def test_a_contract_change_swaps_with_its_callers(self):
        self.assertTrue(self.repl.run(CHUNK)["ok"])
        self.assertTrue(self.repl.run(MANY)["ok"])
        n = LONG // 1000
        r = self.repl.run(f":spawn many {n}")
        [t] = kinds(r, "task")
        # chunk still verifies with the weaker step, and many relies only on
        # chunk's contract, so step and chunk are swapped together at a
        # moment when the task is between two calls of chunk.
        r = self.repl.run(WEAKER)
        self.assertTrue(r["ok"], r)
        [d] = kinds(r, "redefined")
        self.assertIn("swapped into running task " + t["name"], d["text"])
        self.assertIn("no task was running 'chunk' or 'step'", d["text"])
        value = int(kinds(self.repl.run(":wait " + t["name"]), "task")[0]["value"])
        # Every chunk ran wholly old code or wholly new code.
        self.assertEqual(value % 1000, 0)
        self.assertGreater(value, LONG)
        self.assertLessEqual(value, 2 * LONG)

    def test_forget_waits_for_the_task(self):
        task = self.spawn()
        r = self.repl.run(":forget total")
        self.assertFalse(r["ok"], r)
        self.assertIn("running task", kinds(r, "error")[0]["text"])
        r = self.repl.run(":reset")
        self.assertFalse(r["ok"], r)
        self.repl.run(":wait " + task)
        self.assertTrue(self.repl.run(":forget total")["ok"])

    def test_unrelated_definitions_while_a_task_runs(self):
        task = self.spawn()
        r = self.repl.run("let other (a : u8) : u8 = a")
        self.assertTrue(r["ok"], r)
        self.assertEqual(self.repl.run("other 4")["events"][-1]["value"], "4")
        self.assertEqual(kinds(self.repl.run(":tasks"), "task")[0]["status"], "running")

    def test_metaprograms_redefine_with_pia_live(self):
        r = self.repl.run("let meta faster () = redefine `( let step (a : u64) : u64 "
                          "requires a < 1000 ensures $!result = 1 = 1 + 0 )")
        self.assertTrue(r["ok"], r)
        task = self.spawn()
        r = self.repl.run("faster ()")
        self.assertTrue(r["ok"], r)
        [d] = kinds(r, "redefined")
        self.assertEqual(d["name"], "step")
        self.assertIn("swapped into running task " + task, d["text"])
        # It stays redefined in later cells.
        self.assertTrue(self.repl.run("let after : u8 = 1")["ok"])
        r = self.repl.run(":source step")
        self.assertTrue(r["ok"], r)


# `spread` in cells (#2019).
class SpreadTest(unittest.TestCase):
    def setUp(self):
        self.repl = Repl()
        self.fill("i")
        for code in ("let once () : u32 = let xs : mutable [u32; 64] = zeros "
                     "in (fill xs; xs.[9])",
                     "let rec spin (n : u32) : u32 decreases n = if n = 0 "
                     "then once () else (let _ = once () in spin (n - 1))"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)

    def tearDown(self):
        if not self.repl.proc.stdin.closed:
            self.repl.close()

    def fill(self, i, redef=""):
        r = self.repl.run(f"{redef}let fill (dst : out mutable [u32]) : unit "
                          f"= spread {i} in 0 .. len dst do dst.[{i}] <- 7 done")
        self.assertTrue(r["ok"], r)

    def once(self):
        r = self.repl.run("once ()")
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["events"][-1]["value"], "7")

    def test_runs(self):
        self.once()

    # The code a spread's workers ran is freed right after.
    def test_redefined(self):
        for k in range(10):
            self.fill("ij"[k % 2], ":redef ")
            self.once()

    # A worker runs an inner spread itself (#2021).
    def test_nested(self):
        for code in ("let both (ys : out mutable [u32]) : unit "
                     "= spread i in 0 .. len ys do ys.[i] <- once () done",
                     "let sevens () : bool = "
                     "let ys : mutable [u32; 64] = zeros in "
                     "(both ys; ys.[0] = 7 && ys.[63] = 7)",
                     "sevens ()"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
        self.assertEqual(r["events"][-1]["value"], "true")

    # Quitting ends a task that is still spreading.
    def test_quit_while_a_task_spreads(self):
        r = self.repl.run(":spawn spin 4000000000")
        self.assertTrue(r["ok"], r)
        self.once()
        self.repl.close()
        self.assertEqual(self.repl.proc.returncode, 0)


COUNT = ("let count : mutable u8\n"
         "  invariant count <= 100\n"
         "= 0")
BUMP = "let bump () : unit = if count < 100 then count <- count + 1 else ()"
HITS = ("let hits : mutable u64\n"
        "  invariant hits <= 8000000000\n"
        "= 0")
HIT = "let hit () : unit = if hits < 8000000000 then hits <- hits + 1 else ()"
RUN = ("let run (n : u64) : unit\n"
       "  requires n <= 8000000000\n"
       "= for i in 0 .. n do hit () done")


BOXES = ("let oom = type | OutOfMemory\n"
         "let heap = type | Heap\n"
         "let box = let (@unsized t : type) (r : region) => "
         "type { slot : borrowed(r) mutable [t]; state : int }\n"
         "let meta Shape (t : type) : concept = sig\n"
         "  let area : (s : t) -> u32 ensures result <= 10000\n"
         "end\n"
         "let square = type { side : u8 }\n"
         "let area (s : square) : u32 ensures result <= 10000 =\n"
         "  if s.side <= 100 then s.side * s.side else 10000\n"
         "let perimeter (s : square) : u32 = 4 * s.side\n"
         # A box of a square on each turn, and a call through its table.
         "let spin (n : u64) : u64\n"
         "  requires n <= 1000000000\n"
         "= let s : mutable u64 = 0 in\n"
         "  for i in 0 .. n\n"
         "    invariant s <= 10000 * i\n"
         "  do (let v : square = { side = 3 } in\n"
         "      match make Heap v with\n"
         "      | Ok b -> (let c : mutable box Shape = b in s <- s + area c)\n"
         "      | Err _ -> ())\n"
         "  done;\n"
         "  s")
SPINS = 200000000
REFINED = (":redef let area (s : square) : u32 ensures result <= 10000 =\n"
           "  if s.side <= 50 then s.side * s.side + 1 else 10000")
WIDER = (":redef let meta Shape (t : type) : concept = sig\n"
         "  let area : (s : t) -> u32 ensures result <= 10000\n"
         "  let perimeter : (s : t) -> u32\n"
         "end")


class BoxTest(unittest.TestCase):
    """Boxes over a concept, and their tables across redefinitions
    (ADR 0071, section 6a)."""

    def setUp(self):
        self.repl = Repl()
        r = self.repl.run(BOXES)
        self.assertTrue(r["ok"], r)

    def tearDown(self):
        self.repl.close()

    def value(self, code):
        return self.repl.run(code)["events"][-1]["value"]

    def test_a_table_calls_the_implementation_through_its_slot(self):
        self.assertEqual(self.value("spin 10"), "90")
        self.assertTrue(self.repl.run(REFINED)["ok"])
        self.assertEqual(self.value("spin 10"), "100")

    def test_an_implementation_that_breaks_the_concept_is_refused(self):
        r = self.repl.run(":redef let area (s : square) : u32 = 20000")
        self.assertFalse(r["ok"], r)
        failed = [p for p in kinds(r, "proof") if p["status"] == "failed"]
        self.assertTrue(any("Shape<square>" in p["name"] for p in failed), r)
        self.assertEqual(self.value("spin 10"), "90")

    def test_tables_while_a_task_holds_boxes(self):
        r = self.repl.run(f":spawn spin {SPINS}")
        [t] = kinds(r, "task")
        # A new body proved against the old contract goes into the slot
        # the table's entry calls, and the task's boxes carry on.
        self.assertTrue(self.repl.run(REFINED)["ok"])
        # A new requirement would change the tables the task indexes.
        r = self.repl.run(WIDER)
        self.assertFalse(r["ok"], r)
        self.assertIn("'Shape' is a concept that running code uses",
                      kinds(r, "error")[0]["text"])
        r = self.repl.run(":wait " + t["name"])
        value = int(kinds(r, "task")[0]["value"])
        self.assertGreaterEqual(value, 9 * SPINS)
        self.assertLessEqual(value, 10 * SPINS)
        # With no task left, the concept changes and its tables are made
        # again.
        r = self.repl.run(WIDER)
        self.assertTrue(r["ok"], r)
        self.assertEqual(self.value("spin 10"), "100")


class StateTest(unittest.TestCase):
    """Top-level state, its invariant, and migration (ADR 0031, "State")."""

    def setUp(self):
        self.repl = Repl()

    def tearDown(self):
        self.repl.close()

    def value(self, code):
        r = self.repl.run(code)
        self.assertTrue(r["ok"], r)
        return kinds(r, "value")[0]["value"]

    def test_state_persists_between_cells(self):
        r = self.repl.run(COUNT)
        self.assertTrue(r["ok"], r)
        [d] = kinds(r, "defined")
        self.assertEqual((d["name"], d["type"], d["value"]), ("count", "mutable u8", "0"))
        r = self.repl.run(BUMP)
        # The state is not a parameter the caller sees.
        self.assertEqual(kinds(r, "defined")[0]["type"], "() -> unit")
        self.value("bump ()")
        self.value("bump ()")
        self.assertEqual(self.value("count"), "2")
        self.value("count <- 7")
        self.assertEqual(self.value("count"), "7")
        self.assertEqual(self.value("count + 1"), "8")

    def test_the_invariant_is_kept(self):
        self.assertTrue(self.repl.run(COUNT)["ok"])
        r = self.repl.run("count <- 200")
        self.assertFalse(r["ok"], r)
        [p] = [e for e in kinds(r, "proof") if e["status"] == "failed"]
        self.assertEqual(p["where"], {"cell": 1, "line": 2, "column": 19})
        r = self.repl.run("let tick () : unit = count <- count + 1")
        self.assertFalse(r["ok"], r)
        r = self.repl.run("let bad : mutable u8\n  invariant bad <= 3\n= 4")
        self.assertFalse(r["ok"], r)
        self.assertEqual(self.value("count"), "0")

    def test_loops_keep_the_invariant(self):
        for code in (HITS, HIT, RUN):
            self.assertTrue(self.repl.run(code)["ok"], code)
        self.value("run 1000")
        self.assertEqual(self.value("hits"), "1000")

    def test_migration(self):
        self.assertTrue(self.repl.run(COUNT)["ok"])
        self.assertTrue(self.repl.run(BUMP)["ok"])
        self.value("bump ()")
        self.value("bump ()")
        r = self.repl.run(":redef let count : mutable u16 invariant count <= 1000 "
                          "= old count * 10")
        self.assertTrue(r["ok"], r)
        [d] = kinds(r, "redefined")
        self.assertEqual((d["type"], d["value"], d["text"]),
                         ("mutable u16", "20", "migrated from mutable u8"))
        self.value("bump ()")
        self.assertEqual(self.value("count"), "21")
        # Back to u8 cannot hold every value the old invariant allows.
        r = self.repl.run(":redef let count : mutable u8 invariant count <= 100 "
                          "= old count")
        self.assertFalse(r["ok"], r)
        self.assertEqual(self.value("count"), "21")
        # Without `old`, a redefinition starts again.
        r = self.repl.run(":redef let count : mutable u8 invariant count <= 100 = 5")
        self.assertTrue(r["ok"], r)
        self.assertEqual(self.value("count"), "5")
        r = self.repl.run("let fresh : mutable u8 = old fresh")
        self.assertFalse(r["ok"], r)

    def test_a_drop_that_uses_state_runs(self):
        for code in ("let last : mutable u8 = 0",
                     "let token = type { id : u8 }",
                     "let drop (t : moved token) : unit\n"
                     "  ensures last = t.id\n"
                     "= match t with | { id } -> last <- id",
                     "let use (i : u8) : u8\n  ensures last = i\n"
                     "= let t : token = { id = i } in t.id"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
        # `use` names neither the state nor the drop that writes it (#1792).
        self.assertEqual(self.value("use 7"), "7")
        self.assertEqual(self.value("last"), "7")
        self.value("(let t : token = { id = 9 } in t.id)")
        self.assertEqual(self.value("last"), "9")

    # An expression takes the states of the session and binds the instances
    # of generic statics, here in one call.
    def test_a_state_and_a_generic_static_together(self):
        for code in ("let closed : mutable u8 = 0",
                     "let file = type { id : u8 }",
                     "let drop (f : moved file) : unit\n"
                     "= match f with | { id } -> closed <- id",
                     "let node = let (t : type) => type { v : t }",
                     "let node.count (t : type) : mutable u8 = 0",
                     "let bump (t : type) (x : t) : u8\n"
                     "= if node.count t < 9 then node.count t <- "
                     "node.count t + 1 else (); node.count t",
                     "let three : u8 = 3",
                     "let use (i : u8) : u8\n"
                     "= let f : file = { id = i } in bump f.id"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
        self.assertEqual(self.value("use 7"), "1")
        self.assertEqual(self.value("closed"), "7")
        self.assertEqual(self.value("bump three"), "2")
        self.assertEqual(self.value("use 8"), "3")
        self.assertEqual(self.value("closed"), "8")

    def test_a_task_owns_its_state(self):
        for code in (HITS, HIT, RUN):
            self.assertTrue(self.repl.run(code)["ok"], code)
        r = self.repl.run(f":spawn run {LONG}")
        [t] = kinds(r, "task")
        for code in ("hits", "hits <- 0",
                     ":redef let hits : mutable u64 invariant hits <= 9000000000 "
                     "= old hits"):
            r = self.repl.run(code)
            self.assertFalse(r["ok"], r)
            self.assertIn("belongs to a running task", kinds(r, "error")[0]["text"])
        # A new body for hit that keeps its contract, and so the invariant,
        # is swapped into the task.
        r = self.repl.run(":redef let hit () : unit = "
                          "if hits < 7999999999 then hits <- hits + 1 else ()")
        self.assertTrue(r["ok"], r)
        self.assertIn("swapped into running task", kinds(r, "redefined")[0]["text"])
        # One that can break it is not.
        r = self.repl.run(":redef let hit () : unit = hits <- hits + 1")
        self.assertFalse(r["ok"], r)
        self.repl.run(":wait " + t["name"])
        self.assertEqual(self.value("hits"), str(LONG))

    def test_only_state_has_an_invariant(self):
        r = self.repl.run("let f (a : u8) : u8\n  invariant a <= 3\n= a")
        self.assertFalse(r["ok"], r)
        self.assertIn("belongs to a state", kinds(r, "error")[0]["text"])

    # A static of a plain type is a state named through it (ADR 0120);
    # import_test.py has those of generic types.
    def test_static(self):
        r = self.repl.run("let node.count : mutable u32 = 0")
        self.assertFalse(r["ok"], r)
        self.assertIn("not a type", kinds(r, "error")[0]["text"])
        for code in ("let node = type { v : u32 }",
                     "let node.count : mutable u32 = 4",
                     "node.count <- 8"):
            r = self.repl.run(code)
            self.assertTrue(r["ok"], r)
        [v] = kinds(self.repl.run("node.count"), "value")
        self.assertEqual(v["value"], "8")
        r = self.repl.run(":redef let node.count : mutable u32 "
                          "invariant node.count <= 9 = 3")
        self.assertTrue(r["ok"], r)
        self.assertFalse(self.repl.run("node.count <- 10")["ok"])
        self.assertTrue(self.repl.run(":forget node.count")["ok"])
        self.assertFalse(self.repl.run("node.count")["ok"])

    def test_stack_depths_need_an_object(self):
        self.assertTrue(self.repl.run("let half (x : u32) : u32 = x / 2")["ok"])
        r = self.repl.run("let deep () : usize = stack half")
        self.assertFalse(r["ok"], r)
        self.assertIn("build it with piac", kinds(r, "error")[0]["text"])


class TextTest(unittest.TestCase):
    def test_pipe(self):
        script = (
            "(* a comment is not a cell *)\n"
            "let sum (a : u8) (b : u8) : u16\n"
            "  ensures result >= a\n"
            "= a + b\n"
            "sum 1 2\n"
            ":type sum\n")
        run = subprocess.run([PIA, "repl"], input=script, capture_output=True,
                             text=True, timeout=120)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("sum : (a : u8) -> (b : u8) -> u16", run.stdout)
        self.assertIn("- : u16 = 3", run.stdout)

    def test_a_generator(self):
        script = (
            "let up (n : int{0..9}) : gen u8\n"
            "  ensures len result = n\n"
            "= for i in 0 .. n invariant len yielded = i do yield i + 5 done\n"
            "let total (n : int{0..9}) : u8\n"
            "= let t : mutable u8 = 0 in\n"
            "  for x in up n do t <- t +| x done; t\n"
            "total 3\n"
            "up 2\n"
            "up 0\n"
            "let twice (t : type) (x : t) : gen t = yield x; yield x\n"
            "twice true\n")
        run = subprocess.run([PIA, "repl"], input=script, capture_output=True,
                             text=True, timeout=120)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("up : (n : int{0..9}) -> gen u8", run.stdout)
        self.assertIn("- : u8 = 18", run.stdout)
        self.assertIn("- : gen u8 = <generator, at 5>", run.stdout)
        self.assertIn("- : gen u8 = <generator, at its end>", run.stdout)
        self.assertIn("- : gen bool = <generator, at true>", run.stdout)

    def test_secrets_are_checked_as_compiled(self):
        run = subprocess.run(
            [PIA, "repl"], capture_output=True, text=True, timeout=120,
            input="let key = type { raw : u32 } @secret(open_key)\n"
                  "let open_key (k : key) : u32\n  tells k\n= k.raw\n"
                  "let hide (x : u32) : key = { raw = x }\n"
                  "let mix (k : key) : key = { raw = k.raw ^ 3 }\n"
                  "open_key (mix (hide 5))\n"
                  "let part (k : key) (n : u32{1..}) : key = { raw = k.raw / n }\n"
                  "open_key (part (hide 5) 2)\n")
        self.assertIn("- : u32 = 6", run.stdout)
        self.assertIn("the compiled code of 'part' divides a secret, or by "
                      "one", run.stdout)
        self.assertEqual(run.returncode, 1)

    def test_a_task(self):
        with open("tests/debug/waits.pia") as f:
            tasks = f.read().split("let main")[0]
        run = subprocess.run(
            [PIA, "repl"], capture_output=True, text=True, timeout=120,
            input=tasks + "run (total 4)\nrun (double 21)\n")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("- : u32 = 12", run.stdout)
        self.assertIn(" = 42", run.stdout)
        run = subprocess.run(
            [PIA, "repl"], capture_output=True, text=True, timeout=120,
            input=tasks + "wait (double 3)\n")
        self.assertEqual(run.returncode, 1)
        self.assertIn("this cell waits, and nothing would resume it",
                      run.stdout)

    def test_pipe_failure_exit_status(self):
        run = subprocess.run([PIA, "repl"], input="let bad (a : u8) : u8 = a + 1\n",
                             capture_output=True, text=True, timeout=120)
        self.assertEqual(run.returncode, 1)
        self.assertIn("failed: '+' does not overflow u8", run.stdout)
        self.assertIn("counterexample: a = 255", run.stdout)


if __name__ == "__main__":
    PIA = sys.argv.pop(1)
    import os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import shard
    shard.main(sys.modules[__name__])
