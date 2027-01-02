"""Random Pia programs with a reference interpreter.

A program is made as source and as Python closures at once, so what it does on
given inputs (the witness) is known without piac. Arithmetic follows
docs/tour.md, "Integers": an operator works at one type, and what does not fit
wraps, saturates or, under the default mode, is undefined (`Undefined`), which
piac has to refuse.

`Program(seed)` is one program; `tools/audit/audit.py` asks piac about it. A
type is an int's name, "bool", ("rec", name), ("var", name), ("arr", type, n)
or, for a local that views an array, ("slice", type, n).
"""
import random
import re

BITS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "i8": 8, "i16": 16, "i32": 32, "i64": 64, "usize": 64}
INTS = [t for t in BITS if t != "usize"]


class Undefined(Exception):
    """The program does, on its witness, what the default mode must refuse."""


def lo(t): return -(1 << (BITS[t] - 1)) if t[0] == "i" else 0
def hi(t): return (1 << (BITS[t] - (t[0] == "i"))) - 1


def fit(v, t, mode):
    if lo(t) <= v <= hi(t): return v
    if mode == "wrap": return (v - lo(t)) % (1 << BITS[t]) + lo(t)
    if mode == "saturate": return max(lo(t), min(hi(t), v))
    raise Undefined


class View:
    """A run of elements that a name sees; arrays see all of their own list."""
    def __init__(s, cells, at=0, n=None): s.cells, s.at, s.n = cells, at, len(cells) - at if n is None else n
    def get(s, i): return s.cells[s.at + i]
    def set(s, i, v): s.cells[s.at + i] = v


def copy(v):
    if isinstance(v, dict): return {k: copy(x) for k, x in v.items()}
    if isinstance(v, View): return View([copy(v.get(i)) for i in range(v.n)])
    if isinstance(v, tuple): return (v[0], copy(v[1]))
    return v


def lit(v, t):
    if t == "bool": return "true" if v else "false"
    return f"(-{-v}{t})" if v < 0 else f"{v}{t}"


FEATURES = {"loops", "states", "slices", "generics", "lambdas", "variants", "calls", "contracts"}


class Program:
    def __init__(s, seed, features=FEATURES, known=()):
        s.r = random.Random(seed); s.n = 0
        s.recs = {}; s.roots = {}; s.lent = set(); s.vars = {}; s.fns = []; s.states = []; s.decls = []
        s.features = features
        s.known = known     # programs that an open issue is known to refuse, left out until it is closed
        s.mode = s.r.choice(["proof", "wrap", "wrap", "saturate"])
        s.exact = True      # False once piac is not expected to follow every value
        s.depth = 0
        s.program()

    def has(s, f, p): return f in s.features and s.r.random() < p
    def name(s, p): s.n += 1; return f"{p}_{s.n}"

    def show(s, t):
        if isinstance(t, str): return t
        if t[0] == "arr": return f"[{s.show(t[1])}; {t[2]}]"
        if t[0] == "slice": return f"[{s.show(t[1])}]"
        return t[1]

    def scalar(s): return "bool" if s.r.random() < .12 else s.r.choice(INTS)

    def types(s):
        for _ in range(s.r.randint(1, 2)):
            n = s.name("rec"); fs = []
            for _ in range(s.r.randint(1, 3)):
                k = s.r.random()
                t = s.scalar() if k < .65 else ("arr", s.r.choice(INTS), s.r.randint(1, 3)) if k < .85 or not s.recs else ("rec", s.r.choice(list(s.recs)))
                fs.append((s.name("f"), t))
            s.recs[n] = fs
            s.types_shown.append(n); s.decls.append(f"let {n} = type {{ " + "; ".join(f"{f} : {s.show(t)}" for f, t in fs) + " }")
        if s.has("variants", .6):
            n = s.name("var"); cs = []
            for _ in range(s.r.randint(2, 3)):
                k = s.r.random()
                cs.append((s.name("C"), None if k < .3 else s.scalar() if k < .7 else ("rec", s.r.choice(list(s.recs)))))
            s.vars[n] = cs
            s.decls.append(f"let {n} = type " + " ".join(f"| {c}" + (f" of {s.show(t)}" if t else "") for c, t in cs))

    def type(s):
        k = s.r.random()
        if k < .5: return s.scalar()
        if k < .7: return ("rec", s.r.choice(list(s.recs)))
        if k < .78 and s.vars: return ("var", s.r.choice(list(s.vars)))
        return ("arr", s.scalar() if s.r.random() < .8 else ("rec", s.r.choice(list(s.recs))), s.r.randint(1, 4))

    def number(s, t):
        k = s.r.random()
        if k < .55: v = s.r.randint(-3, 9)
        elif k < .8: v = s.r.choice([lo(t), hi(t), hi(t) - 1, lo(t) + 1, hi(t) // 2, hi(t) // 2 + 1])
        else: v = s.r.randint(lo(t), hi(t))
        return v if lo(t) <= v <= hi(t) else abs(v) % 7

    def value(s, t):
        if t == "bool": return s.r.random() < .5
        if isinstance(t, str): return s.number(t)
        if t[0] == "rec": return {f: s.value(x) for f, x in s.recs[t[1]]}
        if t[0] == "arr": return View([s.value(t[1]) for _ in range(t[2])])
        c, p = s.r.choice(s.vars[t[1]]); return (c, s.value(p) if p else None)

    def literal(s, v, t):
        if isinstance(t, str): return lit(v, t)
        if t[0] == "rec": return "{ " + "; ".join(f"{f} = {s.literal(v[f], x)}" for f, x in s.recs[t[1]]) + " }"
        if t[0] == "arr": return "[" + "; ".join(s.literal(v.get(i), t[1]) for i in range(t[2])) + "]"
        p = dict(s.vars[t[1]])[v[0]]; return v[0] if p is None else f"({v[0]} {s.literal(v[1], p)})"

    # Places: (source, type, get(env), set(env, v), writable)
    def places(s, scope, want=None, write=False):
        out = []
        def walk(src, t, get, put, w):
            if write and not s.may_write(src, t, scope): w = False
            if (want is None or t == want) and (w or not write) and not (isinstance(t, tuple) and t[0] == "slice"): out.append((src, t, get, put))
            if isinstance(t, tuple) and t[0] == "rec":
                for f, x in s.recs[t[1]]:
                    walk(f"{src}.{f}", x, lambda e, f=f: get(e)[f], lambda e, v, f=f: get(e).__setitem__(f, v), w)
            if isinstance(t, tuple) and t[0] in ("arr", "slice"):
                if t[0] == "slice" or s.r.random() < .5 and s.depth < 3: i, at = s.index(scope, t[2])
                else: k = s.r.randrange(t[2]); i, at = str(k), lambda e, k=k: k
                walk(f"{src}.[{i}]", t[1], lambda e: get(e).get(at(e)), lambda e, v: get(e).set(at(e), v), w)
        for n, (t, w) in scope.items(): walk(n, t, lambda e, n=n: e[n], lambda e, v, n=n: e.__setitem__(n, v), w)
        return out

    def fresh(s, t, scope, d=0):
        """An expression that makes a new value where piac wants one: a literal of arrays, or of records with them."""
        if isinstance(t, tuple) and t[0] == "arr":
            xs = [s.fresh(t[1], scope, d + 2) for _ in range(t[2])]
            return "[" + "; ".join(a for a, _ in xs) + "]", lambda e: View([g(e) for _, g in xs])
        if isinstance(t, tuple) and t[0] == "rec" and s.arrays(t):
            fs = [(f, *s.fresh(x, scope, d + 1)) for f, x in s.recs[t[1]]]
            return "{ " + "; ".join(f"{f} = {a}" for f, a, _ in fs) + " }", lambda e: {f: g(e) for f, _, g in fs}
        return s.expr(t, scope, d)

    def may_write(s, src, t, scope):
        """Whether piac takes an assignment to this place, or a call that writes it."""
        root = src.split(".")[0]; kind = s.roots.get(root, "local"); steps = src.count(".")
        if isinstance(t, tuple) and t[0] == "arr" and (kind != "local" or steps): return False    # no whole array but a local's or a field's
        if ".[" in src and kind == "local" and "local record array element" in s.known and isinstance(scope[root][0], tuple) and scope[root][0][0] == "rec": return False
        if re.match(r"\w+\.\w+\.\w+", src): return False      # a field of a field of a record
        return root not in s.lent or "write beside a slice" not in s.known

    def arrays(s, t):
        return isinstance(t, tuple) and (t[0] == "arr" or t[0] == "rec" and any(s.arrays(x) for _, x in s.recs[t[1]]))

    def index(s, scope, n):
        s.depth += 1
        try:
            if s.r.random() < .5 or s.depth > 3: k = s.r.randrange(n); return str(k), lambda e: k
            a, f = s.expr("u8", scope, 2); j = s.name("j"); return f"(let {j} : u8 = {a} in {j} % {n})", lambda e: f(e) % n
        finally: s.depth -= 1

    def expr(s, t, scope, d=0):
        """Source and meaning of an expression of type t."""
        r = s.r.random()
        if d >= 3 or r < .25:
            ps = s.places(scope, t) if s.r.random() < .85 else []
            if ps: p = s.r.choice(ps); return p[0], lambda e: copy(p[2](e))
            v = s.value(t); return s.literal(v, t), lambda e: copy(v)
        if r < .35:
            c, fc = s.expr("bool", scope, d + 1); a, fa = s.expr(t, scope, d + 1); b, fb = s.expr(t, scope, d + 1)
            return f"(if {c} then {a} else {b})", lambda e: fa(e) if fc(e) else fb(e)
        if r < .47:
            c = s.call(t, scope, d)
            if c: return c
        if isinstance(t, tuple):
            if t[0] == "rec":
                fs = [(f, *s.expr(x, scope, d + 1)) for f, x in s.recs[t[1]]]
                return "{ " + "; ".join(f"{f} = {a}" for f, a, _ in fs) + " }", lambda e: {f: g(e) for f, _, g in fs}
            if t[0] == "arr":
                xs = [s.expr(t[1], scope, d + 2) for _ in range(t[2])]
                return "[" + "; ".join(a for a, _ in xs) + "]", lambda e: View([g(e) for _, g in xs])
            c, p = s.r.choice(s.vars[t[1]])
            if p is None: return c, lambda e: (c, None)
            a, f = s.expr(p, scope, d + 1); return f"({c} {a})", lambda e: (c, f(e))
        if t == "bool":
            if s.r.random() < .3:
                a, f = s.expr(t, scope, d + 1); b, g = s.expr(t, scope, d + 1); o = s.r.choice(["&&", "||"])
                return f"({a} {o} {b})", (lambda e: f(e) and g(e)) if o == "&&" else (lambda e: f(e) or g(e))
            u = s.r.choice(INTS); a, f = s.expr(u, scope, d + 1); b, g = s.expr(u, scope, d + 1)
            o = s.r.choice(["<", "<=", ">", ">=", "=", "<>"])
            ops = {"<": lambda x, y: x < y, "<=": lambda x, y: x <= y, ">": lambda x, y: x > y, ">=": lambda x, y: x >= y, "=": lambda x, y: x == y, "<>": lambda x, y: x != y}[o]
            return f"({a} {o} {b})", lambda e: ops(f(e), g(e))
        m = s.mode; k = s.r.random()
        if m == "safe": k = s.r.choice([.1, .2, .5, .6])      # a lambda is proved for every argument
        if k < .15:      # a conversion
            u = s.r.choice([x for x in INTS if x != t]); a, f = s.expr(u, scope, d + 1); n = s.name("k")
            if lo(u) < lo(t) or hi(u) > hi(t):     # kept in range first: narrowing is a goal in every mode
                h = min(hi(t), hi(u)); a = f"({a} & {lit(h, u)})"; g = f; f = lambda e: g(e) & h
            q = s.name("j"); return f"(let {q} : {u} = {a} in let {n} : {t} = {q} in {n})", f
        a, f = s.expr(t, scope, d + 1)
        if k < .27:
            n = s.r.randrange(BITS[t]); left = s.r.random() < .5 and m != "safe"
            if left: return f"({a} << {n})", lambda e: fit(f(e) << n, t, m)
            return f"({a} >> {n})", lambda e: f(e) >> n
        b, g = s.expr(t, scope, d + 1)
        if k < .42:
            o = s.r.choice("/%"); v = s.r.choice([2, 3, 7, hi(t)] + ([-1, -2, lo(t)] if t[0] == "i" else []))
            def div(x, y):
                q = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
                return fit(q, t, m) if o == "/" else x - q * y
            if s.r.random() < .5: return f"({a} {o} {lit(v, t)})", lambda e: div(f(e), v)
            n = s.name("d")
            return f"(let {n} : {t} = {b} in if {n} <> {lit(0, t)} then {a} {o} {n} else {lit(v, t)})", lambda e: (lambda y: div(f(e), y) if y else v)(g(e))
        if k < .57:
            o = s.r.choice("&|^"); ops = {"&": lambda x, y: x & y, "|": lambda x, y: x | y, "^": lambda x, y: x ^ y}[o]
            return f"({a} {o} {b})", lambda e: ops(f(e), g(e))
        if k < .65:
            o = s.r.choice("+-"); return f"({a} {o}| {b})", lambda e: fit(f(e) + g(e) if o == "+" else f(e) - g(e), t, "saturate")
        o = s.r.choice("++--*"); ops = {"+": lambda x, y: x + y, "-": lambda x, y: x - y, "*": lambda x, y: x * y}[o]
        return f"({a} {o} {b})", lambda e: fit(ops(f(e), g(e)), t, m)

    def call(s, t, scope, d):
        """A call that gives a t and writes nothing."""
        s.calls_made += 1
        fs = [f for f in s.fns if f["gives"] == t and not f["writes"] and not (s.mode == "safe" and s.states)]
        gen = s.has("generics", .3)
        if gen and not (isinstance(t, tuple) and t[0] == "var"):
            c, fc = s.expr("bool", scope, d + 1); a, fa = s.expr(t, scope, d + 1); b, fb = s.expr(t, scope, d + 1)
            def both(e): x, y = fa(e), fb(e); return x if fc(e) else y
            if not isinstance(t, str): s.exact = False
            s.needs_pick = True
            return f"(pick<{s.show(t)}> {c} {a} {b})", both
        if s.has("lambdas", .3) and isinstance(t, str) and t != "bool":
            x, fx = s.expr(t, scope, d + 1); p, q = s.name("p"), s.name("q")
            caps = {n: (u, False) for n, (u, w) in scope.items() if isinstance(u, str) and not (n in s.states_of and "capture a state" in s.known)}
            caps = dict(s.r.sample(sorted(caps.items()), min(len(caps), 2)))
            keep, s.mode = s.mode, "safe"
            b, fb = s.expr(t, {**caps, p: (t, False)}, 2)
            s.mode = keep
            used = [n for n in caps if n in b.replace("(", " ").replace(")", " ").replace(".", " ").split()]
            s.needs_twice.add(t)
            def run(e): i = {n: e[n] for n in used}; return fb({**i, p: fb({**i, p: fx(e)})})
            return f"(twice_{t} {x} (let [{', '.join(used)}] ({p} : {t}) : {t} => {b}))".replace("let [] ", "let "), run
        if not fs: return None
        f = s.r.choice(fs); args = [s.expr(u, scope, d + 1) for _, u, _ in f["params"]]
        if not f["unfolds"]: s.exact = False
        return "(" + " ".join([f["name"], *(a for a, _ in args)] or ["()"]) + ")", lambda e: f["run"]([g(e) for _, g in args], e)

    def says(s): return "" if s.mode == "proof" else f" @overflow({s.mode})"

    def stmts(s, scope, n, d=0):
        """A block's statements as source lines and a meaning. Adds its names to scope."""
        out = []
        for _ in range(n): out.append(s.stmt(scope, d))
        def run(e):
            for _, _, f in out: f(e)
        return [(a, b) for a, b, _ in out], run

    def block(s, scope, n, d):
        inner = dict(scope); ls, run = s.stmts(inner, n, d)
        return "(" + s.join(ls, "()") + ")", run

    @staticmethod
    def join(ls, last): return "".join(a + (" in\n  " if b else ";\n  ") for a, b in ls) + last

    def stmt(s, scope, d):
        """(source, is a let, meaning)"""
        r = s.r.random(); u = []
        if r < .3 or not s.places(scope, None, True):
            t = s.type(); w = s.r.random() < .7; a, f = (s.fresh if w else s.expr)(t, scope); n = s.name("x")
            scope[n] = (t, w)
            if w and t[0] == "rec" and s.arrays(t) and "constant array in a local record" in s.known:    # right once it is assigned
                return f"let {n} : mutable {s.show(t)} = {a} in\n  ({n} <- {a})", False, lambda e: e.__setitem__(n, f(e))
            return f"let {n} : {'mutable ' if w else ''}{s.show(t)} = {a}", True, lambda e: e.__setitem__(n, f(e))
        if r < .36 and "slices" in s.features:
            ps = [(src, t, g) for src, t, g, _ in s.places(scope) if scope[src.split(".")[0]][1] and src.split(".")[0] not in s.states_of and isinstance(t, tuple) and t[0] == "arr"]
            if "slice in a local array of records" in s.known: ps = [p for p in ps if ".[" not in p[0] or s.roots.get(p[0].split(".")[0], "local") != "local"]
            if ps:
                src, t, g = s.r.choice(ps); s.lent.add(src.split(".")[0]); a = s.r.randrange(t[2]); b = s.r.randint(a + 1, t[2]); n = s.name("s"); scope[n] = (("slice", t[1], b - a), True)
                return f"let {n} : mutable = {src}.[{a} .. {b}]", True, lambda e: e.__setitem__(n, View(g(e).cells, g(e).at + a, b - a))
        if r < .5 and d < 2:
            c, f = s.expr("bool", scope, 1); a, g = s.block(scope, s.r.randint(1, 2), d + 1); b, h = s.block(scope, s.r.randint(0, 2), d + 1)
            return f"(if {c} then {a} else {b})", False, lambda e: (g if f(e) else h)(e)
        if r < .57 and d < 2 and s.vars:
            t = ("var", s.r.choice(list(s.vars))); a, f = s.expr(t, scope, 1); arms = {}; src = []
            for c, p in s.vars[t[1]]:
                n = s.name("m"); b, g = s.block({**scope, **({n: (p, False)} if p else {})}, s.r.randint(0, 2), d + 1)
                arms[c] = (n, p, g); src.append(f"| {c}{' ' + n if p else ''} -> {b}")
            def run(e):
                v = f(e); n, p, g = arms[v[0]]
                if p: e[n] = v[1]
                g(e)
            return f"(match {a} with {' '.join(src)})", False, run
        if r < .68 and d < 2 and "loops" in s.features:
            s.exact = False; k = s.r.randint(0, 4); i = s.name("i")
            if s.r.random() < .6:
                b, g = s.block({**scope, i: ("u8", False)}, s.r.randint(1, 2), d + 1)
                def run(e):
                    for v in range(k): e[i] = v; g(e)
                return f"(for {i} in 0u8 .. {k}u8 do {b} done)", False, run
            b, g = s.block({**scope, i: ("u8", False)}, s.r.randint(1, 2), d + 1); c, f = s.expr("bool", {**scope, i: ("u8", False)}, 2)
            def run(e):
                e[i] = 0
                while e[i] < k and f(e): g(e); e[i] += 1
            return f"(let {i} : mutable u8 = 0 in while {i} < {k}u8 && {c} invariant {i} <= {k}u8 decreases {k}u8 - {i} do {b}; {i} <- {i} + 1u8 done)", False, run
        if r < .8:
            fs = [f for f in s.fns if f["writes"]]
            if fs:
                f = s.r.choice(fs); ps = [p for p in s.places(scope, f["params"][0][1]) if scope[p[0].split(".")[0]][1] and "[" not in p[0] and p[0].split(".")[0] not in s.lent]
                if ps or not f["params"]:
                    if not f["unfolds"]: s.exact = False
                    src, _, g, _ = s.r.choice(ps); rest = {k: v for k, v in scope.items() if k != src.split(".")[0]}     # no other way to what it writes
                    args = [s.expr(u, rest, 2) for _, u, _ in f["params"][1:]]
                    return f"({' '.join([f['name'], src, *(a for a, _ in args)])})", False, lambda e: f["run"]([g(e), *(h(e) for _, h in args)], e)
        p = s.r.choice(s.places(scope, None, True)); a, f = s.fresh(p[1], scope)
        def put(e):
            v = f(e); old = p[2](e)
            if isinstance(old, View) and isinstance(v, View):     # an array is written in place, so views of it see it
                for i in range(v.n): old.set(i, v.get(i))
            elif isinstance(old, dict): write(old, v)
            else: p[3](e, v)
        return f"({p[0]} <- {a})", False, put

    def function(s):
        """A helper: of scalars, of anything, or one that writes its first parameter."""
        n = s.name("g"); writes = s.r.random() < .4; ps = []
        if writes: ps.append((s.name("a"), s.r.choice([("rec", s.r.choice(list(s.recs))), ("arr", s.scalar(), s.r.randint(1, 3))]), True))
        for _ in range(s.r.randint(0 if writes else 1, 2)): ps.append((s.name("a"), s.scalar() if s.r.random() < .7 else s.type(), False))
        keep = s.exact; s.exact = True; made = s.calls_made
        scope = {**s.state_scope(), **{p: (t, w) for p, t, w in ps}}; s.roots.update({p: "param" for p, _, _ in ps})
        ls, run = s.stmts(scope, s.r.randint(0, 3)); gives = "unit" if writes else s.type()
        a, f = ("()", lambda e: None) if writes else s.expr(gives, scope)
        unfolds = s.exact and not writes and all(isinstance(t, str) for _, t, _ in ps) and isinstance(gives, str) and not s.states
        unfolds = unfolds and "[" not in s.join(ls, a)    # callers see into a helper only when it computes on scalars
        s.exact = keep
        twin = ""; plain = unfolds and not ls and s.calls_made == made and "contracts" in s.features
        sig = " ".join(f"({p} : {'inout mutable ' if w else ''}{s.show(t)})" for p, t, w in ps)
        if plain and s.r.random() < .7:
            s.decls.append(f"let spec {n}_spec {sig} : {gives}{s.says()} = {a}")
            twin = f"\n  ensures result = {n}_spec {' '.join(p for p, _, _ in ps)}\n"; s.twins[n] = [t for _, t, _ in ps]
        s.decls.append(f"let {n} {sig} : {s.show(gives) if gives != 'unit' else 'unit'}{s.says()}{twin} =\n  {s.join(ls, a)}")
        names = [p for p, _, _ in ps]
        def go(args, outer):
            e = dict(zip(names, args)); e.update({k: outer[k] for k in s.states_of}); run(e); v = f(e)
            for k in s.states_of: outer[k] = e[k]
            return v
        s.fns.append({"sig": f"let {n} : " + " -> ".join(f"({p} : {'inout mutable ' if w else ''}{s.show(t)})" for p, t, w in ps) + f" -> {s.show(gives) if gives != 'unit' else 'unit'}", "name": n, "params": ps, "gives": gives, "writes": writes, "run": go, "unfolds": unfolds})

    def state_scope(s): return {n: (t, True) for n, t, _ in s.states}

    def program(s):
        s.needs_pick = False; s.types_shown = []; s.needs_twice = set(); s.states_of = []; s.calls_made = 0; s.twins = {}
        s.types(); s.head = len(s.decls)
        if s.has("states", .3):
            for _ in range(s.r.randint(1, 2)):
                t = s.scalar() if s.r.random() < .6 else ("arr", s.r.choice(INTS), s.r.randint(1, 4)); n = s.name("st"); v = s.value(t); s.states.append((n, t, v)); s.states_of.append(n); s.roots[n] = "state"
                s.decls.append(f"let {n} : mutable {s.show(t)} = {s.literal(v, t)}")
        if "calls" in s.features:
            for _ in range(s.r.randint(0, 3)): s.function()
        ps = [(s.name("a"), s.scalar() if s.r.random() < .75 else s.type()) for _ in range(s.r.randint(1, 3))]
        ps = [(n, t if t != ("var",) else "u8") for n, t in ps]
        scope = {**s.state_scope(), **{n: (t, False) for n, t in ps}}
        s.steps = [s.stmt(scope, 0) for _ in range(s.r.randint(2, 6))]; s.gives = s.scalar()
        s.last, s.result = s.expr(s.gives, scope); s.params, s.scope = ps, scope

    def prelude(s):
        """The generic functions that the program calls."""
        h = []
        if s.needs_pick: h.append("let pick (t : type) (c : bool) (x : t) (y : t) : t = if c then x else y")
        for t in sorted(s.needs_twice): h.append(f"let twice_{t} (x : {t}) (f : {t} -> {t}) : {t} = f (f x)")
        return h

    def run(s, args):
        """The result and the final value of each name, from the given arguments and the first states."""
        e = {n: copy(v) for n, _, v in s.states}; e.update({n: copy(v) for (n, _), v in zip(s.params, args)})
        for _, _, f in s.steps: f(e)
        return s.result(e), e

    def leaves(s, src, t, v):
        """Each scalar that can be read from a value: (source, type, value)."""
        if isinstance(t, str): return [(src, t, v)]
        if t[0] == "rec": return [x for f, u in s.recs[t[1]] for x in s.leaves(f"{src}.{f}", u, v[f])]
        if t[0] == "var": return []
        return [x for i in range(v.n) for x in s.leaves(f"{src}.[{i}]", t[1], v.get(i))]


def write(old, v):
    for k, x in v.items():
        if isinstance(x, dict): write(old[k], x)
        elif isinstance(x, View):
            for i in range(x.n): old[k].set(i, x.get(i))
        else: old[k] = x
