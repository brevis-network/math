"""External, deterministic grading of elaborated cost expressions.

No proof, field element, input word, CM witness, or model is evaluated.
The only results used are a program depth and an exponent upper grade.
This is independent arithmetic, not a kernel tactic.
"""

import argparse
from collections import Counter
import sys
from pathlib import Path

sys.setrecursionlimit(50000)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("path", type=Path, help="ast.txt written by export.lean")
parser.add_argument("--landmarks", action="store_true", help="grade several prefixes as well")
args = parser.parse_args()
terms = []
defs = {}
constructors = {}
signature = {}
for line in args.path.read_text(encoding="utf8").splitlines():
    words = line.split()
    tag = words[0]
    if tag == "D":
        defs[words[1]] = int(words[2])
        signature[words[1]] = words[4:]
    elif tag == "I":
        constructors[words[1]] = (int(words[2]), int(words[3]))
    elif tag == "C":
        terms.append((tag, line[2:]))
    else:
        terms.append((tag, *map(int, words[1:])))


# A profile {0:c, i:d, ...} denotes max(c, x_i+d, ...).
# Positive variable names stand for incoming grades. Grades of program
# depths are the depths themselves. Grades of *numerical* exponents have
# the scale 2^(2^r). Hence a sum or product needs one extra level.
class Profile(dict):
    def join(self, other, extra=0):
        result = Profile(self)
        for var, w in other.items():
            if w > result.get(var, -1):
                result[var] = w
        if extra:
            for var in result:
                result[var] += extra
        return result

    def substitute(self, values):
        result = Profile()
        for var, w in self.items():
            if var in values:
                for k, v in values[var].items():
                    if w + v > result.get(k, -1):
                        result[k] = w + v
            elif w > result.get(var, -1):
                result[var] = w
        return result

    def __hash__(self):
        return hash(tuple(sorted(self.items())))


def grade(x):
    if type(x) is Profile:
        return x
    assert type(x) is int and x >= 0
    # Least r >= 0 with x <= 2^(2^r), using only binary lengths.
    b = max(0, x - 1).bit_length()
    return Profile({0: max(0, b - 1).bit_length()})


class Lazy:
    __slots__ = ("term", "env", "value")

    def __init__(self, t, env):
        self.term = t
        self.env = env
        self.value = None

    def force(self):
        if self.value is None:
            self.value = evaluate(self.term, self.env)
            self.env = None
        return self.value


class Projection(Lazy):
    def force(self):
        if self.value is None:
            self.value = force(self.env).get(self.term)
            self.env = None
        return self.value


class Function:
    __slots__ = ("term", "env")

    def __init__(self, t, env):
        self.term = t
        self.env = env


class Partial:
    __slots__ = ("name", "args")

    def __init__(self, name, args):
        self.name = name
        self.args = args


class Constructor:
    __slots__ = ("name", "fields")

    def __init__(self, n, fs):
        self.name = n
        self.fields = fs

    def get(self, i):
        return force(self.fields[i])


class Dropped:
    def __init__(self, n, i):
        self.name = n
        self.position = i


def force(x):
    if isinstance(x, Dropped):
        raise RuntimeError(f"Demanded erased argument {x.name}[{x.position}]")
    return x.force() if isinstance(x, Lazy) else x


def delayed(t, env):
    if terms[t][0] == "V":
        return env[~terms[t][1]]
    return Lazy(t, env)


def evaluate(t, env):
    op, *xs = terms[t]
    if op == "V":
        return force(env[~xs[0]])
    if op == "C":
        return constant(xs[0])
    if op == "N":
        return xs[0]
    if op == "L":
        return Function(t, env)
    if op == "Z":
        return evaluate(xs[1], env + (delayed(xs[0], env),))
    if op == "A":
        return apply(evaluate(xs[0], env), tuple(delayed(u, env) for u in xs[1:]))
    if op == "P":
        return evaluate(xs[1], env).get(xs[0])
    raise ValueError((t, op, xs))


def apply(fn, actuals):
    while actuals:
        fn = force(fn)
        if type(fn) is Function:
            t = fn.term
            env = fn.env
            while actuals and terms[t][0] == "L":
                t = terms[t][1]
                env += (actuals[0],)
                actuals = actuals[1:]
            fn = evaluate(t, env)
        elif type(fn) is Partial:
            args = fn.args + actuals
            if fn.name in memoized:
                return call(fn.name, args)
            return primitive(fn.name, args)
        else:
            raise TypeError(("Expected function", type(fn)))
    return force(fn)


globals_table = {}


def constant(n):
    if n in globals_table:
        return globals_table[n]
    if n in memoized:
        r = Partial(n, ())
    elif n in defs:
        r = evaluate(defs[n], ())
    elif n in constructors and constructors[n] == (0, 0):
        r = Constructor(n, ())
    else:
        r = Partial(n, ())
    globals_table[n] = r
    return r


# Primitive constructors and recursors occurring in the demanded fragment.
ops = "add sub mul div mod pow lt le size log2 bit gcd magA magB negA negB".split()
operators = ["BinaryPT.Op." + x for x in ops]
for n in operators:
    constructors[n] = (0, 0)
for n in ["prim", "seq", "pair", "branch", "loop"]:
    constructors["BinaryPT.Prog." + n] = (
        0,
        1 if n == "prim" else (2 if n in ("seq", "pair") else 3),
    )
arity = {
    "Fin.casesOn": 4,
    "Fin.succAbove": 3,
    "Fin.val": 2,
    "Nat.casesAuxOn": 4,
    "BinaryPT.Op.casesOn": 18,
    "id": 2,
    "Eq.ndrec": 6,
    "Eq.rec": 6,
    "Eq.casesOn": 6,
    "Eq.mpr": 4,
    "Eq.mp": 4,
    "OfNat.ofNat": 3,
    "Nat.size": 1,
    "HAdd.hAdd": 6,
    "HMul.hMul": 6,
    "Max.max": 4,
    "Nat.succ": 1,
}
for c in ["PSigma", "Prod", "PProd", "Subtype", "Sigma"]:
    constructors[c + ".mk"] = (2, 2)
    arity[c + ".casesOn"] = 5
    for k in ["fst", "snd", "val", "property"]:
        arity[c + "." + k] = 3

used = Counter()


def primitive(n, xs):
    if n in constructors:
        z = sum(constructors[n])
    elif n in arity:
        z = arity[n]
    else:
        raise RuntimeError(f"Uninterpreted constant used as a function: {n}")
    if z > len(xs):
        return Partial(n, xs)
    used[n] += 1
    if n == "BinaryPT.Prog.prim":
        r = Profile({0: 0})
    elif n.startswith("BinaryPT.Prog."):
        r = Profile()
        for x in xs[:z]:
            r = r.join(force(x))
        r = r.join({}, 1)
    elif n in constructors:
        r = Constructor(n, xs[constructors[n][0] : z])
    elif n in ("Eq.ndrec", "Eq.rec", "Eq.mp", "Eq.mpr"):
        r = xs[3]
    elif n == "Eq.casesOn":
        r = xs[5]
    elif n == "Fin.val":
        r = force(xs[1])
    elif n == "Fin.succAbove":
        j, x = force(xs[1]), force(xs[2])
        assert type(j) is int and type(x) is int and 0 <= x < 3 and 0 <= j < 4
        r = x + int(x >= j)
    elif n == "Fin.casesOn":
        j = force(xs[2])
        assert type(j) is int and 0 <= j < 4
        r = apply(xs[3], (j, Dropped(n, 1)))
    elif n == "Nat.casesAuxOn":
        j = force(xs[1])
        assert type(j) is int and 0 <= j <= 4
        r = xs[2] if j == 0 else apply(xs[3], (j - 1,))
    elif n == "BinaryPT.Op.casesOn":
        r = xs[2 + operators.index(force(xs[1]).name)]
    elif n.endswith(".casesOn"):
        r = apply(xs[4], (Projection(0, xs[3]), Projection(1, xs[3])))
    elif n.endswith((".fst", ".snd", ".val", ".property")):
        r = force(xs[2]).get(int(n.endswith((".snd", ".property"))))
    elif n in ("OfNat.ofNat", "id"):
        r = xs[1]
    elif n == "Nat.size":
        x = force(xs[0])
        assert type(x) is int and x >= 0
        r = x.bit_length()
    elif n == "Nat.succ":
        r = grade(force(xs[0])).join({}, 1)
    elif n == "Max.max":
        r = grade(force(xs[2])).join(grade(force(xs[3])))
    elif n in ("HAdd.hAdd", "HMul.hMul"):
        r = grade(force(xs[4])).join(grade(force(xs[5])), 1)
    else:
        raise ValueError(n)
    return apply(r, xs[z:])


# A declaration returning a first-order estimate is evaluated on fresh
# profile variables. Substitution then gives a bound for every call. Other
# arguments, including higher-order callbacks, are cached by identity.
progs = {"BinaryPT.P", "BinaryPT.Sub"}
small = {"BinaryPT.Small", "BinaryPT.Bounded"}
families = {
    "BinaryPT." + f
    for f in "PF PF₂ PFOnList Params PField PPlan PGeoInput PGeometry PChoices Plane.JetData CurveBranch.tables".split()
}
families.add("_private.QuantPT.PlaneMinors.0.BinaryPT.Plane.RowData")
results = progs | small | families
keep = results | {"PSigma", "Prod", "Nat", "Fin", "autoParam", "BinaryPT.Op", "BinaryPT.Prim"}
memoized = {}
cache = {}
for n, shape in signature.items():
    if len(shape) < 2 or shape[-1] not in results:
        continue
    active = [
        i
        for i, x in enumerate(shape[:-1])
        if x.lstrip("@") in keep and x not in ("@Nat", "@Fin", "@Prod")
    ]
    memoized[n] = (active, tuple(Dropped(n, i) for i in range(len(shape) - 1)))
    cache[n] = {}


def pair(a, b):
    return Constructor("PSigma.mk", (a, b))


def expose(v, t):
    if t in progs:
        return (v.get(0), grade(v.get(1).get(0)))
    if t in small:
        return (grade(v.get(0)),)
    if t == "Nat":
        return (grade(v),)
    raise ValueError(t)


def pack(t, values):
    if t in progs:
        return pair(values[0], pair(values[1], Dropped(t, 2)))
    if t in small:
        return pair(values[0], Dropped(t, 1))
    if t == "Nat":
        return values[0]
    raise ValueError(t)


uid = 0
stats = Counter()
bodies = {}


def call(n, actuals):
    global uid
    active, blank = memoized[n]
    k = len(blank)
    if k > len(actuals):
        return Partial(n, actuals)
    types = signature[n]
    res = types[-1]
    bound = res in progs or res in small
    xs = list(blank)
    keys = []
    slots = []
    deps = []
    for i in active:
        x = actuals[i]
        t = types[i]
        if (
            t in progs
            or t in small
            or t in ("BinaryPT.Params", "BinaryPT.PField", "Nat", "BinaryPT.Op")
        ):
            x = force(x)
        if bound and (
            t in progs
            or t in small
            or (t == "Nat" and n in ("BinaryPT.Small.cap", "BinaryPT.Small.pow"))
        ):
            vals = expose(x, t)
            slots.append((i, t, len(deps), len(vals)))
            deps.extend(vals)
        else:
            xs[i] = x
            keys.append(expose(x, t) if t in progs or t in small else x)
    key = tuple(keys)
    table = cache[n]
    if key in table:
        r, variables = table[key]
        stats["hit"] += 1
    else:
        stats["miss"] += 1
        if n not in bodies:
            bodies[n] = evaluate(defs[n], ())
        variables = tuple(range(uid + 1, uid + len(deps) + 1))
        uid += len(deps)
        for i, t, o, c in slots:
            xs[i] = pack(t, [Profile({v: 0}) for v in variables[o : o + c]])
        r = apply(bodies[n], tuple(xs))
        table[key] = (r, variables)
    if slots:
        sub = dict(zip(variables, deps, strict=True))
        r = pack(res, [v.substitute(sub) for v in expose(r, res)])
    return apply(r, actuals[k:])


def run(n):
    p = constant(n)
    k = grade(p.get(1).get(0))
    h = p.get(0)
    assert list(k) == list(h) == [0]
    print(f"{n}  grade={k[0]}  depth={h[0]}")
    return k[0], h[0]


if args.landmarks:
    for n in [
        "BinaryPT.Request.check",
        "BinaryPT.Task.tiny_report",
        "BinaryPT.Task.smooth_report",
        "BinaryPT.CurveBranch.coefficients",
        "BinaryPT.CurveBranch.coordinates",
    ]:
        run(n)
r, h = run("BinaryPT.Raw.computed")
print(f"closed result for exponent: at most 2^(2^{max(9,r,h)+6})")
print("specializations", stats["miss"], "reuses", stats["hit"])
print("primitive rules used:", ", ".join(sorted(used)))
assert max(9, r, h) + 6 <= 65536
