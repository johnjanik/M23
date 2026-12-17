"""Data for `M23.ClassVecCount`, `M23.ClassVecCountR` and `M23.ClassVecSearch`: the fourteen
searches of Result F.

Each search fixes `y` and `z` in M23 and counts the elements `h` of M23 by the cycle type of
`p = y * (h z h^-1)` among a list of targets, by the transitivity of `<y, h z h^-1>`, and by a
test for a real structure.  For the 30 conjugate-pair class vectors (C, X, X^-1), `y` is the
representative of X (`classRepL` or `g2`), `z = y^-1`, and the candidates of the real test are
`h w` for `w` in the centralizer of `y`.  For the 27 rational class vectors (C1, C2, C3), `y`
and `z` are the representatives of C2 and C3, and the candidates are `u w` with `u y u^-1 =
y^-1`.  The expected counters come from `data/m23_three_point_nielsen.json`.

Lean checks every element (membership in M23, commuting with `y`, inverting `y`), the number
of elements of each centralizer (`cen_eq`), and the counters (compiled); nothing here is
trusted.
"""
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from perm23 import ID, N, G1, G2, code, inv, mul  # noqa: E402
import chain  # noqa: E402

ORDER = 10_200_960
TYPES = {"2A": [2] * 8, "3A": [3] * 6, "4A": [4, 4, 4, 4, 2, 2], "5A": [5] * 4,
         "6A": [6, 6, 3, 3, 2, 2], "8A": [8, 8, 4, 2]}
# indices in classRepL
REP = {"3A": 0, "4A": 1, "5A": 2, "6A": 3, "8A": 4, "7": 5, "11": 6, "14": 7, "15": 8}
CENT = {"4A": 32, "5A": 15, "6A": 12, "8A": 8, "7": 14, "11": 11, "14": 14, "15": 15, "23": 23}


def decode(x):
    return tuple((x >> (5 * i)) & 31 for i in range(N))


def class_reps():
    path = os.path.join(HERE, "..", "M23", "Data", "ClassReps.lean")
    text = open(path).read()
    nums = [int(t) for t in __import__("re").findall(r"\((\d+), (\d+)\)", text) for t in t]
    return [decode(nums[2 * k]) for k in range(len(nums) // 2)]


P, TRANS, _ = chain.schreier_sims((G1, G2))


def member(x):
    y = x
    for i, b in enumerate(chain.BASE):
        t = TRANS[i].get(y[b])
        if t is None:
            return False
        y = mul(inv(P.perm(t)), y)
    return y == ID


def cycles(f):
    seen, out = [False] * N, []
    for i in range(N):
        if not seen[i]:
            c, j = [], i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = f[j]
            out.append(c)
    return out


def sym_centralizer(y):
    """All permutations commuting with y: rotate cycles, permute cycles of equal length."""
    cyc = cycles(y)
    by_len = {}
    for c in cyc:
        by_len.setdefault(len(c), []).append(c)
    groups = list(by_len.values())

    def choices(group):
        L = len(group[0])
        for perm in itertools.permutations(range(len(group))):
            for rots in itertools.product(range(L), repeat=len(group)):
                yield [(group[a], group[perm[a]], rots[a]) for a in range(len(group))]

    for combo in itertools.product(*[list(choices(g)) for g in groups]):
        f = [0] * N
        for part in combo:
            for src, dst, r in part:
                L = len(src)
                for k in range(L):
                    f[src[k]] = dst[(k + r) % L]
        yield tuple(f)


def centralizer(y):
    out = sorted(f for f in sym_centralizer(y) if member(f))
    for f in out:
        assert mul(f, y) == mul(y, f)
    return out


def inverter(y):
    """An element u of M23 with u y u^-1 = y^-1."""
    yi = inv(y)
    # a permutation pi with pi y pi^-1 = y^-1: map each cycle of y onto a cycle of y^-1
    cy, ci = cycles(y), cycles(yi)
    pi = [0] * N
    used = [False] * len(ci)
    for c in cy:
        k = next(k for k, d in enumerate(ci) if not used[k] and len(d) == len(c))
        used[k] = True
        for a, b in zip(c, ci[k]):
            pi[a] = b
    pi = tuple(pi)
    assert mul(mul(pi, y), inv(pi)) == yi
    for w in sym_centralizer(y):
        u = mul(pi, w)
        if member(u):
            assert mul(mul(u, y), inv(u)) == yi
            return u
    raise AssertionError


def pair(f):
    return f"({code(f)}, {code(inv(f))})"


def searches():
    reps = class_reps()
    data = json.load(open(os.path.join(HERE, "..", "..", "data",
                                       "m23_three_point_nielsen.json")))["passports"]

    def row(typ, cls):
        rs = [r for r in data if r["type"] == typ and r["classes"] == cls]
        assert len(rs) == 1, cls
        return rs[0]

    out = []
    for X in ["7", "11", "14", "15", "23"]:
        y = G2 if X == "23" else reps[REP[X]]
        c1s = ["2A", "3A", "4A", "5A", "6A", "8A"]
        rows = [row("conjugate_pair", [c, X + "A", X + "B"]) for c in c1s]
        out.append(dict(name=f"(C, {X}A, {X}B)", y=y, z=inv(y), u=ID, rel=True, c1s=c1s,
                        rows=rows, k=CENT[X] ** 2))
    for c2, c3, c1s in [("8A", "8A", ["2A", "3A", "4A", "5A", "6A", "8A"]), ("4A", "8A", ["3A", "4A"]),
                        ("5A", "5A", ["3A", "4A", "5A"]), ("5A", "6A", ["3A", "4A", "5A"]),
                        ("5A", "8A", ["3A", "4A", "5A"]), ("6A", "6A", ["3A", "4A", "5A", "6A"]),
                        ("6A", "8A", ["3A", "4A", "5A", "6A"]), ("4A", "5A", ["4A"]),
                        ("4A", "6A", ["4A"])]:
        y, z = reps[REP[c2]], reps[REP[c3]]
        rows = [row("rational", [c, c2, c3]) for c in c1s]
        out.append(dict(name=f"(C, {c2}, {c3})", y=y, z=z, u=inverter(y), rel=False, c1s=c1s,
                        rows=rows, k=CENT[c2] * CENT[c3]))
    for s in out:
        s["cen"] = centralizer(s["y"])
        assert len(s["cen"]) == round(s["k"] ** 0.5) if s["rel"] else True
        T = len(s["c1s"])
        b = [0] * (2 * T + 1)
        for t, r in enumerate(s["rows"]):
            b[t] = s["k"] * (r["size"] - r["real"])
            b[t + T + 1] = s["k"] * r["real"]
        b[T] = ORDER - sum(b)
        s["buckets"] = b
    return out


HEADER = "/- Generated by `lean/gen/emit.py`.  Do not edit by hand. -/\n"


def emit(out_dir):
    ss = searches()
    lines = [HEADER, "import M23.Kit.Code", "", "namespace M23.Data", "open M23.Kit", ""]
    lines.append("/-- The fourteen searches of Result F: the pairs of codes of `y`, `z` and `u`. -/")
    lines.append("def vecY : List Pair :=\n  [" + ",\n   ".join(pair(s["y"]) for s in ss) + "]\n")
    lines.append("def vecZ : List Pair :=\n  [" + ",\n   ".join(pair(s["z"]) for s in ss) + "]\n")
    lines.append("def vecU : List Pair :=\n  [" + ",\n   ".join(pair(s["u"]) for s in ss) + "]\n")
    lines.append("/-- The elements of `M₂₃` commuting with `y`, for each search. -/")
    lines.append("def vecCen : List (List Pair) :=\n  [" + ",\n   ".join(
        "[" + ", ".join(pair(f) for f in s["cen"]) + "]" for s in ss) + "]\n")
    lines.append("/-- Whether the candidates of the real test are `h * u * w` (the conjugate-pair "
                 "vectors) or `u * w`. -/")
    lines.append("def vecRel : List Bool :=\n  [" + ", ".join(
        "true" if s["rel"] else "false" for s in ss) + "]\n")
    lines.append("/-- The cycle types of the classes `C₁` searched for. -/")
    lines.append("def vecTypes : List (List (List Nat)) :=\n  [" + ",\n   ".join(
        "[" + ", ".join(str(TYPES[c]) for c in s["c1s"]) + "]" for s in ss) + "]\n")
    lines.append("/-- The expected counters: for each class `C₁`, the elements `h` whose triple "
                 "generates `M₂₃` without, then (after one more counter for all other `h`) with, "
                 "a real structure. -/")
    lines.append("def vecBuckets : List (List Nat) :=\n  [" + ",\n   ".join(
        str(s["buckets"]) for s in ss) + "]\n")
    lines.append("end M23.Data")
    path = os.path.join(out_dir, "ClassVec.lean")
    open(path, "w").write("\n".join(lines) + "\n")
    return ss


if __name__ == "__main__":
    ss = emit(os.path.join(HERE, "..", "M23", "Data"))
    for s in ss:
        print(s["name"], len(s["cen"]), s["buckets"])
