"""Data for `M23.ClassReps`: one element of M23 of each cycle type that is used as the
representative of a conjugacy class.

The elements are found among the powers of short words in g1 and g2.  Lean checks that
each is in M23 and has the stated cycle type; nothing here is trusted.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import ID, N, G1, G2, code, inv, mul, power  # noqa: E402

# name, cycle type (lengths at least 2)
WANTED = [("3A", [3] * 6), ("4A", [4, 4, 4, 4, 2, 2]), ("5A", [5] * 4),
          ("6A", [6, 6, 3, 3, 2, 2]), ("8A", [8, 8, 4, 2]), ("7A", [7, 7, 7]),
          ("11A", [11, 11]), ("14A", [14, 7, 2]), ("15A", [15, 5, 3])]


def cycle_type(f):
    seen, out = [False] * N, []
    for i in range(N):
        if not seen[i]:
            n, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = f[j]
                n += 1
            if n > 1:
                out.append(n)
    return sorted(out, reverse=True)


def words():
    """g1 g2^k1 g1 g2^k2 ... in order of length, then lexicographically."""
    level = [ID]
    while True:
        nxt = []
        for w in level:
            for k in range(1, N):
                x = mul(w, mul(G1, power(G2, k)))
                nxt.append(x)
                yield x
        level = nxt


def build():
    found = {}
    for w in words():
        order, p = 1, w
        while p != ID:
            p, order = mul(p, w), order + 1
        for d in range(1, order):
            if order % d == 0:
                x = power(w, d)
                t = cycle_type(x)
                for name, want in WANTED:
                    if name not in found and t == want:
                        found[name] = x
        if len(found) == len(WANTED):
            break
    return [(name, t, found[name]) for name, t in WANTED]


def emit(out_dir, header):
    reps = build()
    out = [header, "import M23.Kit.Code", "", "namespace M23.Data", "open M23.Kit", ""]
    out.append("/-- Elements of `M₂₃` (with their inverses) with the cycle types\n"
               + ", ".join("`" + " ".join(map(str, t)) + "`" for _, t, _ in reps)
               + ":\nrepresentatives of the classes " + ", ".join(n for n, _, _ in reps) + ". -/")
    out.append("def classRepL : List Pair :=\n  ["
               + ",\n   ".join(f"({code(x)}, {code(inv(x))})" for _, _, x in reps) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "ClassReps.lean"), "w").write("\n".join(out) + "\n")
    print("classreps:", [n for n, _, _ in reps])
