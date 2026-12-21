"""Data for `M23.ThreePoint`: for the representatives of eight conjugacy classes of M23,
the elements of M23 used by the test for a real structure.

* 4A, 5A, 6A, 8A (positions 1 to 4 of `classRepL`): the elements of M23 that invert the
  representative (h x h^-1 = x^-1);
* 7A, 11A, 14A, 15A (positions 5 to 8): the elements of M23 that commute with it.

The elements of Sym(23) with the property are listed from the cycles of x, and those in
M23 are kept (stabilizer chain).  Lean checks membership and the property of each entry,
and that the lists are complete (by the orders of the centralizers).
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import ID, N, G1, G2, code, inv, mul  # noqa: E402
import chain  # noqa: E402
import classreps  # noqa: E402

# (position of x, position of y, y is inverted): the class vectors (C, [x], [y]) and
# (C, [x], [x]^-1) that are counted
PASSES = [(4, 4, False), (4, 3, False), (4, 2, False), (4, 1, False), (3, 3, False),
          (3, 2, False), (2, 2, False), (1, 1, False),
          (5, 5, True), (6, 6, True), (7, 7, True), (8, 8, True)]


def cycles(x):
    seen, out = [False] * N, []
    for i in range(N):
        if not seen[i]:
            c, j = [], i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = x[j]
            out.append(c)
    return out


def twisted(x, sign):
    """All z in Sym(23) with z x z^-1 = x^sign, sign = 1 or -1."""
    cs = cycles(x)
    lengths = sorted({len(c) for c in cs})
    groups = [[c for c in cs if len(c) == n] for n in lengths]
    for perms in itertools.product(*[itertools.permutations(range(len(g))) for g in groups]):
        targets = []
        for g, p in zip(groups, perms):
            targets += [(c, g[p[k]]) for k, c in enumerate(g)]
        for rots in itertools.product(*[range(len(c)) for c, _ in targets]):
            z = [0] * N
            for (c, d), r in zip(targets, rots):
                n = len(c)
                for k in range(n):
                    z[c[k]] = d[(r + sign * k) % n]
            yield tuple(z)


def member(levels, x):
    for lv in levels:
        u = lv["tab"][x[lv["b"]]]
        if u is None:
            return False
        x = mul(inv(u), x)
    return x == ID


def build():
    _, levels = chain.build()
    reps = [x for _, _, x in classreps.build()]
    aux = [[]]
    for i in range(1, 9):
        sign = -1 if i <= 4 else 1
        x = reps[i]
        found = sorted(z for z in twisted(x, sign) if member(levels, z))
        for z in found:
            assert mul(mul(z, x), inv(z)) == (inv(x) if sign == -1 else x)
        aux.append(found)
    return reps, aux


def emit(out_dir, header):
    reps, aux = build()
    flat = [z for a in aux for z in a]
    offs = [0]
    for a in aux:
        offs.append(offs[-1] + len(a))
    out = [header, "import M23.Kit.Code", "", "namespace M23.Data", "open M23.Kit", ""]
    out.append("/-- The pairs of classes that are counted: the position of `x` in `classRepL`, the\n"
               "position of `y`, and whether `y` is replaced by its inverse. -/")
    out.append("def passL : List (Nat × Nat × Bool) :=\n  ["
               + ", ".join(f"({i}, {j}, {'true' if c else 'false'})" for i, j, c in PASSES) + "]\n")
    out.append("/-- For the representatives of 4A, 5A, 6A, 8A (positions 1 to 4 of `classRepL`) the\n"
               "elements of `M₂₃` that invert it, then for those of 7A, 11A, 14A, 15A (positions 5\n"
               "to 8) the elements of `M₂₃` that commute with it; each with its inverse. -/")
    out.append("def auxL : List Pair :=\n  ["
               + ",\n   ".join(f"({code(z)}, {code(inv(z))})" for z in flat) + "]\n")
    out.append("/-- The list of position `i` occupies the entries `auxOff[i], …, auxOff[i + 1] - 1`\n"
               "of `auxL`. -/")
    out.append(f"def auxOff : List Nat := {offs}\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Triples.lean"), "w").write("\n".join(out) + "\n")
    print("triples: list sizes", [len(a) for a in aux])


if __name__ == "__main__":
    reps, aux = build()
    print([len(a) for a in aux])
