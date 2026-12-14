"""Certificates for the Golay code of M23 (Lean file M23/Data/Golay.lean).

A subset S of {0,...,22} is the mask with bit i set for i in S.  A permutation f acts on
masks by S -> f(S).  The Golay code is the span of the images of Fix(g1) under M23; a
basis is given by the images under the first twelve powers of g2.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import N, G1, G2, G3, ID, mul  # noqa: E402

FULL = (1 << N) - 1


def act(f, m):
    out = 0
    for i in range(N):
        if m >> i & 1:
            out |= 1 << f[i]
    return out


def comb(basis, x):
    out = 0
    for j, b in enumerate(basis):
        if x >> j & 1:
            out ^= b
    return out


def solver(basis):
    """Return a function writing a mask as a combination of the basis (or None)."""
    rows = []  # (pivot bit, reduced vector, coefficient mask)
    for j, b in enumerate(basis):
        v, c = b, 1 << j
        for p, w, d in rows:
            if v >> p & 1:
                v ^= w
                c ^= d
        assert v, "basis is dependent"
        rows.append((v.bit_length() - 1, v, c))

    def solve(m):
        c = 0
        for p, w, d in rows:
            if m >> p & 1:
                m ^= w
                c ^= d
        return c if m == 0 else None

    return solve


H0 = sum(1 << i for i in range(N) if G1[i] == i)
assert bin(H0).count("1") == 7

BASIS = []
_p = ID
for _ in range(12):
    BASIS.append(act(_p, H0))
    _p = mul(G2, _p)
SOLVE = solver(BASIS)

STAB1 = [(b, SOLVE(act(G1, b))) for b in BASIS]
STAB2 = [(b, SOLVE(act(G2, b))) for b in BASIS]
assert all(x is not None for _, x in STAB1 + STAB2)
ONES = SOLVE(FULL)
assert ONES is not None

# minimum weight 7 and the weight distribution
WEIGHTS = {}
for x in range(1 << 12):
    w = bin(comb(BASIS, x)).count("1")
    WEIGHTS[w] = WEIGHTS.get(w, 0) + 1
assert WEIGHTS == {0: 1, 7: 253, 8: 506, 11: 1288, 12: 1288, 15: 506, 16: 253, 23: 1}, WEIGHTS

# u.v = (u.1)(v.1) on the code
for b in BASIS:
    for c in BASIS:
        assert bin(b & c).count("1") % 2 == (bin(b).count("1") % 2) * (bin(c).count("1") % 2)


def cycle_labels(f):
    lab, k = [None] * N, 0
    for i in range(N):
        if lab[i] is None:
            j = i
            while lab[j] is None:
                lab[j] = k
                j = f[j]
            k += 1
    return lab, k


LAB1, NCYC1 = cycle_labels(G1)
assert NCYC1 == 15 and cycle_labels(G2)[1] == 1 and cycle_labels(G3)[1] == 1


def emit(out_dir, header):
    out = [header, "import M23.Kit.Code", "", "namespace M23.Data", ""]
    out.append("/-- The fixed points of `g₁`, a heptad, as a mask: bit `i` is set when `g₁ i = i`. -/")
    out.append(f"def heptadMask : Nat := {H0}\n")
    out.append("/-- The images of the heptad under `g₂ ^ j` for `j = 0, …, 11`: a basis of the\n"
               "Golay code. -/")
    out.append(f"def golayBasis : List Nat :=\n  {BASIS}\n")
    for name, g, stab in (("1", "g₁", STAB1), ("2", "g₂", STAB2)):
        out.append(f"/-- For each basis vector `b`, the pair `(b, x)` where `x` selects the basis vectors\n"
                   f"whose sum is the image of `b` under `{g}`. -/")
        out.append(f"def golayStab{name} : List (Nat × Nat) :=\n  ["
                   + ", ".join(f"({b}, {x})" for b, x in stab) + "]\n")
    out.append("/-- The selection of basis vectors whose sum is the vector of all ones. -/")
    out.append(f"def golayOnes : Nat := {ONES}\n")
    out.append("/-- A label for each point, constant exactly on the cycles of `g₁`; labels `0, …, 14`. -/")
    out.append(f"def cycleLabels1 : List Nat := {LAB1}\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Golay.lean"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    print("heptad", H0, "basis", BASIS)
    print("weights", sorted(WEIGHTS.items()))
    print("labels", LAB1)
