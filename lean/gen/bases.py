"""Data for `M23.Bases`: explicit bases of H1par(P0) and of W for the triple (g1, g2, g3).

A cocycle is dif(v) for a triple v of vectors (masks).  The list has eight entries (v, mu):
the classes of the cocycles dif(v) are a basis of H1par(P0), and the linear forms mu,
which are even and vanish on coboundaries, are dual to them.  The first four primitives
have their entries in the Golay code, so their classes are a basis of W; their
coordinates in the basis of the Golay code are listed separately.

Lean checks every entry; nothing here is trusted.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import N, G1, G2, inv, mul  # noqa: E402
from golay import BASIS  # noqa: E402
from conj import Row, Echelon, pack  # noqa: E402

G3 = inv(mul(G1, G2))


def build():
    row = Row.__new__(Row)
    row.g = (G1, G2, G3)
    row.ginv = tuple(inv(h) for h in row.g)
    cob = Echelon()
    for i in range(N):
        cob.add(pack(row.cob(1 << i)))
    ech = Echelon()
    ech.rows = dict(cob.rows)
    prims, coords = [], []
    for v, xs in row.cocycle_prims(BASIS):
        if ech.add(pack(row.dif(v))):
            prims.append(v)
            coords.append(xs)
    assert len(prims) == 4
    for v, _ in row.cocycle_prims([1 << k for k in range(N)]):
        if ech.add(pack(row.dif(v))):
            prims.append(v)
    assert len(prims) == 8
    forms = row.dual_forms([row.dif(v) for v in prims])
    for v in prims:
        assert row.rel(row.dif(v)) == 0
    return prims, forms, coords


def emit(out_dir, header):
    prims, forms, coords = build()

    def m3(t):
        return "(%d, %d, %d)" % tuple(t)

    out = [header, "import M23.Kit.BitCode", "", "namespace M23.Data", "open M23.Kit", ""]
    out.append("/-- For the triple `(g₁, g₂, g₃)`: eight entries `(v, μ)`.  The classes of the cocycles\n"
               "with primitives `v` are a basis of `H¹par(P0)`; the linear forms `μ` are dual to "
               "them. -/")
    out.append("def basisH : List (M3 × M3) :=\n  ["
               + ",\n   ".join(f"({m3(v)}, {m3(mu)})" for v, mu in zip(prims, forms)) + "]\n")
    out.append("/-- The coordinates, in the basis of the Golay code, of the first four primitives of\n"
               "`basisH`. -/")
    out.append("def basisW : List M3 :=\n  [" + ",\n   ".join(m3(x) for x in coords) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Bases.lean"), "w").write("\n".join(out) + "\n")
    print("bases: H", len(prims), "W", len(coords))
