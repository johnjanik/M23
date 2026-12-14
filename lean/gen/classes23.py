"""Data for `M23.Classes23`: conjugators for the powers of g2.

For k = 1, ..., 22 the element g2^k is conjugate in M23 to g2 (k a square modulo 23) or to
g3 (k not a square).  This file lists one conjugating element h_k of M23 for each k, with
h_k g2^k h_k^-1 in {g2, g3}.  Lean checks each entry; nothing here is trusted.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import N, G1, G2, code, inv, mul, power  # noqa: E402
import chain  # noqa: E402

G3 = inv(mul(G1, G2))


def cycle(f):
    out = [0]
    for _ in range(N - 1):
        out.append(f[out[-1]])
    return out


def build():
    _, levels = chain.build()
    ident = tuple(range(N))

    def member(x):
        for lv in levels:
            u = lv["tab"][x[lv["b"]]]
            if u is None:
                return False
            x = mul(inv(u), x)
        return x == ident

    out = []
    for k in range(1, N):
        w = power(G2, k)
        cw = cycle(w)
        found = None
        for target in (G2, G3):
            ct = cycle(target)
            h = [0] * N
            for j in range(N):
                h[cw[j]] = ct[j]
            h = tuple(h)
            if member(h):
                assert mul(mul(h, w), inv(h)) == target
                found = h
                break
        assert found is not None
        out.append(found)
    assert mul(mul(out[21], inv(G2)), inv(out[21])) == G3
    return out


def emit(out_dir, header):
    hs = build()
    out = [header, "import M23.Kit.Code", "", "namespace M23.Data", "open M23.Kit", ""]
    out.append("/-- For `k = 1, …, 22`, at position `k - 1`: an element `h` of `M₂₃` (with its\n"
               "inverse) such that `h g₂^k h⁻¹` is `g₂` or `g₃`. -/")
    rows = ["(%d, %d)" % (code(h), code(inv(h))) for h in hs]
    out.append("def conj23L : List Pair :=\n  [" + ",\n   ".join(rows) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Classes23.lean"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    print(len(build()))
