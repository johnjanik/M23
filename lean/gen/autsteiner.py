"""Data for `M23.AutSteiner`: the automorphism group of the Steiner system is M23.

A heptad is given by its coordinates in the Golay basis (a number x < 4096 with the word
comb(BASIS, x) of weight 7).

* B: the heptad through the points 0, 1, 2, 3.
* A certificate that a permutation which maps heptads to heptads and fixes the points
  0, ..., 5 is the identity.  A heptad with four fixed points is mapped to itself.  A step
  (x1, x2, p) names two such heptads whose common points other than p are already known
  to be fixed; then p is fixed.

Lean checks every step; nothing here is trusted.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from golay import BASIS, comb  # noqa: E402

N = 23


def build():
    hept = {}
    for x in range(4096):
        m = comb(BASIS, x)
        if bin(m).count("1") == 7:
            hept[x] = m
    assert len(hept) == 253
    (xb,) = [x for x, m in hept.items() if m & 15 == 15]
    fixed = 63
    cert = []
    while fixed != (1 << N) - 1:
        kept = sorted(x for x, m in hept.items() if bin(m & fixed).count("1") >= 4)
        step = None
        for a in kept:
            for b in kept:
                rest = hept[a] & hept[b] & ~fixed
                if a < b and bin(rest).count("1") == 1:
                    step = (a, b, rest.bit_length() - 1)
                    break
            if step:
                break
        assert step, "the certificate search is stuck"
        cert.append(step)
        fixed |= 1 << step[2]
    return xb, cert


def emit(out_dir, header):
    xb, cert = build()
    out = [header, "import M23.Kit.BitCode\n", "namespace M23.Data\n"]
    out.append("/-- The heptad through the points `0, 1, 2, 3`, in coordinates for the Golay "
               "basis. -/")
    out.append(f"def autB : Nat := {xb}\n")
    out.append("/-- Steps `(x₁, x₂, p)`: two heptads, in coordinates for the Golay basis, each "
               "with four points\nalready known to be fixed, whose common points other than `p` "
               "are known to be fixed. -/")
    out.append("def autCert : List (Nat × Nat × Nat) :=\n  ["
               + ",\n   ".join(f"({a}, {b}, {p})" for a, b, p in cert) + "]\n")
    out.append("end M23.Data\n")
    with open(os.path.join(out_dir, "AutSteiner.lean"), "w") as f:
        f.write("\n".join(out))
    print("autsteiner: B", xb, "steps", len(cert))
