"""Independent check of the numbers in notes/M23_Artin_shadows.tex.

Recomputes, without the code of the scripts that produced them,
  * the arithmetic of Theorem 2.2 (eigenvalues of B A2^T, det A2, det u, the exponents);
  * the entropies, norms and counts of Section 5 from the primes [e, f] in
    data/artin_entropy.json, and the Chebotarev averages from the cycle types of the 17 classes
    in data/shadow_matrix.json;
and checks that each of these numbers is printed in the note as computed.
The matrices themselves are checked independently by scripts/gap/verify_integral.g.
"""
import json
import math
import random
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEX = (ROOT / "notes" / "M23_Artin_shadows.tex").read_text()
checks = []


def check(name, ok, detail=""):
    checks.append((name, bool(ok), detail))


def in_note(s):
    return s in TEX


# --- Theorem 2.2 -------------------------------------------------------------------------------
# R1, R2 on the constituents 1, 22, 230 of Q[duads] (Johnson scheme J(23, 2))
n = 23
r1 = (2 * (n - 2), n - 4, -2)          # J(n, 2), graph 'meet in one point'
r2 = (math.comb(n - 2, 2), -(n - 3), 1)  # J(n, 2), graph 'disjoint'
check("Johnson eigenvalues", r1 == (42, 19, -2) and r2 == (210, -20, 1))
rng = random.Random(1)
for _ in range(20):
    a, b, c = (rng.randint(-9, 9) for _ in range(3))
    I, R1c, R2c = 21 * c, 16 * b + 5 * c, 12 * a + 8 * b + c
    ev = tuple(I + R1c * x + R2c * y for x, y in zip(r1, r2))
    want = (21 * (120 * a + 112 * b + 21 * c), 48 * (-5 * a + 3 * b + 2 * c), 12 * (a - 2 * b + c))
    if ev != want:
        check("eigenvalues of B A2^T", False, (a, b, c))
        break
else:
    check("eigenvalues of B A2^T", True)
detA2sq = 21 ** 2 * 96 ** 22 * 12 ** 230
detA2 = math.isqrt(detA2sq)
check("det A2", detA2 * detA2 == detA2sq and detA2 == 7 * 2 ** 285 * 3 ** 127)
const = Fraction(21 * 48 ** 22 * 12 ** 230, detA2)
check("constant 2^263 3^126", const == 2 ** 263 * 3 ** 126)
forms = (120 + 112 - 231, -5 + 3 - 22, 1 - 2 - 11)
check("forms at (1,1,-11)", forms == (1, -24, -12))
detu = const * abs(forms[0]) * abs(forms[1]) ** 22 * abs(forms[2]) ** 230
check("det u", detu == 2 ** 789 * 3 ** 378)
check("note prints Thm 2.2", all(in_note(s) for s in [
    "2^{263}\\,3^{126}", "2^{789}3^{378}", "7\\cdot2^{285}\\cdot3^{127}", "21(120a+112b+21c)",
    "48(-5a+3b+2c)", "12(a-2b+c)", "$5313$, $28336$, $30360$", "$67$ modulo $2$ and $127$ modulo $3$"]))
check("orbit sizes", 253 * 21 == 5313 and 253 * 112 == 28336 and 253 * 120 == 30360
      and 21 + 112 + 120 == 253)

# --- Section 5 ---------------------------------------------------------------------------------
ent = json.loads((ROOT / "data" / "artin_entropy.json").read_text())["fields"]


def profile(ef, p, n):
    """Entropy lost at the inertia step and the norm, by summing over orbits one at a time."""
    lost_inertia = 0.0
    norm2 = 0.0
    for e, f in ef:
        for _ in range(f):                      # f inertia orbits of size e
            lost_inertia += (e / n) * math.log(e)
        t = f * math.log(p)
        lost_d = (e * f / n) * math.log(f)      # merging f orbits of size e
        norm2 += t * t * lost_d
    norm2 += lost_inertia                       # released at time 1
    return lost_inertia, norm2


rows = {}
for f in ("f1", "f2"):
    for p, e in ent[f].items():
        if not e["ramified"]:
            continue
        for X in ("duads", "heptads"):
            ef = e["ef_" + X]
            li, n2 = profile(ef, int(p), 253)
            rows[(f, p, X)] = (len(ef), sum(ff for _, ff in ef), li, n2)
            check(f"stored entropy {f} {p} {X}", math.isclose(n2, e["entropy"][X]["norm2"], rel_tol=1e-12)
                  and math.isclose(li, e["entropy"][X]["lost_at_inertia"], rel_tol=1e-12))
            check(f"degrees {f} {p} {X}", sum(a * b for a, b in ef) == 253)
        same_counts = rows[(f, p, "duads")][:2] == rows[(f, p, "heptads")][:2]
        check(f"equal counts {f} {p}", same_counts)
        differ = not math.isclose(rows[(f, p, "duads")][3], rows[(f, p, "heptads")][3])
        check(f"entropy differs only at 2: {f} {p}", differ == (p == "2"))
for (f, p, X), (np_, ni, li, n2) in rows.items():
    if p == "2":
        check(f"note prints {f} {X}", in_note(f"{li:.6f}") and in_note(f"{n2:.6f}")
              and in_note(f"& ${np_}$ & ${ni}$ &"), (f"{li:.6f}", f"{n2:.6f}"))

# Chebotarev averages from the cycle types of the classes (GAP output stored in the matrix file)
classes = json.loads((ROOT / "data" / "shadow_matrix.json").read_text())["facts"]["cycle_types"]
G = 10200960
avg = {}
for X, n, idx in (("points", 23, 2), ("duads", 253, 3), ("heptads", 253, 4)):
    total_w, val = Fraction(0), 0.0
    for c in classes:
        w = Fraction(G // c[1], G)
        sizes = c[idx] if X == "points" else [l for l, m in c[idx] for _ in range(m)]
        assert sum(sizes) == n
        total_w += w
        val += float(w) * -sum(s / n * math.log(s / n) for s in sizes)
    avg[X] = val
    check(f"class weights sum to 1 ({X})", total_w == 1)
check("Chebotarev averages equal", math.isclose(avg["duads"], avg["heptads"], rel_tol=1e-14))
check("note prints averages", in_note(f"{avg['duads']:.6f}") and in_note(f"{avg['points']:.6f}"),
      (f"{avg['duads']:.6f}", f"{avg['points']:.6f}"))

# p = 23: conductor 22 + 2b and the breaks printed in the note
for f, v, b in (("f1", 30, 4), ("f2", 24, 1)):
    check(f"break at 23 ({f})", ent[f]["23"]["v_p_disc_stem"] == v and (v - 22) // 2 == b
          and (v - 22) % 22 != 0 and math.gcd(b, 11) == 1)
check("note prints discriminants", in_note("$30$ for $f_1$ and $24$ for $f_2$") and in_note("break $4$ and $1$"))

bad = [c for c in checks if not c[1]]
for name, ok, detail in checks:
    print(("ok   " if ok else "FAIL ") + name + (f"  {detail}" if detail and not ok else ""))
print(f"{len(checks) - len(bad)} of {len(checks)} checks pass")
raise SystemExit(1 if bad else 0)
