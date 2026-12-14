"""Data for `M23.Transitive`: the Sylow 23-subgroups of M23 other than <g2>.

Every Sylow 23-subgroup has exactly one element sending the point 0 to g2(0); call it the
marked generator.  N = N(<g2>) (order 253) acts on the 40319 subgroups other than <g2> by
conjugation with 163 orbits: 159 of length 253 and 4 of length 23.  For one marked generator
y in each orbit this file gives a word

    g2^e0 y^f1 g2^e1 y^f2 g2^e2 y^f3 g2^e3 = g1,

so that <g2, y> = M23, and the least label in the orbit, where the label of a marked
generator w is the number with base 32 digits 0, w(0), w^2(0), ..., most significant first.
Lean recomputes the orbits, their least labels and the words; nothing here is trusted.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import ID, N, G1, G2, code, inv, mul, power  # noqa: E402
import chain  # noqa: E402

ORB = [0]
for _ in range(N - 1):
    ORB.append(G2[ORB[-1]])
P1 = ORB[1]


def marked(y):
    """The power of the 23-cycle y that sends 0 to g2(0)."""
    k, p = 1, y[0]
    while p != P1:
        p, k = y[p], k + 1
    return power(y, k)


def label(w):
    """The number with base 32 digits 0, w(0), w^2(0), ..., most significant first."""
    acc, p = 0, 0
    for _ in range(N):
        acc, p = acc * 32 + p, w[p]
    return acc


def mu(k):
    """The permutation fixing 0 that conjugates g2 to g2^k."""
    m = [0] * N
    for j in range(N):
        m[ORB[j]] = ORB[(k * j) % N]
    return tuple(m)


def build():
    _, levels = chain.build()
    assert levels[0]["b"] == 0

    def member(x):
        for lv in levels:
            u = lv["tab"][x[lv["b"]]]
            if u is None:
                return False
            x = mul(inv(u), x)
        return x == ID

    def prods(lvls):
        if not lvls:
            yield ID
            return
        for u in lvls[0]["tab"]:
            if u is not None:
                for r in prods(lvls[1:]):
                    yield mul(u, r)

    squares = [k for k in range(1, N) if member(mu(k))]
    assert squares == [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]
    # the normalizer, in the order used by Lean: mu outside, powers of g2 inside
    nrm = [mul(power(G2, i), mu(k)) for k in squares for i in range(N)]
    assert len(set(nrm)) == 253

    # marked generators of all Sylow 23-subgroups: conjugate g2 by the stabilizer of 0
    gens = {marked(mul(mul(h, G2), inv(h))) for h in prods(levels[1:])}
    assert len(gens) == 40320 and G2 in gens

    rest = set(gens) - {G2}
    reps = []
    while rest:
        y = min(rest)
        orbit = [marked(mul(mul(n, y), inv(n))) for n in nrm]
        size = len(set(orbit))
        assert size in (23, 253) and len(set(orbit[:size])) == size
        rest -= set(orbit)
        reps.append((y, size, min(label(w) for w in orbit)))
    assert len(reps) == 163 and sum(s for _, s, _ in reps) == 40319
    assert len({m for _, _, m in reps}) == 163

    powers = [power(G2, i) for i in range(N)]
    target = {mul(mul(powers[i], G1), powers[j]): (i, j) for i in range(N) for j in range(N)}
    out = []
    for y, size, low in reps:
        ypow = [power(y, f) for f in range(N)]
        yinv = [inv(q) for q in ypow]
        found, short = None, []
        for f1 in range(1, N):
            for e1 in range(1, N):
                m = mul(ypow[f1], powers[e1])
                for f2 in range(1, N):
                    a = mul(m, ypow[f2])
                    if a in target:
                        found = (f1, e1, f2, 0, 0) + target[a]
                        break
                    short.append((a, (f1, e1, f2)))
                if found:
                    break
            if found:
                break
        if not found:
            back = {mul(t, yinv[f3]): (f3, i, j) for t, (i, j) in target.items() for f3 in range(1, N)}
            for a, (f1, e1, f2) in short:
                for e2 in range(1, N):
                    z = mul(a, powers[e2])
                    if z in back:
                        f3, i, j = back[z]
                        found = (f1, e1, f2, e2, f3, i, j)
                        break
                if found:
                    break
        f1, e1, f2, e2, f3, i, j = found
        word = [(-i) % N, f1, e1, f2, e2, f3, (-j) % N]
        v = ID
        for k, e in enumerate(word):
            v = mul(v, power(G2 if k % 2 == 0 else y, e))
        assert v == G1
        out.append((y, size, word, low))
    return out


def emit(out_dir, header):
    reps = build()
    out = [header, "import M23.Kit.Code", "", "namespace M23.Data", "open M23.Kit", ""]
    out.append("/-- One entry for each orbit of the normalizer of `⟨g₂⟩` on the other Sylow\n"
               "23-subgroups of `M₂₃`: the generator `y` sending `0` to `g₂ 0` (with its inverse),\n"
               "the length of the orbit, exponents `[e₀, f₁, e₁, f₂, e₂, f₃, e₃]` with\n"
               "`g₂^e₀ y^f₁ g₂^e₁ y^f₂ g₂^e₂ y^f₃ g₂^e₃ = g₁`, and the least label in the orbit. -/")
    rows = ["((%d, %d), %d, %s, %d)" % (code(y), code(inv(y)), size, word, low)
            for y, size, word, low in reps]
    out.append("def sylReps : List (Pair × Nat × List Nat × Nat) :=\n  [" + ",\n   ".join(rows) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Transitive.lean"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    r = build()
    print(len(r), sorted({s for _, s, _, _ in r}))
