"""Certificates for the Nielsen class (2A, 23A, 23B) of M23.

Nothing computed here is trusted: the Lean kernel checks every identity, every
membership in M23 and every list.  This file only finds the witnesses.
"""
from perm23 import ID, N, G1, G2, G3, TABLE1, code, conj, from_printed_cycles, inv, mul, power
import chain

_, LEVELS = chain.build()


def in_m23(x):
    for lv in LEVELS:
        u = lv["tab"][x[lv["b"]]]
        if u is None:
            return False
        x = mul(inv(u), x)
    return x == ID


def dlog(d):
    """For each point i, the exponent k with d^k(0) = i (d a full cycle)."""
    out, pt = [None] * N, 0
    for k in range(N):
        out[pt] = k
        pt = d[pt]
    assert pt == 0 and None not in out
    return out


def conjugators(d, w):
    """All tau with tau d tau^-1 = w, for full cycles d and w: tau(d^k 0) = w^k q."""
    out = []
    for q in range(N):
        tau, pd, pw = [None] * N, 0, q
        for _ in range(N):
            tau[pd] = pw
            pd, pw = d[pd], w[pw]
        tau = tuple(tau)
        if sorted(tau) != list(range(N)):
            return []                           # w is not a full cycle
        assert conj(tau, d) == w
        out.append(tau)
    return out


def canon(d, w):
    """The map sending d^k(0) to w^k(0); this is what the Lean test computes."""
    tau, pd, pw = [None] * N, 0, 0
    for _ in range(N):
        tau[pd] = pw
        pd, pw = d[pd], w[pw]
    return tuple(tau)


def conjugator_in_m23(d, w, also=()):
    """An element of M23 conjugating d to w and each (x, y) in `also` from x to y."""
    for tau in conjugators(d, w):
        if in_m23(tau) and all(conj(tau, x) == y for x, y in also):
            return tau
    return None


B = [from_printed_cycles([row[0]]) for row in TABLE1]
C = [from_printed_cycles([row[1]]) for row in TABLE1]
for b_, c_ in zip(B, C):
    assert mul(mul(G1, b_), c_) == ID

# k_i b_i k_i^-1 = g2 and m_i c_i m_i^-1 = g3, with k_i, m_i in M23
K = [conjugator_in_m23(b_, G2) for b_ in B]
M = [conjugator_in_m23(c_, G3) for c_ in C]
assert None not in K and None not in M
# g2 and g3 are not conjugate in M23
assert conjugator_in_m23(G2, G3) is None

# the normalized first entries a_i = k_i g1 k_i^-1, and their <g2>-orbits
A = [conj(k, G1) for k in K]
ORBITS = []
for a in A:
    x = a
    for _ in range(N):
        ORBITS.append(x)
        x = conj(G2, x)
    assert x == a
assert len(set(ORBITS)) == 7 * N

# the conjugacy class of g1 in M23: closure under conjugation by g1 and g2
CLASS = {G1}
todo = [G1]
while todo:
    x = todo.pop()
    for g in (G1, G2):
        y = conj(g, x)
        if y not in CLASS:
            CLASS.add(y)
            todo.append(y)
assert len(CLASS) == 3795

# the triples (x, g2, (x g2)^-1) with x in the class and x g2 conjugate to g3^-1
G3INV = inv(G3)
SURVIVORS = [x for x in CLASS if in_m23(canon(G3INV, mul(x, G2)))]
assert set(SURVIVORS) == set(ORBITS)
assert not in_m23(canon(G2, G3))


def tree(sorted_codes):
    """A balanced search tree, as nested tuples (left, key, right) or None."""
    if not sorted_codes:
        return None
    mid = len(sorted_codes) // 2
    return (tree(sorted_codes[:mid]), sorted_codes[mid], tree(sorted_codes[mid + 1:]))


CLASS_TREE = tree(sorted(code(x) for x in CLASS))

# generation: g2 as a word in g1 and b_i
GEN_PROGS = []
for b_ in B:
    prog = chain.word_program([G1, b_], G2)
    acc = [ID, G1, b_]
    for i, fi, j, fj in prog:
        x = inv(acc[i]) if fi else acc[i]
        y = inv(acc[j]) if fj else acc[j]
        acc.append(mul(x, y))
    assert acc[-1] == G2
    GEN_PROGS.append(prog)

# the mirror map kappa (a, b, c) = (a^-1, c^-1, b^-1) on the seven classes
KAPPA, HK = [], []
for i in range(7):
    found = None
    for j in range(7):
        h = conjugator_in_m23(inv(C[i]), B[j], also=[(G1, G1), (inv(B[i]), C[j])])
        if h is not None:
            assert found is None
            found = (j, h)
    KAPPA.append(found[0])
    HK.append(found[1])
assert KAPPA == [0, 1, 6, 5, 4, 3, 2]

# the triple of Huang et al. among the seven
HJ = [(j, conjugator_in_m23(G2, B[j], also=[(G1, G1), (G3, C[j])])) for j in range(7)]
HJ = [(j, h) for j, h in HJ if h is not None]
assert len(HJ) == 1 and HJ[0][0] == 1
H_HJ = HJ[0][1]

# the normalizer of <g2> in S23: mu_k fixes 0 and conjugates g2 to g2^k (k = 1, ..., 22).
# Each mu_k lies in M23 or carries g1 outside M23.
MU = [canon(G2, power(G2, k)) for k in range(1, N)]
for mu in MU:
    assert sorted(mu) == list(range(N))
    assert in_m23(mu) or not in_m23(conj(mu, G1))
assert sum(in_m23(mu) for mu in MU) == 11

# no power of g2 other than the identity commutes with g1
for k in range(1, N):
    assert mul(power(G2, k), G1) != mul(G1, power(G2, k))

DLOG2 = dlog(G2)
DLOG3INV = dlog(G3INV)

if __name__ == "__main__":
    print("kappa", KAPPA, "HJLPPZ triple in class", HJ[0][0])
    print("program lengths", [len(p) for p in GEN_PROGS])
    print("class", len(CLASS), "survivors", len(SURVIVORS))
