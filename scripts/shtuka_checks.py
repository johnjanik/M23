#!/usr/bin/env python3
"""Finite checks behind notes/M23_and_shtukas.tex.

0. Local terms of the trace formula for the Golay local system
   (scripts/golay_trace_formula.py).  The trace of a class of M23 on the even Golay code G_0:
   1, 1, 0, 1, 1, 0, 1, 0 on 1A, 2A, 3A, 4A, 5A, 6A, 8A, 11AB, and {0, 1} on an element and its
   inverse for the cycle types 1^2 7^3, 2 7 14, 3 5 15, 23.  On the codewords fixed by g1
   (dimension 7) an element of the centraliser of g1 has trace 0 if it permutes the seven fixed
   points of g1 in one cycle, and 1 otherwise.  The numbers of Steiner systems invariant under
   an element of the four split cycle types are 588, 28, 30, 2.

1. Hecke orbit at 2.  J[2] = W + W^dual with the pairing <(x,y),(x',y')> = x.y' + x'.y.  The
   2295 Lagrangians of J[2] are the points of the Hecke correspondence T_2 above Jac(X).  The
   image of Galois is the stabilizer P of W (scripts/jac2_frobenius_orbits.py), whose orbits
   are the five Schubert cells dim(L meet W) = 4, 3, 2, 1, 0 of sizes 1, 30, 280, 960, 1024.

2. The real place.  Complex conjugation on H^1(X, F_2) for the three real covers of the
   Nielsen class: rank(1 + c) = g + 1 - s (s the number of ovals), so #Jac(R)[2] = 2^(g+s-1).
   For the rational cover c is a transvection on W.  In the model, every involution of P of
   rank 3 inducing a transvection on W fixes 16 odd and 16 even theta characteristics; the 16
   real tritangent planes lie over 4 of the 15 hyperplanes of W, four over each.

3. One leg and two legs.  The duad and heptad actions of M23 have the same character, so no
   single element separates them; subgroups with two generators do.  Listed: the dihedral
   groups <g1, b> and the centraliser of g1.  Also the classes of short words in (g1, g2) for
   the seven triples of the Nielsen class: the triples share the classes of g1, g2, g3 and are
   separated by words.
"""
import itertools
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from m23golay import cohomology as coh, m23, nielsen  # noqa: E402
from m23golay.f2 import Span, rank  # noqa: E402
from m23golay.perm import fixed_points, inv, mul, order, power  # noqa: E402

ok = True


def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name, flush=True)


# ------------------------------------------------------------------ 0. local terms
sys.path.insert(0, str(Path(__file__).resolve().parent))
from m23golay.perm import cycle_type, cycles_of  # noqa: E402


def _local_terms():
    import golay_trace_formula as gtf
    basis = gtf.g0_basis()
    reps = m23.class_representatives()
    plain = {name: (gtf.trace_on(basis, g), gtf.trace_on(basis, inv(g))) for name, g in reps.items()
             if not name.endswith("AB") or name == "11AB"}
    want = {"1A": 1, "2A": 1, "3A": 0, "4A": 1, "5A": 1, "6A": 0, "8A": 1, "11AB": 0}
    check("traces on G_0 of the classes with one cycle type: " + str({k: v[0] for k, v in sorted(plain.items())}),
          all(plain[k] == (v, v) for k, v in want.items()))
    typ = lambda g: tuple(sorted(len(c) for c in cycles_of(g)))
    check("the hard-coded table of the trace formula script agrees",
          all(gtf.PLAIN[typ(reps[k])] == v for k, v in want.items()))
    counts = {}
    for name in ("7AB", "14AB", "15AB", "23AB"):
        g, tr_g, tr_ginv, systems = gtf.split_class(name)
        counts[name] = (len(systems), {tr_g, tr_ginv} == {0, 1}, sorted(Counter(f for _, f in systems).values()))
    print("   invariant Steiner systems per split cycle type:", counts)
    check("split cycle types: an element and its inverse have traces 0 and 1; 588, 28, 30, 2 invariant systems, "
          "half of them for each class",
          [counts[n][0] for n in ("7AB", "14AB", "15AB", "23AB")] == [588, 28, 30, 2]
          and all(c[1] and c[2][0] == c[2][1] for c in counts.values()))
    # the fibre above 0
    g1 = m23.G1
    conj = lambda h, s_: mul(mul(inv(s_), h), s_)
    trans, queue, sgens = {g1: tuple(range(23))}, [g1], set()
    while queue:
        h = queue.pop()
        for s_ in (m23.G1, m23.G2):
            k = conj(h, s_)
            if k not in trans:
                trans[k] = mul(trans[h], s_)
                queue.append(k)
            else:
                sgens.add(mul(mul(trans[h], s_), inv(trans[k])))
    cent, frontier = {tuple(range(23))}, [tuple(range(23))]
    gens = sorted(sgens)[::25]
    while frontier:
        new = []
        for x in frontier:
            for s_ in gens:
                y = mul(x, s_)
                if y not in cent:
                    cent.add(y)
                    new.append(y)
        frontier = new
    words = [0]
    for b in basis:
        words += [w ^ b for w in words]
    sp, fixed = Span(), []
    for w in words:
        if w and gtf.act_mask(w, g1) == w and sp.add(w):
            fixed.append(w)
    fix1 = sorted(fixed_points(g1))
    good = True
    for x in cent:
        one_cycle = len({tuple(sorted(c)) for c in cycles_of(x) if set(c) <= set(fix1)}) == 1 and \
            all(x[i] != i for i in fix1)
        good = good and gtf.trace_on(fixed, x) == (0 if one_cycle else 1) == gtf.trace_on(fixed, inv(x))
    check(f"centraliser of g1 has order {len(cent)}; dim of the fixed codewords is {len(fixed)}; the trace on them "
          "is 0 exactly for the elements that are a 7-cycle on the fixed points of g1",
          len(cent) == 2688 and len(fixed) == 7 and good)


_local_terms()
print()

# ------------------------------------------------------------------ 1. Hecke orbit at 2
# vectors of J[2] as 8-bit integers: bits 0..3 = x (in W), bits 4..7 = y (in W^dual)
def omega(u, v):
    return (bin((u & 15) & (v >> 4)).count("1") + bin((v & 15) & (u >> 4)).count("1")) & 1


def canon(vectors):
    """The reduced echelon basis of the span (a canonical name for the subspace)."""
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis = [min(b, b ^ v) for b in basis] + [v]
    return tuple(sorted(basis))


def image(L, g):
    return canon([g[v] for v in L])


def linear_map(images_of_basis):
    """Table v -> g(v) from the images of the 8 basis vectors."""
    table = [0] * 256
    for v in range(256):
        out = 0
        for i in range(8):
            if v >> i & 1:
                out ^= images_of_basis[i]
        table[v] = out
    return table


transvections = [linear_map([(1 << i) ^ (v if omega(1 << i, v) else 0) for i in range(8)]) for v in range(1, 256)]
W = canon([1, 2, 4, 8])
lagr = {W}
queue = [W]
while queue:
    L = queue.pop()
    for g in transvections:
        M = image(L, g)
        if M not in lagr:
            lagr.add(M)
            queue.append(M)
check("J[2] has 2295 Lagrangians", len(lagr) == 2295)


def parabolic_element(A, S):
    """(x, y) -> (A (x + S y), A^-T y) for A in GL_4(2) (rows as bit masks) and S symmetric."""
    def mat_vec(M, v):
        return sum(((bin(M[i] & v).count("1") & 1) << i) for i in range(4))
    # inverse transpose of A
    cols = [sum(((A[i] >> j) & 1) << i for i in range(4)) for j in range(4)]          # A^T rows
    # invert A^T by brute force on basis vectors
    inv_rows = [0] * 4
    table = {mat_vec(cols, v): v for v in range(16)}
    for i in range(4):
        w = table[1 << i]
        for j in range(4):
            if w >> j & 1:
                inv_rows[j] |= 1 << i
    imgs = []
    for i in range(4):
        imgs.append(mat_vec(A, 1 << i))                                                # x part
    for i in range(4):
        y = 1 << i
        imgs.append(mat_vec(A, mat_vec(S, y)) | (mat_vec(inv_rows, y) << 4))
    g = linear_map(imgs)
    assert all(omega(g[u], g[v]) == omega(u, v) for u in (1, 2, 4, 8, 16, 32, 64, 128) for v in range(256))
    return g


I4 = [1, 2, 4, 8]
sym = []
for bits in itertools.product((0, 1), repeat=10):
    S = [0] * 4
    k = 0
    for i in range(4):
        for j in range(i, 4):
            if bits[k]:
                S[i] |= 1 << j
                S[j] |= 1 << i
            k += 1
    sym.append(S)
gens_P = [parabolic_element(A, [0] * 4) for A in ([2, 1, 4, 8], [2, 4, 8, 1 ^ 2], [1 ^ 2, 2, 4, 8])]
gens_P += [parabolic_element(I4, S) for S in sym if sum(bin(r).count("1") for r in S) == 1]
check("the generators of P fix W", all(image(W, g) == W for g in gens_P))


def orbits(points, gens, act):
    left, out = set(points), []
    while left:
        start = next(iter(left))
        orb, queue = {start}, [start]
        while queue:
            x = queue.pop()
            for g in gens:
                y = act(x, g)
                if y not in orb:
                    orb.add(y)
                    queue.append(y)
        out.append(orb)
        left -= orb
    return out


orbs = orbits(lagr, gens_P, image)
sizes = sorted((8 - len(canon(next(iter(o)) + W)), len(o)) for o in orbs)
print("   orbits of P on the Lagrangians, as (dim(L meet W), size):", sizes)
check("five orbits, of sizes 1, 30, 280, 960, 1024 for dim(L meet W) = 4, 3, 2, 1, 0",
      sizes == [(0, 1024), (1, 960), (2, 280), (3, 30), (4, 1)])

# a Frobenius of the type found at p = 17: order 7 on W, one Jordan block of size 2 at 1
A7 = [1, 4, 8, 2 ^ 4]                       # 1 + companion matrix of x^3 + x + 1 on bits 1..3
S1 = [1, 0, 0, 0]                           # the symmetric tensor w (x) w, w the fixed vector
frob = parabolic_element(A7, S1)
o, v = 1, frob
ident = list(range(256))
while v != ident:
    v = [frob[a] for a in v]
    o += 1
fixed = [L for L in lagr if image(L, frob) == L]
print("   model Frobenius at p = 17: order", o, "; Lagrangians fixed:", len(fixed),
      "with dim(L meet W) =", sorted(8 - len(canon(L + W)) for L in fixed))
check("the model Frobenius has order 14", o == 14)

# ------------------------------------------------------------------ 2. the real place
print()
mods = coh.standard_modules()
ranks = {}
for idx, t in enumerate(nielsen.nielsen_class()):
    c0 = nielsen.real_structure(t)
    if c0 is None:
        continue
    s = nielsen.real_components(t, c0)
    row = {}
    for name in ("P0", "G0"):
        mat = coh.TripleCohomology(mods[name], t).conjugation_matrix(c0)
        row[name] = rank([r ^ (1 << i) for i, r in enumerate(mat)])
    ranks[idx] = (s, row["P0"], row["G0"])
    print(f"   real cover {idx}: s = {s} ovals, rank(1 + c) = {row['P0']} on Jac[2] and {row['G0']} on W")
check("rank(1 + c on Jac[2]) = g + 1 - s for the three real covers", all(r == 5 - s for s, r, _ in ranks.values()))
check("the cover with two ovals has #Jac(R)[2] = 2^5 and c is a transvection on W",
      sorted(ranks.values()) == [(1, 4, 2), (1, 4, 2), (2, 3, 1)])


def forms_fixed(g):
    """(a, b) with q_{a,b}(g v) = q_{a,b}(v) for all v, q_{a,b}(x,y) = x.y + a.x + b.y."""
    out = []
    dot = lambda u, v: bin(u & v).count("1") & 1
    q = lambda a, b, v: (dot(v & 15, v >> 4) + dot(a, v & 15) + dot(b, v >> 4)) & 1
    for a in range(16):
        for b in range(16):
            # q o g - q is linear (g is symplectic), so a basis suffices
            if all(q(a, b, g[1 << i]) == q(a, b, 1 << i) for i in range(8)):
                out.append((a, b))
    return out


dot4 = lambda u, v: bin(u & v).count("1") & 1
patterns = Counter()
A_tr = [1 ^ 2, 2, 4, 8]                     # a transvection on W
for S in sym:
    c = parabolic_element(A_tr, S)
    if [c[c[v]] for v in range(256)] != ident:
        continue
    if rank([c[1 << i] ^ (1 << i) for i in range(8)]) != 3:
        continue
    fx = forms_fixed(c)
    odd = [(a, b) for a, b in fx if dot4(a, b)]
    even = [(a, b) for a, b in fx if not dot4(a, b)]
    dividing = all(omega(v, c[v]) == 0 for v in range(256))
    per_a = tuple(sorted(Counter(a for a, _ in odd).values()))
    patterns[(len(odd), len(even), per_a, dividing)] += 1
print("   involutions of P of rank 3 over a fixed transvection of W:",
      {k: v for k, v in patterns.items()})
check("each fixes 16 odd and 16 even theta characteristics; the odd ones lie over 4 hyperplanes of W, 4 each; "
      "none is of dividing type",
      set(k[:4] for k in patterns) == {(16, 16, (4, 4, 4, 4), False)})

# ------------------------------------------------------------------ 3. one leg and two legs
print()
g1, g2 = m23.G1, m23.G2
duads = [frozenset(c) for c in itertools.combinations(range(23), 2)]
heptads = list(m23.steiner())


def fixed_count(objs, gens):
    return sum(all(frozenset(g[i] for i in o) == o for g in gens) for o in objs)


reps = m23.class_representatives()
check("every class representative fixes as many duads as heptads (one generator: no separation)",
      all(fixed_count(duads, [g]) == fixed_count(heptads, [g]) for g in reps.values()))
table = Counter()
for b in m23.involutions():
    if b == g1:
        continue
    n = order(mul(g1, b))
    table[(n, fixed_count(duads, [g1, b]), fixed_count(heptads, [g1, b]))] += 1
print("   dihedral groups <g1, b>, b an involution: (order of g1 b, fixed duads, fixed heptads): count")
for k in sorted(table):
    print("     ", k, table[k], "" if k[1] == k[2] else "   <- separates")
check("some four-group <g1, b> fixes different numbers of duads and heptads",
      any(k[0] == 2 and k[1] != k[2] for k in table))

# centraliser of g1 (the decomposition group at t = 0 lies in it)
conj = lambda h, s: mul(mul(inv(s), h), s)
trans, queue, sgens = {g1: tuple(range(23))}, [g1], set()
while queue:
    h = queue.pop()
    for s in (g1, g2):
        k = conj(h, s)
        if k not in trans:
            trans[k] = mul(trans[h], s)
            queue.append(k)
        else:
            sgens.add(mul(mul(trans[h], s), inv(trans[k])))
cent = sorted(sgens)[::25]
check("the centraliser of g1 fixes 1 heptad and no duad",
      (fixed_count(duads, cent), fixed_count(heptads, cent)) == (0, 1))

words = {"g1 g2^2": lambda a, b: mul(a, mul(b, b)), "[g1,g2]": lambda a, b: mul(mul(inv(a), inv(b)), mul(a, b)),
         "g1 g2^3": lambda a, b: mul(a, power(b, 3)), "g1 g2^2 g1 g2": lambda a, b: mul(mul(a, mul(b, b)), mul(a, b))}
rows = []
for idx, t in enumerate(nielsen.nielsen_class()):
    row = tuple(m23.label(f(t[0], t[1])) for f in words.values())
    rows.append(row)
    print(f"   triple {idx}:", dict(zip(words, row)), "(real)" if nielsen.real_structure(t) else "")
conj_perm = nielsen.conjugation_permutation()
pairs = {tuple(sorted((i, j))) for i, j in enumerate(conj_perm) if i != j}
same = {tuple(sorted((i, j))) for i in range(7) for j in range(i) if rows[i] == rows[j]}
print("   complex conjugate pairs of triples:", sorted(pairs), "; pairs with equal word classes:", sorted(same))
check("the classes of four words separate the seven triples up to complex conjugation", same <= pairs)

sys.exit(0 if ok else 1)
