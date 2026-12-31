#!/usr/bin/env python3
"""The 120 tritangent planes of the canonical model of X modulo p, and Jac(X)[2] from them.

The canonical model of the genus 4 curve X of [HJLPPZ26] is the intersection of a quadric and a
cubic in P^3; the coefficients used here are those of scripts/achiral/witness.py (Le Lay's data,
over Q(s) with s^2 = -23).  The quadric is smooth, so the 120 odd theta characteristics are the
120 tritangent planes: planes H with H.X = 2 D_H.  For a prime p at which -23 is a square and the
two rulings of the quadric are rational (4873 = 11 * 443 is a square mod p) this script

  1. writes X as a curve G(u, v) = 0 of bidegree (3, 3) on P^1 x P^1 over F_p;
  2. solves for the curves a + b u + c v + u v = 0 that touch X three times: with
     v = -(a + b u)/(c + u) the sextic G(u, v)(c + u)^3 must be the square of a cubic R(u).  The
     system (seven equations in a, b, c and the coefficients of R, and a - b c != 0) has 240
     solutions, the 120 planes with the two signs of R; it is solved by msolve;
  3. finds the solutions over a finite field and the permutation Frobenius induces on the planes;
  4. rebuilds Jac(X)[2] with its Weil pairing.  Fix a plane H_0 and put v_H = [D_H - D_0].
     Then <v_H, v_H'> = 0 exactly when D_0 + D_H + D_H' is cut out, on X, by a form of bidegree
     (2, 2) (a syzygetic triple), which is a 9 x 9 determinant.  The matrix of these pairings
     has rank 8 over F_2 and gives coordinates in F_2^8 for every v_H;
  5. computes the matrix of Frobenius on Jac(X)[2], its characteristic polynomial, the
     Lagrangians it stabilizes and, for each of them, the permutation of the 15 sets of 8
     planes (the planes whose theta characteristics have the same restriction to the
     Lagrangian) and of the 15 nonzero points.

Checks: the number of points of the model over F_p is #X(F_p); there are 120 planes; the pairing
has rank 8 and the 120 vectors v_H are the zeros of a quadratic form with that polar form; the
characteristic polynomial of Frobenius on Jac(X)[2] is the reduction mod 2 of the L-polynomial
of X (data/zeta_X.json, data/rustmath_wpf_tables.json); among the stable Lagrangians there is one
on which Frobenius has the characteristic polynomial found for the Golay Lagrangian W by the
trace formula (data/golay_trace_formula.json), with a cycle type on 15 objects that is allowed
by data/a8_frobenius_predictions.json.

Writes data/tritangent_planes.json.  Needs msolve on PATH (apt install msolve), sympy and
python-flint.  A minute for the default primes.

Usage:  tritangent_planes.py [p ...]        (default: 47 59 71 73 101)
"""
from __future__ import annotations

import itertools
import json
import subprocess
import sys
import tempfile
from collections import Counter
from math import lcm
from pathlib import Path

from flint import fq_default_ctx, fq_default_poly_ctx, nmod_poly
from sympy import Poly, QQ, Rational, expand, symbols

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_PRIMES = (47, 59, 71, 73, 101)        # 127 divides a denominator of the model
RULINGS = 4873                      # the discriminant of the quadric is 4873 times a square in Q(s)


# ---------------------------------------------------------------- the model

def load_model():
    """The quadric and the cubic as dictionaries exponent (x0, x, y, z) -> (a, b), the
    coefficient being a + b s."""
    src = (ROOT / "scripts" / "achiral" / "witness.py").read_text()
    ns: dict = {}
    exec(src[:src.index("def red(")], ns)              # the definitions of Q and C only
    s, x, y, z = ns["s"], ns["x"], ns["y"], ns["z"]

    def homogeneous(f, deg):
        out = {}
        for (i, j, k), c in Poly(f, x, y, z).terms():
            pc = Poly(c, s, domain=QQ)
            assert pc.degree() <= 1
            out[(deg - i - j - k, i, j, k)] = (Rational(pc.nth(0)), Rational(pc.nth(1)))
        return out

    return homogeneous(ns["Q"], 2), homogeneous(ns["C"], 3)


def reduce_model(h, p: int, r: int):
    return {m: (int(a.p) * pow(int(a.q), -1, p) + int(b.p) * pow(int(b.q), -1, p) * r) % p
            for m, (a, b) in h.items()}


def evaluate(h, pt, p):
    return sum(c * pow(pt[0], m[0], p) * pow(pt[1], m[1], p) * pow(pt[2], m[2], p) * pow(pt[3], m[3], p)
               for m, c in h.items()) % p


def count_points(Qp, Cp, p: int) -> int:
    """The number of points of the model in P^3(F_p)."""
    pts = itertools.chain(((1, a, b, c) for a in range(p) for b in range(p) for c in range(p)),
                          ((0, 1, b, c) for b in range(p) for c in range(p)),
                          ((0, 0, 1, c) for c in range(p)), [(0, 0, 0, 1)])
    return sum(1 for pt in pts if evaluate(Qp, pt, p) == 0 and evaluate(Cp, pt, p) == 0)


def hensel_sqrt(a: int, root: int, p: int, n: int) -> int:
    """The square root of a modulo p^n that is congruent to root modulo p."""
    r, k = root % p, 1
    while k < n:
        k = min(2 * k, n)
        r = (r - (r * r - a) * pow(2 * r, -1, p**k)) % p**k
    assert (r * r - a) % p**n == 0
    return r


def hyperbolic_basis(Qm, p: int, n: int = 1):
    """Vectors e1, f1, e2, f2 modulo p^n with Q(w0 e1 + w1 f1 + w2 e2 + w3 f2) = w0 w1 + w2 w3,
    and the Gram matrix of the polar form of Q.  Every choice is made modulo p, so the result
    for p^n reduces to the result for p."""
    m = p**n

    def Qf(v):
        t = 0
        for mon, c in Qm.items():
            i, j = [k for k in range(4) for _ in range(mon[k])]
            t += c * v[i] * v[j]
        return t % m

    def B(v, w):
        return (Qf([a + b for a, b in zip(v, w)]) - Qf(v) - Qf(w)) % m

    unit = [[int(i == j) for j in range(4)] for i in range(4)]
    comb = lambda cs, vs: [sum(c * v[i] for c, v in zip(cs, vs)) % m for i in range(4)]
    inv = lambda t: pow(t, -1, m)
    independent = lambda v, w: any((v[i] * w[j] - v[j] * w[i]) % p for i in range(4) for j in range(4))
    e1 = [1, 0, 0, 0]
    assert Qf(e1) == 0
    g = next(v for v in unit if B(e1, v) % p)
    g = [t * inv(B(e1, g)) % m for t in g]
    f1 = comb([1, -Qf(g)], [g, e1])
    comp = [comb([1, -B(t, f1), -B(t, e1)], [t, e1, f1]) for t in unit]
    c1 = next(v for v in comp if any(t % p for t in v))
    c2 = next(v for v in comp if independent(v, c1))
    if Qf(c1) % p == 0:
        c1 = comb([1, 1], [c1, c2]) if Qf(c2) % p == 0 else c2
        c2 = next(v for v in comp if independent(v, c1))
    a, b, c = Qf(c1), B(c1, c2), Qf(c2)
    disc = (b * b - 4 * a * c) % m
    d0 = next((t for t in range(1, p) if (t * t - disc) % p == 0), None)
    if d0 is None:
        raise ValueError(f"the rulings of the quadric are not rational mod {p}")
    e2 = comb([(-b + hensel_sqrt(disc, d0, p, n)) * inv(2 * a), 1], [c1, c2])
    g = next(v for v in (c1, c2) if B(e2, v) % p)
    g = [t * inv(B(e2, g)) % m for t in g]
    f2 = comb([1, -Qf(g)], [g, e2])
    basis = [e1, f1, e2, f2]
    assert [Qf(v) for v in basis] == [0, 0, 0, 0]
    assert [[B(v, w) for w in basis] for v in basis] == [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
    return basis, [[B(u, v) for v in unit] for u in unit]


def form33(Cm, basis, m: int):
    """G(u, v) = C at the point w = (1, -u v, v, u) of the quadric, modulo m: the dictionary
    (i, j) -> coefficient of u^i v^j."""
    wmon, wsign = [(0, 0), (1, 1), (0, 1), (1, 0)], [1, -1, 1, 1]
    X = [{wmon[j]: wsign[j] * basis[j][i] % m for j in range(4)} for i in range(4)]

    def mul(f, g):
        out = {}
        for (a, b), x in f.items():
            for (c, d), y in g.items():
                out[(a + c, b + d)] = (out.get((a + c, b + d), 0) + x * y) % m
        return out

    G = {}
    for mon, c in Cm.items():
        term = {(0, 0): c}
        for i in range(4):
            for _ in range(mon[i]):
                term = mul(term, X[i])
        for k, v in term.items():
            G[k] = (G.get(k, 0) + v) % m
    assert all(i <= 3 and j <= 3 for i, j in G)
    return G


def bidegree33(Qp, Cp, p: int):
    """The curve as G(u, v) = 0 of bidegree (3, 3) over F_p."""
    G = form33(Cp, hyperbolic_basis(Qp, p)[0], p)
    G = {k: v for k, v in G.items() if v}
    assert max(i for i, _ in G) == 3 and max(j for _, j in G) == 3
    return G


# ---------------------------------------------------------------- the planes

def solve_planes(p: int, G):
    """The 240 solutions (a, b, c, R) as a parametrization by the roots of a polynomial of degree
    240 over F_p: (names, eliminant, list of polynomials)."""
    a, b, c, u, w = symbols("a b c u w")
    r = symbols("r0:4")
    S = sum(g * u**i * (-(a + b * u))**j * (c + u)**(3 - j) for (i, j), g in G.items())
    R = sum(r[k] * u**k for k in range(4))
    diff = Poly(expand(S - R * R), u)
    variables = [a, b, c, *r, w]
    eqs = [Poly(diff.coeff_monomial(u**k), *variables, modulus=p) for k in range(7)]
    eqs.append(Poly(w * (a - b * c) - 1, *variables, modulus=p))
    with tempfile.TemporaryDirectory() as tmp:
        src, dst = Path(tmp) / "in.ms", Path(tmp) / "out.ms"
        src.write_text(",".join(map(str, variables)) + f"\n{p}\n"
                       + ",\n".join(str(e.as_expr()).replace("**", "^") for e in eqs) + "\n")
        subprocess.run(["msolve", "-f", str(src), "-o", str(dst)], check=True, capture_output=True)
        out = json.loads(dst.read_text().strip().rstrip(":").replace("'", '"'))
    assert out[0] == 0, "the system is not zero-dimensional"
    _, nvars, degree, names, form, par = out[1]
    assert degree == 240, f"{degree} solutions instead of 240"
    assert par[1][1][1] == [1] and form == [0] * (nvars - 1) + [1]
    return names, par[1][0][1], [q[0][1] for q in par[1][2]]


class Planes:
    """The 120 planes over a finite field, with their contact cubics."""

    def __init__(self, p: int, G):
        names, elim, params = solve_planes(p, G)
        degs = [f.degree() for f, _ in nmod_poly(elim, p).factor()[1]]
        self.p, self.k = p, lcm(*degs)
        self.F = F = fq_default_ctx(p, self.k, var="g")
        PF = fq_default_poly_ctx(F)
        roots = [t for t, _ in PF(elim).roots()]
        assert len(roots) == 240
        ev = lambda cs, t: PF(cs).evaluate(t)
        sols = {}
        for t in roots:
            val = {names[-1]: t}
            val.update({n: -ev(cs, t) for n, cs in zip(names, params)})   # x_i = -p_i(t)
            key = (val["a"], val["b"], val["c"])
            sols.setdefault(key, []).append([val[f"r{i}"] for i in range(4)])
        assert len(sols) == 120 and all(len(v) == 2 for v in sols.values())
        self.abc = list(sols)
        self.R = [sols[k][0] for k in self.abc]
        assert all(R[3] != 0 for R in self.R), "a contact point at u = infinity"
        self.index = {k: i for i, k in enumerate(self.abc)}
        self.frob = [self.index[tuple(x ** p for x in k)] for k in self.abc]
        self.rows = [self._conditions(i) for i in range(120)]

    def _conditions(self, i):
        """3 x 9 matrix: the conditions for a form sum phi_jk u^j v^k of bidegree (2, 2) to
        vanish on D_H, namely phi(u, m(u)) (c + u)^2 = 0 mod R(u)."""
        F = self.F
        a, b, c = self.abc[i]
        R = self.R[i]
        inv = R[3] ** -1
        red = [x * inv for x in R[:3]]                    # u^3 = -(red . (1, u, u^2))

        def mul(f, g):
            out = [F(0)] * (len(f) + len(g) - 1)
            for i1, x in enumerate(f):
                for i2, y in enumerate(g):
                    out[i1 + i2] = out[i1 + i2] + x * y
            return out

        def reduce(f):
            f = list(f) + [F(0)] * (3 - len(f))
            for d in range(len(f) - 1, 2, -1):
                top = f[d]
                for e in range(3):
                    f[d - 3 + e] = f[d - 3 + e] - top * red[e]
            return f[:3]

        num, den = [-a, -b], [c, F(1)]
        cols = []
        for j in range(3):
            for k in range(3):
                f = [F(0)] * j + [F(1)]
                for _ in range(k):
                    f = mul(f, num)
                for _ in range(2 - k):
                    f = mul(f, den)
                cols.append(reduce(f))
        return [[cols[n][e] for n in range(9)] for e in range(3)]

    def syzygetic(self, i, j, k) -> bool:
        """D_i + D_j + D_k lies on a form of bidegree (2, 2)."""
        M = [list(row) for t in (i, j, k) for row in self.rows[t]]
        F = self.F
        n = 9
        for col in range(n):
            piv = next((r for r in range(col, n) if M[r][col] != 0), None)
            if piv is None:
                return True
            M[col], M[piv] = M[piv], M[col]
            inv = M[col][col] ** -1
            for r in range(col + 1, n):
                if M[r][col] != 0:
                    f = M[r][col] * inv
                    M[r] = [x - f * y for x, y in zip(M[r], M[col])]
        return False


# ---------------------------------------------------------------- linear algebra over F_2

def rank_and_pivots(rows):
    """Row echelon over F_2 of rows given as integers: (rank, pivot columns as bit positions)."""
    basis, piv = [], []
    for r in rows:
        for b, pv in zip(basis, piv):
            if r >> pv & 1:
                r ^= b
        if r:
            pv = r.bit_length() - 1
            basis.append(r)
            piv.append(pv)
    return len(basis), piv


def mat_inverse(M, n):
    A = [M[i] | 1 << (n + i) for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r] >> col & 1)
        A[col], A[piv] = A[piv], A[col]
        for r in range(n):
            if r != col and A[r] >> col & 1:
                A[r] ^= A[col]
    return [a >> n for a in A]


def charpoly_f2(M, n):
    """The characteristic polynomial of an n x n matrix over F_2 (rows as integers), as the
    list of its coefficients, constant term first.  Computed from the orbits of vectors."""
    apply = lambda v: sum(1 << i for i in range(n) if bin(M[i] & v).count("1") & 1)
    # minimal polynomials of cyclic subspaces, multiplied along a filtration
    poly = [1]
    span: list[int] = []

    def reduce(v):
        for b in span:
            if v ^ b < v:
                v ^= b
        return v

    for start in range(n):
        v = reduce(1 << start)
        if not v:
            continue
        chain, images = [], []
        w = 1 << start
        while True:
            red = reduce(w)
            # express red through the chain (mod span)
            coords, t = 0, red
            for idx, c in enumerate(chain):
                if t ^ c < t:
                    t ^= c
                    coords |= 1 << idx
            if t == 0:
                break
            chain.append(t)
            images.append((w, coords))
            w = apply(w)
        # relation: A^d e = sum coords_i A^i e (mod span), in the reduced basis of the chain
        d = len(chain)
        # rebuild the relation in terms of powers: solve triangular system
        basis_exp = []                       # chain[i] = sum_j T[i][j] A^j e (mod span)
        T = []
        for i, (wv, _) in enumerate(images):
            t, row = reduce(wv), 1 << i
            for idx in range(i):
                if t ^ chain[idx] < t:
                    t ^= chain[idx]
                    row ^= T[idx]
            T.append(row)
        t, rel = reduce(w), 1 << d
        for idx in range(d):
            if t ^ chain[idx] < t:
                t ^= chain[idx]
                rel ^= T[idx]
        factor = [(rel >> i) & 1 for i in range(d + 1)]
        new = [0] * (len(poly) + d)
        for i, x in enumerate(poly):
            for j, y in enumerate(factor):
                new[i + j] ^= x & y
        poly = new
        for c in chain:
            span.append(c)
        span.sort(reverse=True)
    assert len(poly) == n + 1
    return poly


def poly_str(cs) -> str:
    terms = ["1" if i == 0 else "x" if i == 1 else f"x^{i}" for i in range(len(cs) - 1, -1, -1) if cs[i]]
    return "+".join(terms)


def cycle_type(perm) -> str:
    seen, out = set(), Counter()
    for i in range(len(perm)):
        if i in seen:
            continue
        n, j = 0, i
        while j not in seen:
            seen.add(j)
            j = perm[j]
            n += 1
        out[n] += 1
    return " ".join(f"{n}^{m}" if m > 1 else str(n) for n, m in sorted(out.items()))


# ---------------------------------------------------------------- Jac[2]

def two_torsion(P: Planes):
    """Coordinates in F_2^8 of v_H = [D_H - D_0] (integers), the matrix Omega of the Weil pairing
    in these coordinates (<v, w> = v^T Omega w), and the matrix of Frobenius."""
    base = next((i for i in range(120) if P.frob[i] == i), 0)
    others = [i for i in range(120) if i != base]
    pair = {}
    for x, i in enumerate(others):
        for j in others[x + 1:]:
            pair[(i, j)] = pair[(j, i)] = 0 if P.syzygetic(base, i, j) else 1
    gram = [sum(pair.get((i, j), 0) << y for y, j in enumerate(others)) for i in others]
    rank, _ = rank_and_pivots(gram)
    assert rank == 8, f"the pairing has rank {rank}"
    # eight of the vectors whose rows are independent
    cols, basis_rows = [], []
    for y in range(119):
        if rank_and_pivots(basis_rows + [gram[y]])[0] > len(basis_rows):
            basis_rows.append(gram[y])
            cols.append(y)
    assert len(cols) == 8
    coord = {base: 0}
    for x, i in enumerate(others):
        coord[i] = sum((gram[x] >> y & 1) << n for n, y in enumerate(cols))     # (<v_i, v_k>)_k
    assert len(set(coord.values())) == 120
    # Omega = inverse of the Gram matrix of the eight basis vectors
    gk = [sum((gram[cols[m]] >> cols[n] & 1) << n for n in range(8)) for m in range(8)]
    omega = mat_inverse(gk, 8)
    form = lambda v, w: bin(sum(1 << m for m in range(8) if bin(omega[m] & w).count("1") & 1) & v).count("1") & 1
    for i, j in itertools.combinations(others, 2):
        assert form(coord[i], coord[j]) == pair[(i, j)]
    # Frobenius: v_H -> v_F(H) + v_F(H_0); its matrix from the images of the eight basis vectors
    shift = coord[P.frob[base]]
    kvec = [coord[others[y]] for y in cols]                 # coordinates of the basis vectors
    kimg = [coord[P.frob[others[y]]] ^ shift for y in cols]
    kinv = mat_inverse([sum((kvec[n] >> m & 1) << n for n in range(8)) for m in range(8)], 8)
    # A = [kimg] [kvec]^-1, rows as integers
    A = []
    for m in range(8):
        row = 0
        for n in range(8):
            bit = sum((kimg[t] >> m & 1) & (kinv[t] >> n & 1) for t in range(8)) & 1
            row |= bit << n
        A.append(row)
    act = lambda v: sum(1 << m for m in range(8) if bin(A[m] & v).count("1") & 1)
    for i in range(120):
        assert act(coord[i]) == coord[P.frob[i]] ^ shift
    return base, coord, omega, A, form, act


def odd_form_check(coord, form):
    """The 120 vectors are the zeros of a quadratic form q with polar form the pairing, q odd."""
    vecs = set(coord.values())
    # q is determined by its values on a basis; search the 2^8 choices through linear algebra:
    # q(v) = sum_i v_i q(e_i) + sum_{i<j} v_i v_j <e_i, e_j>
    cross = lambda v: sum(form(1 << i, 1 << j) for i in range(8) for j in range(i + 1, 8)
                          if v >> i & 1 and v >> j & 1) & 1
    good = [lin for lin in range(256)
            if all(((bin(lin & v).count("1") + cross(v)) & 1 == 0) == (v in vecs) for v in range(256))]
    return len(good) == 1


def lagrangians(form):
    """All 2295 Lagrangian subspaces of F_2^8, as frozensets of vectors."""
    level = {frozenset([0])}
    for _ in range(4):
        nxt = set()
        for S in level:
            for v in range(1, 256):
                if v not in S and all(form(v, w) == 0 for w in S):
                    nxt.add(frozenset(S | {v ^ w for w in S}))
        level = nxt
    assert len(level) == 2295
    return level


def stable_lagrangians(form, act):
    """The Lagrangians mapped to themselves by the linear map act."""
    return [W for W in lagrangians(form) if frozenset(act(v) for v in W) == W]


def analyse(p: int, r: int, QH, CH, expect) -> dict:
    Qp, Cp = reduce_model(QH, p, r), reduce_model(CH, p, r)
    npts = count_points(Qp, Cp, p)
    G = bidegree33(Qp, Cp, p)
    P = Planes(p, G)
    base, coord, omega, A, form, act = two_torsion(P)
    chi = charpoly_f2(A, 8)
    out = {"p": p, "sqrt_minus_23": r, "points": npts, "field_degree": P.k,
           "frobenius_on_planes": cycle_type(P.frob),
           "rational_base_plane": P.frob[base] == base,
           "zeros_of_an_odd_quadratic_form": odd_form_check(coord, form),
           "charpoly_on_Jac2": poly_str(chi)}
    assert all(form(act(1 << i), act(1 << j)) == form(1 << i, 1 << j) for i in range(8) for j in range(8))
    stable = []
    vec_of = {v: i for i, v in coord.items()}
    for W in stable_lagrangians(form, act):
        basis = []
        for v in sorted(W):
            if v and rank_and_pivots(basis + [v])[0] > len(basis):
                basis.append(v)
        # matrix of Frobenius on W in this basis
        def coords_in(v):
            return next(sum(1 << n for n in range(4) if m >> n & 1)
                        for m in range(16)
                        if v == [0, basis[0]][m & 1] ^ [0, basis[1]][m >> 1 & 1] ^ [0, basis[2]][m >> 2 & 1] ^ [0, basis[3]][m >> 3 & 1])
        cols = [coords_in(act(b)) for b in basis]
        Mw = [sum((cols[n] >> m & 1) << n for n in range(4)) for m in range(4)]
        # the 15 sets of 8 planes: classes of the 120 vectors modulo W
        blocks = {}
        for v, i in vec_of.items():
            blocks.setdefault(min(v ^ w for w in W), []).append(i)
        assert sorted(len(b) for b in blocks.values()) == [8] * 15
        keys = sorted(blocks)
        where = {i: n for n, k in enumerate(keys) for i in blocks[k]}
        on_blocks = [where[P.frob[blocks[k][0]]] for k in keys]
        pts = sorted(v for v in W if v)
        on_points = [pts.index(act(v)) for v in pts]
        stable.append({"charpoly": poly_str(charpoly_f2(Mw, 4)), "on_15_sets_of_planes": cycle_type(on_blocks),
                       "on_15_points": cycle_type(on_points)})
    stable.sort(key=lambda d: (d["charpoly"], d["on_15_sets_of_planes"], d["on_15_points"]))
    out["stable_lagrangians"] = stable
    # comparison with the data of the repository
    if expect:
        out["expected"] = expect
        out["charpoly_check"] = out["charpoly_on_Jac2"] == expect["P_mod_2"] and npts == expect["points"]
        cands = [d for d in stable if d["charpoly"] == expect.get("charpoly_on_W")
                 and (not expect.get("cycle_types_15") or d["on_15_sets_of_planes"] in expect["cycle_types_15"]
                      or d["on_15_points"] in expect["cycle_types_15"])]
        out["candidates_for_W"] = len(cands)
    return out


# ---------------------------------------------------------------- main

def expectations():
    """p -> what the repository already knows: points, P_p mod 2, the characteristic polynomial
    of Frobenius on W, the cycle types allowed on 15 objects."""
    out = {}
    table = json.loads((ROOT / "data" / "rustmath_wpf_tables.json").read_text())["X"]
    for row in table:
        if not row.get("counts"):
            continue
        p, a = row["p"], row["a"]
        cs = [1] + [x % 2 for x in a] + [x % 2 for x in a[2::-1]] + [1]       # palindromic mod 2
        out[p] = {"points": row["counts"][0], "P_mod_2": poly_str(cs)}
    for row in json.loads((ROOT / "data" / "golay_trace_formula.json").read_text())["primes"]:
        if row["p"] in out and "charpoly_of_Frobenius_on_W" in row:
            out[row["p"]]["charpoly_on_W"] = row["charpoly_of_Frobenius_on_W"]
    pred = json.loads((ROOT / "data" / "a8_frobenius_predictions.json").read_text())["primes"]
    for p, row in pred.items():
        if int(p) in out:
            norm = lambda s: " ".join(sorted(s.split(), key=lambda t: int(t.split("^")[0])))
            out[int(p)]["cycle_types_15"] = [norm(t) for t in row.get("cycle_types_15", [])]
    return out


def main():
    primes = [int(a) for a in sys.argv[1:]] or list(DEFAULT_PRIMES)
    QH, CH = load_model()
    expect = expectations()
    rows, failures = [], []
    for p in primes:
        if pow(-23 % p, (p - 1) // 2, p) != 1 or pow(RULINGS % p, (p - 1) // 2, p) != 1:
            print(p, "skipped: -23 or 4873 is not a square")
            continue
        if any(int(c.q) % p == 0 for h in (QH, CH) for ab in h.values() for c in ab):
            print(p, "skipped: it divides a denominator of the model")
            continue
        for r in [t for t in range(p) if (t * t + 23) % p == 0]:
            row = analyse(p, r, QH, CH, expect.get(p))
            rows.append(row)
            print(p, r, {k: v for k, v in row.items() if k not in ("stable_lagrangians", "expected")},
                  "stable Lagrangians:", len(row["stable_lagrangians"]), flush=True)
            if row.get("charpoly_check") is False:
                failures.append(f"p = {p}: characteristic polynomial or point count")
            if row.get("candidates_for_W") == 0:
                failures.append(f"p = {p}: no stable Lagrangian matches W")
    if not sys.argv[1:]:
        (ROOT / "data" / "tritangent_planes.json").write_text(json.dumps({
            "description": "The 120 tritangent planes of the canonical model of X modulo p (both "
                           "square roots of -23): the permutation by Frobenius, the "
                           "characteristic polynomial of Frobenius on Jac(X)[2] rebuilt from the "
                           "planes, and the Lagrangians stable under Frobenius with the "
                           "characteristic polynomial on each and the cycle types on its 15 sets "
                           "of 8 planes and on its 15 nonzero points.",
            "primes": rows}, indent=1) + "\n")
        print("wrote data/tritangent_planes.json")
    print("failures:", failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
