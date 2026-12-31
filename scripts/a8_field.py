#!/usr/bin/env python3
"""Polynomials of degree 15 and 8 for the A_8 field K_W of the Golay Lagrangian.

Galois acts on the Golay Lagrangian W in Jac(X)[2] through GL(W) = GL_4(F_2) = A_8.  The 120
tritangent planes of the canonical model fall into 15 sets of 8 (the theta characteristics with
a given restriction to W), permuted as the nonzero vectors of the dual of W.  This script
computes a polynomial for that action, and from it a polynomial of degree 8.

Method, for a prime p (59 and 71) at which Frobenius stabilizes one Lagrangian only, which is
then W (scripts/tritangent_planes.py):

  1. The canonical model has coefficients in Q(s), s^2 = -23.  Each square root r of -23 in Z_p
     gives a model over Z_p.  The planes found modulo p are lifted to (Z/p^n)[g]/(T), the
     unramified extension in which they are defined, by Newton iteration on the seven equations
     of the tritangent condition.
  2. The two models are two embeddings of the same curve, so over F_p there is a projective map
     between them; it is found from the F_p-points and the marked points (the origin of one model
     is the point B of the other).  It matches the planes of the two models.
  3. For a set S of 8 planes let xi_S be the sum over S of the ratio h_1/h_0 of two coefficients
     of the plane, plus the same sum for the matching planes of the conjugate model.  This is a
     trace from K_15(s) to K_15, so the 15 numbers xi_S are conjugate over Q and the polynomial
     prod (z - xi_S) has rational coefficients.  They are recovered from their residues mod p^n
     by rational reconstruction, with a margin of more than a thousand bits.
  4. PARI reduces the polynomial.  The 15 roots are labelled by vectors of F_2^4, and the eight
     letters of A_8 are eight sets of 630 four-element subsets of the labels
     (scripts/gap/a8_resolvent.g); the sums of the products of four roots over each set are the
     roots of a resolvent of degree 8 with integer coefficients.

Checks:
  * the computation at p = 71 gives the same two polynomials as at p = 59;
  * the fields are ramified at 2, 3, 23 only; the field of degree 15 has 7 real embeddings and
    the octic field none, as for a transvection; PARI finds the group A_8 for the octic;
  * at every prime of data/a8_frobenius_predictions.json the factorization types of both
    polynomials are among the predicted cycle types.

The polynomials are not proved correct by this script: they come from p-adic approximations.
What supports them is the agreement of two primes and the checks above.

Writes data/a8_field.json.  Needs msolve, gap and gp on PATH, sympy and python-flint.  About six
minutes.

Usage:  a8_field.py [--digits N]
"""
from __future__ import annotations

import argparse
import itertools
import json
import re
import subprocess
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

from flint import fmpz_mod_ctx, fmpz_mod_poly_ctx
from sympy import Poly, QQ, Rational

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import tritangent_planes as tp  # noqa: E402

PRIMES = (59, 71)


# ---------------------------------------------------------------- the ring (Z/p^n)[g]/(T)

class Ring:
    def __init__(self, p: int, T, n: int):
        self.p, self.n, self.Tint = p, n, T
        self.ctx = fmpz_mod_poly_ctx(fmpz_mod_ctx(p**n))
        self.T = self.ctx(T)
        self.zero, self.one = self.ctx([0]), self.ctx([1])

    def lift(self, a):
        return self.ctx([int(c) for c in a.coeffs()])

    def mul(self, a, b):
        return a.mul_mod(b, self.T)

    def inverse(self, a):
        """Newton iteration from the inverse modulo p."""
        R1 = Ring(self.p, self.Tint, 1)
        x, k = R1.lift(a).inverse_mod(R1.T), 1
        while k < self.n:
            k = min(2 * k, self.n)
            Rk = Ring(self.p, self.Tint, k)
            x, ak = Rk.lift(x), Rk.lift(a)
            x = Rk.mul(x, Rk.ctx([2]) - Rk.mul(ak, x))
        return self.lift(x)

    def constant(self, a) -> int:
        if a.degree() > 0:
            raise ValueError("not fixed by Frobenius")
        return int(a.constant_coefficient()) if a.degree() == 0 else 0

    def poly_with_roots(self, roots):
        poly = [self.one]
        for v in roots:
            new = [self.zero] * (len(poly) + 1)
            for d, c in enumerate(poly):
                new[d + 1] = new[d + 1] + c
                new[d] = new[d] - self.mul(c, v)
            poly = new
        return [self.constant(c) for c in poly]

    def evaluate(self, coeffs, v):
        acc = self.zero
        for c in reversed(coeffs):
            acc = self.mul(acc, v) + self.ctx([c])
        return acc


def pmul(R: Ring, f, g):
    out = [R.zero] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] = out[i + j] + R.mul(x, y)
    return out


def mat_mul(R: Ring, A, B):
    return [[sum((R.mul(A[i][k], B[k][j]) for k in range(len(B))), R.zero) for j in range(len(B[0]))]
            for i in range(len(A))]


# ---------------------------------------------------------------- Newton iteration

def system(R: Ring, Gj, x):
    """The seven coefficients of S(u) - R(u)^2, S(u) = G(u, v)(c + u)^3 at v = -(a + b u)/(c + u),
    and their Jacobian matrix, at x = (a, b, c, r0, r1, r2, r3)."""
    a, b, c = x[:3]
    rr = list(x[3:])
    A1, C1 = [-a, -b], [c, R.one]
    Ap, Cp = [[R.one], A1], [[R.one], C1]
    for _ in range(2):
        Ap.append(pmul(R, Ap[-1], A1))
        Cp.append(pmul(R, Cp[-1], C1))
    S, dSa, dSc = [R.zero] * 7, [R.zero] * 7, [R.zero] * 7

    def add(target, coeffs, P, scale=1):
        for i, g in enumerate(coeffs):
            if g:
                sc = R.ctx([g * scale])
                for k, y in enumerate(P):
                    target[i + k] = target[i + k] + sc * y

    for j in range(4):
        add(S, Gj[j], pmul(R, Ap[j], Cp[3 - j]))
        if j >= 1:
            add(dSa, Gj[j], pmul(R, Ap[j - 1], Cp[3 - j]), -j)
        if j <= 2:
            add(dSc, Gj[j], pmul(R, Ap[j], Cp[2 - j]), 3 - j)
    dSb = [R.zero] + dSa[:6]
    R2 = pmul(R, rr, rr)
    two = R.ctx([2])
    F = [S[n] - R2[n] for n in range(7)]
    J = [[dSa[n], dSb[n], dSc[n]] + [(-(two * rr[n - k]) if 0 <= n - k <= 3 else R.zero) for k in range(4)]
         for n in range(7)]
    return F, J


def inverse_mod_p(R1: Ring, J):
    n = len(J)
    M = [list(J[i]) + [R1.one if i == j else R1.zero for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if not M[r][col].is_zero())
        M[col], M[piv] = M[piv], M[col]
        inv = M[col][col].inverse_mod(R1.T)
        M[col] = [R1.mul(x, inv) for x in M[col]]
        for r in range(n):
            if r != col and not M[r][col].is_zero():
                f = M[r][col]
                M[r] = [x - R1.mul(f, y) for x, y in zip(M[r], M[col])]
    return [row[n:] for row in M]


def newton(p: int, T, G, N: int, x0):
    """The solution of the tritangent system modulo p^N that reduces to x0 modulo p."""
    Gj = lambda m: [[G.get((i, j), 0) % m for i in range(4)] for j in range(4)]
    R, n = Ring(p, T, 1), 1
    x = [R.ctx(c) for c in x0]
    F, J = system(R, Gj(p), x)
    assert all(f.is_zero() for f in F), "not a solution modulo p"
    Jinv = inverse_mod_p(R, J)
    while n < N:
        n = min(2 * n, N)
        R = Ring(p, T, n)
        x = [R.lift(e) for e in x]
        Jinv = [[R.lift(e) for e in row] for row in Jinv]
        F, J = system(R, Gj(p**n), x)
        two = R.ctx([2])
        JJ = mat_mul(R, J, Jinv)
        Jinv = mat_mul(R, Jinv, [[(two - JJ[i][j]) if i == j else -JJ[i][j] for j in range(7)] for i in range(7)])
        dx = mat_mul(R, Jinv, [[f] for f in F])
        x = [x[i] - dx[i][0] for i in range(7)]
    F, _ = system(R, Gj(p**n), x)
    assert all(f.is_zero() for f in F), "the Newton iteration did not converge"
    return x


# ---------------------------------------------------------------- one model over Z_p

class Model:
    def __init__(self, QH, CH, p: int, r0: int, N: int):
        self.p, self.N = p, N
        m = p**N
        self.s = tp.hensel_sqrt(-23, r0, p, N)
        red = lambda h: {mon: (int(a.p) * pow(int(a.q), -1, m) + int(b.p) * pow(int(b.q), -1, m) * self.s) % m
                         for mon, (a, b) in h.items()}
        self.Qm, self.Cm = red(QH), red(CH)
        self.basis, self.gram = tp.hyperbolic_basis(self.Qm, p, N)
        self.G = tp.form33(self.Cm, self.basis, m)
        self.P = tp.Planes(p, {k: v % p for k, v in self.G.items() if v % p})
        self.T = [int(c) for c in self.P.F.modulus().coeffs()]
        self.R = Ring(p, self.T, N)

    def covector_mod_p(self, i: int):
        """The plane i in the coordinates of the model, over the finite field.  The curve
        a + b u + c v + u v = 0 is the polar plane of the point a f1 - e1 + c f2 + b e2."""
        F, p = self.P.F, self.p
        a, b, c = self.P.abc[i]
        e1, f1, e2, f2 = self.basis
        pole = [a * (f1[t] % p) - (e1[t] % p) + c * (f2[t] % p) + b * (e2[t] % p) for t in range(4)]
        return [sum((F(self.gram[t][u] % p) * pole[u] for u in range(4)), F(0)) for t in range(4)]

    def lift_planes(self):
        """The same covectors over (Z/p^N)[g]/(T)."""
        R = self.R
        e1, f1, e2, f2 = self.basis
        out = []
        for i in range(120):
            x0 = [e.to_list() for e in (*self.P.abc[i], *self.P.R[i])]
            a, b, c = newton(self.p, self.T, self.G, self.N, x0)[:3]
            pole = [a * f1[t] - R.ctx([e1[t]]) + c * f2[t] + b * e2[t] for t in range(4)]
            out.append([sum((pole[u] * self.gram[t][u] for u in range(4)), R.zero) for t in range(4)])
        return out

    def golay_sets(self):
        """The 15 sets of 8 planes attached to the unique Frobenius-stable Lagrangian W, indexed
        by labels 1 .. 15: the restriction to W of the theta characteristic, as a vector of F_2^4
        (binary digits of the label) in a basis of W.  Galois acts linearly on the labels."""
        P = self.P
        base, coord, omega, A, form, act = tp.two_torsion(P)
        stable = tp.stable_lagrangians(form, act)
        assert len(stable) == 1, f"{len(stable)} stable Lagrangians"
        W = stable[0]
        wb = []
        for v in sorted(W):
            if v and tp.rank_and_pivots(wb + [v])[0] > len(wb):
                wb.append(v)
        zeros = set(coord.values())                    # the zeros of the quadratic form of the base plane
        label = {}
        for i, v in coord.items():
            L = sum(((w not in zeros) ^ form(v, w)) << n for n, w in enumerate(wb))
            label.setdefault(L, []).append(i)
        assert sorted(label) == list(range(1, 16)) and all(len(b) == 8 for b in label.values())
        of = {i: L for L, b in label.items() for i in b}
        fl = {L: of[P.frob[label[L][0]]] for L in label}
        assert all(fl[a ^ b] == fl[a] ^ fl[b] for a in label for b in label if a != b), "not linear"
        return [sorted(label[L]) for L in range(1, 16)]


# ---------------------------------------------------------------- matching the two models

def marked_point():
    """The point B of the model: coordinates (a, b) for a + b s."""
    src = (ROOT / "scripts" / "achiral" / "witness.py").read_text()
    ns: dict = {}
    exec(src[:src.index("def red(")], ns)
    out = []
    for e in ns["B"]:
        pc = Poly(e, ns["s"], domain=QQ)
        out.append((Rational(pc.nth(0)), Rational(pc.nth(1))))
    return out


def points_mod_p(Qp, Cp, p: int):
    pts = itertools.chain(((1, a, b, c) for a in range(p) for b in range(p) for c in range(p)),
                          ((0, 1, b, c) for b in range(p) for c in range(p)),
                          ((0, 0, 1, c) for c in range(p)), [(0, 0, 0, 1)])
    return [pt for pt in pts if tp.evaluate(Qp, pt, p) == 0 and tp.evaluate(Cp, pt, p) == 0]


def inverse_matrix(M, p: int):
    n = len(M)
    A = [list(M[i]) + [int(i == j) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] % p), None)
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], -1, p)
        A[col] = [x * inv % p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] % p:
                f = A[r][col]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]


def normalize(v, p: int):
    k = next(i for i in range(4) if v[i] % p)
    inv = pow(v[k], -1, p)
    return tuple(x * inv % p for x in v)


def matching_matrix(m1: Model, m2: Model, Bq):
    """The matrix M over F_p with M(X_1) = X_2 that sends the origin A of the first model to the
    point B of the second and B to A: the two models are conjugate, and conjugation exchanges
    the two marked points.  Found from a projective frame of F_p-points; it is unique."""
    p = m1.p
    red = lambda h: {k: v % p for k, v in h.items()}
    pts1 = points_mod_p(red(m1.Qm), red(m1.Cm), p)
    pts2 = points_mod_p(red(m2.Qm), red(m2.Cm), p)
    set2 = set(pts2)
    Bpoint = lambda s: normalize([1] + [(int(a.p) * pow(int(a.q), -1, p) + int(b.p) * pow(int(b.q), -1, p) * s) % p
                                        for a, b in Bq], p)
    A, B1, B2 = (1, 0, 0, 0), Bpoint(m1.s % p), Bpoint(m2.s % p)
    assert A in pts1 and B1 in pts1 and A in set2 and B2 in set2
    matvec = lambda M, v: [sum(M[i][j] * v[j] for j in range(4)) % p for i in range(4)]
    others = [pt for pt in pts1 if pt not in (A, B1)]
    for P1, P2, P3 in itertools.combinations(others, 3):
        Fa = [[A[i], B1[i], P1[i], P2[i]] for i in range(4)]
        Fai = inverse_matrix(Fa, p)
        if Fai is not None:
            lam = matvec(Fai, P3)
            if all(lam):
                break
    tests = [matvec(Fai, pt) for pt in others if pt not in (P1, P2, P3)][:6]
    targets = [pt for pt in pts2 if pt not in (A, B2)]
    found = []
    for T1, T2 in itertools.permutations(targets, 2):
        Fb = [[B2[i], A[i], T1[i], T2[i]] for i in range(4)]
        Fbi = inverse_matrix(Fb, p)
        if Fbi is None:
            continue
        for T3 in targets:
            if T3 in (T1, T2):
                continue
            mu = matvec(Fbi, T3)
            if not all(mu):
                continue
            d = [mu[i] * pow(lam[i], -1, p) % p for i in range(4)]
            if all(normalize(matvec(Fb, [d[i] * nu[i] % p for i in range(4)]), p) in set2 for nu in tests):
                M = [[sum(Fb[i][k] * d[k] * Fai[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]
                if all(normalize(matvec(M, pt), p) in set2 for pt in pts1):
                    found.append(M)
    assert len(found) == 1, f"{len(found)} projective maps between the two models"
    return found[0]


def match_planes(m1: Model, m2: Model, M):
    """match[i] = the plane of the second model that is the plane i of the first."""
    p, F = m1.p, m1.P.F
    Mi = inverse_matrix(M, p)

    def key(v):
        k = next(i for i in range(4) if not v[i].is_zero())
        inv = v[k] ** -1
        return tuple(tuple((x * inv).to_list()) for x in v)

    idx2 = {key(m2.covector_mod_p(i)): i for i in range(120)}
    match = []
    for i in range(120):
        h = m1.covector_mod_p(i)
        match.append(idx2[key([sum((h[t] * F(Mi[t][u]) for t in range(4)), F(0)) for u in range(4)])])
    assert sorted(match) == list(range(120))
    return match


# ---------------------------------------------------------------- the invariants

def rational(a: int, m: int):
    """The fraction n/d = a mod m with |n|, d <= sqrt(m/2), or None."""
    bound = isqrt(m // 2)
    r0, r1, s0, s1 = m, a % m, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        return None
    return Fraction(r1, s1)


class Prime:
    """Everything at one prime: the 15 numbers xi_S in the ring, labelled 1 .. 15."""

    def __init__(self, QH, CH, Bq, p: int, N: int):
        roots = [t for t in range(p) if (t * t + 23) % p == 0]
        self.p, self.N = p, N
        m1, m2 = Model(QH, CH, p, roots[0], N), Model(QH, CH, p, roots[1], N)
        assert m1.T == m2.T
        match = match_planes(m1, m2, matching_matrix(m1, m2, Bq))
        sets1, sets2 = m1.golay_sets(), m2.golay_sets()
        # the sets of the second model are the images of the sets of the first
        assert sorted(sorted(match[i] for i in b) for b in sets1) == sorted(sets2)
        self.R = R = m1.R
        h1, h2 = m1.lift_planes(), m2.lift_planes()
        c1 = [R.mul(h[1], R.inverse(h[0])) for h in h1]
        c2 = [R.mul(h[1], R.inverse(h[0])) for h in h2]
        self.xi = []
        for b in sets1:
            v = R.zero
            for i in b:
                v = v + c1[i] + c2[match[i]]
            self.xi.append(v)

    def degree15(self):
        """prod (z - xi_S) over Q: (coefficients, bits of the largest numerator or denominator)."""
        m = self.p**self.N
        co = [rational(c, m) for c in self.R.poly_with_roots(self.xi)]
        assert all(c is not None for c in co), "rational reconstruction failed"
        return co, max(max(abs(c.numerator), c.denominator).bit_length() for c in co)

    def octic(self, back, Q15, orbits):
        """The resolvent of degree 8 (integers), from the roots of the reduced polynomial Q15;
        back is the polynomial with back(xi) = root of Q15."""
        R, m = self.R, self.p**self.N
        assert all(c.denominator % self.p for c in back)
        bco = [c.numerator * pow(c.denominator, -1, m) % m for c in back]
        rho = [R.evaluate(bco, v) for v in self.xi]
        assert all(R.evaluate(Q15, r).is_zero() for r in rho)
        theta = []
        for o in orbits:
            acc = R.zero
            for sub in o:
                t = rho[sub[0] - 1]
                for j in sub[1:]:
                    t = R.mul(t, rho[j - 1])
                acc = acc + t
            theta.append(acc)
        co = R.poly_with_roots(theta)
        co = [c - m if c > m // 2 else c for c in co]
        return co, max(abs(c).bit_length() for c in co)


# ---------------------------------------------------------------- PARI and GAP

def gp(program: str) -> list[str]:
    r = subprocess.run(["gp", "-q"], input="default(parisizemax, 4000000000);\n" + program + "\nquit;\n",
                       capture_output=True, text=True, timeout=3600)
    return [ln for ln in r.stdout.splitlines() if ln.strip() and "Warning" not in ln]


def pol(coeffs) -> str:
    return " + ".join(f"({c})*x^{i}" for i, c in enumerate(coeffs))


def gp_list(s: str):
    return [Fraction(t) for t in s.strip().strip("[]").replace(" ", "").split(",")]


def field_data(coeffs, galois: bool = False) -> dict:
    """Discriminant, number of real roots, and factorization types at the primes below 132."""
    prog = [f"T = {pol(coeffs)};", "print(factor(nfdisc(T)));", "print(polsturm(T));",
            'forprime(p = 5, 131, if(poldisc(T) % p, print("F ", p, " ", vecsort(apply(f -> poldegree(f), factormod(T, p)[,1]~)))));']
    if galois:
        prog.append('print("G ", polgalois(T));')
    lines = gp("\n".join(prog))
    fac = [int(t) for t in re.findall(r"-?\d+", lines[0])]
    out = {"discriminant": {str(fac[i]): fac[i + 1] for i in range(0, len(fac), 2)},
           "real_roots": int(lines[1]), "frobenius": {}}
    for ln in lines[2:]:
        if ln.startswith("F "):
            _, p, typ = ln.split(" ", 2)
            out["frobenius"][p] = json.loads(typ)
        elif ln.startswith("G "):
            out["galois_group"] = ln[2:].strip()
    return out


def letters():
    r = subprocess.run(["gap", "-q", str(ROOT / "scripts" / "gap" / "a8_resolvent.g")],
                       capture_output=True, text=True, timeout=3600, stdin=subprocess.DEVNULL)
    orbits = json.loads(re.sub(r"\s+", " ", r.stdout.split("ORBITS\t")[1]))
    assert len(orbits) == 8 and len({len(o) for o in orbits}) == 1
    return orbits


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--digits", type=int, default=384, help="p-adic digits (default 384)")
    args = ap.parse_args()
    QH, CH = tp.load_model()
    Bq = marked_point()
    orbits = letters()
    pred = json.loads((ROOT / "data" / "a8_frobenius_predictions.json").read_text())

    runs, raw15, raw8, reduced = [], None, None, None
    for p in PRIMES:
        P = Prime(QH, CH, Bq, p, args.digits)
        co, bits = P.degree15()
        if raw15 is None:
            raw15 = co
            lines = gp(f"v = polredbest({pol(co)}, 1); print(Vecrev(v[1])); print(Vecrev(lift(modreverse(v[2]))));")
            reduced = [int(c) for c in gp_list(lines[0])]
            back = gp_list(lines[1])
        assert co == raw15, f"the polynomial of degree 15 at {p} differs"
        oc, obits = P.octic(back, reduced, orbits)
        if raw8 is None:
            raw8 = oc
        assert oc == raw8, f"the resolvent of degree 8 at {p} differs"
        runs.append({"p": p, "digits": args.digits, "bits_available": (p**args.digits).bit_length(),
                     "bits_of_degree_15_coefficients": bits, "bits_of_octic_coefficients": obits})
        print(runs[-1], flush=True)

    octic = [int(c) for c in gp_list(gp(f"print(Vecrev(polredabs({pol(raw8)})));")[0])]
    d15, d8 = field_data(reduced), field_data(octic, galois=True)
    # comparison with the predictions
    norm = lambda s: sorted(int(t.split("^")[0]) for t in s.split() for _ in range(int(t.split("^")[1]) if "^" in t else 1))
    pairs = {(tuple(norm(c["cycle_type_8"])), tuple(norm(c["cycle_type_15"]))) for c in pred["classes"]}
    agree = {"degree_15": 0, "octic": 0, "primes": 0}
    failures = []
    for p, row in pred["primes"].items():
        if p not in d15["frobenius"] or p not in d8["frobenius"]:
            continue
        agree["primes"] += 1
        ok15 = d15["frobenius"][p] in [norm(t) for t in row["cycle_types_15"]]
        ok8 = d8["frobenius"][p] in [norm(t) for t in row["cycle_types_8"]]
        agree["degree_15"] += ok15
        agree["octic"] += ok8
        if not (ok15 and ok8):
            failures.append(f"p = {p}: {d8['frobenius'][p]} {d15['frobenius'][p]}")
    for p in d15["frobenius"]:
        if p in d8["frobenius"] and (tuple(d8["frobenius"][p]), tuple(d15["frobenius"][p])) not in pairs:
            failures.append(f"p = {p}: the two cycle types do not belong to one class of A_8")
    for d in (d15, d8):
        if set(d["discriminant"]) - {"2", "3", "23"}:
            failures.append("ramification outside 2, 3, 23")
    if d15["real_roots"] != 7 or d8["real_roots"] != 0 or "A8" not in d8.get("galois_group", ""):
        failures.append("signature or Galois group")

    out = {
        "description": "The A_8 field K_W of the Golay Lagrangian of Jac(X)[2]. degree_15: the "
                       "action on the 15 sets of 8 tritangent planes (the nonzero vectors of the "
                       "dual of W); octic: the action on 8 letters. Polynomials are lists of "
                       "coefficients, constant term first. 'from_invariants' is the polynomial of "
                       "the 15 traces described in scripts/a8_field.py, as [numerator, "
                       "denominator]; 'polynomial' is its reduction by PARI. The octic is the "
                       "polredabs of the resolvent. Found from p-adic approximations at two "
                       "primes, which agree; not proved.",
        "runs": runs,
        "degree_15": {"from_invariants": [[c.numerator, c.denominator] for c in raw15],
                      "polynomial": reduced, **d15},
        "octic": {"resolvent": raw8, "polynomial": octic, **d8},
        "predictions": agree,
    }
    (ROOT / "data" / "a8_field.json").write_text(json.dumps(out, indent=1) + "\n")
    print("degree 15:", reduced, d15["discriminant"], d15["real_roots"])
    print("octic:", octic, d8["discriminant"], d8["real_roots"], d8.get("galois_group"))
    print("predictions:", agree)
    print("failures:", failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
