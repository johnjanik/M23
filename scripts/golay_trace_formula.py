#!/usr/bin/env python3
"""The trace formula for the Golay local system, and the orientation of Frobenius on W.

Let j : U -> P^1 be the complement of the branch points 0, +-sqrt(-23) of pi : X -> P^1 and
let G_0 be the F_2-local system on U whose stalk at t is the even Golay code on the fibre of
pi (the roots of F(t, V)).  Then

    W = H^1(P^1, j_* G_0)  inside  H^1(X, F_2) = Jac(X)[2],

and H^0 = H^2 = 0.  For a prime p of good reduction of the cover the Lefschetz trace formula
with F_2 coefficients reads

    Tr( Frob_p^{-1} | W )  =  sum over x in P^1(F_p) of  Tr( F_x | (j_* G_0)_x )     in F_2,

with Frob_p the arithmetic Frobenius acting on W inside Jac(X)[2] and F_x the geometric
Frobenius at x.  The local terms:

  * x unbranched.  F_x acts on subsets of the fibre by B -> sigma^{-1}(B), sigma the
    permutation v -> v^p of the 23 roots.  For the classes 1A, 2A, 3A, 4A, 5A, 6A, 8A, 11AB the
    trace is 1, 1, 0, 1, 1, 0, 1, 0.  For the cycle types 1^2 7^3, 2 7 14, 3 5 15 and 23 the
    two classes of M23 (inverse to each other) have traces 0 and 1, and the class of sigma is
    found from the Steiner system on the p-adic roots: among the systems invariant under sigma
    exactly one has the Golay invariant J_5 equal to n(t)/c_23(t) (data/J5_family.json).
  * x = 0.  The stalk is the 7-dimensional space of codewords fixed by g_1; the trace is 0 if
    Frobenius permutes the seven unramified points of the fibre in one cycle and 1 otherwise
    (checked on all 2688 elements of the centraliser of g_1).
  * x = +-sqrt(-23).  The stalk is 0.

The left side is the coefficient c of x in the characteristic polynomial
x^4 + a x^3 + b x^2 + c x + 1 of Frob_p on W.  The point counts give this polynomial up to
x -> 1/x only, so the formula is a parameter-free check when a = c, and it decides between the
polynomial and its reverse when a != c.

Roots are computed by PARI (polrootspadic in the unramified extension), everything else is
exact arithmetic in (Z/p^M)[t]/(T).  Fibres through a node of the plane model, and fibres on
which V has a pole, are treated p-adically like the others.

Usage:  golay_trace_formula.py [p ...]      (default: the primes of data/rustmath_wpf_tables.json)
"""
from __future__ import annotations

import itertools
import json
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm
from multiprocessing import Pool
from pathlib import Path

from flint import fmpz_mod_ctx, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from m23golay import arith, data, golay, m23  # noqa: E402
from m23golay.f2 import Span  # noqa: E402
from m23golay.perm import cycles_of, fixed_points, inv  # noqa: E402

PRECISION = 24                      # p-adic digits asked from PARI
PLAIN = {                           # cycle type -> trace on G_0 (classes with one cycle type)
    (1,) * 23: 1, (1,) * 7 + (2,) * 8: 1, (1,) * 5 + (3,) * 6: 0, (1, 1, 1, 2, 2, 4, 4, 4, 4): 1,
    (1, 1, 1, 5, 5, 5, 5): 1, (1, 2, 2, 3, 3, 6, 6): 0, (1, 2, 4, 8, 8): 1, (1, 11, 11): 0,
}
PLAIN_NAME = {(1,) * 23: "1A", (1,) * 7 + (2,) * 8: "2A", (1,) * 5 + (3,) * 6: "3A",
              (1, 1, 1, 2, 2, 4, 4, 4, 4): "4A", (1, 1, 1, 5, 5, 5, 5): "5A",
              (1, 2, 2, 3, 3, 6, 6): "6A", (1, 2, 4, 8, 8): "8A", (1, 11, 11): "11AB"}
SPLIT = {(1, 1, 7, 7, 7): "7AB", (2, 7, 14): "14AB", (3, 5, 15): "15AB", (23,): "23AB"}


# ---------------------------------------------------------------- group theory, done once

def _val(c: int, p: int) -> int:
    e = 0
    while c % p == 0:
        c //= p
        e += 1
    return e


def act_mask(m: int, perm) -> int:
    out, i = 0, 0
    while m:
        if m & 1:
            out |= 1 << perm[i]
        m >>= 1
        i += 1
    return out


def trace_on(basis, perm) -> int:
    """Trace over F_2 of B -> perm(B) on the span of the given independent masks."""
    sp = Span(basis)
    assert sp.dim == len(basis)
    t = 0
    for i, b in enumerate(basis):
        combo = sp.solve(act_mask(b, perm))
        assert combo is not None, "the subspace is not invariant"
        t ^= (combo >> i) & 1
    return t


@lru_cache(maxsize=None)
def g0_basis():
    return tuple(golay.even_subcode(m23.steiner()).basis())


def ordered_cycles(g):
    """Cycles (c_0, g(c_0), g^2(c_0), ...) grouped by length."""
    seen, out = set(), {}
    for i in range(23):
        if i in seen:
            continue
        c, j = [], i
        while j not in seen:
            seen.add(j)
            c.append(j)
            j = g[j]
        out.setdefault(len(c), []).append(c)
    return out


@lru_cache(maxsize=None)
def split_class(name: str):
    """A representative g of one of the two classes, the traces of g and g^-1 on G_0, and all
    Steiner systems invariant under g, each with the flag 'A' (g acts on it as an element of
    the class of the representative) or 'B' (as an element of the inverse class)."""
    g = m23.class_representatives()[name]
    cyc = ordered_cycles(g)
    # iota conjugates g^-1 to g: reverse every cycle
    iota = list(range(23))
    for cs in cyc.values():
        for c in cs:
            for j, pt in enumerate(c):
                iota[pt] = c[-j % len(c)]
    std = m23.steiner()
    start = {"A": std, "B": golay.transport(std, iota)}
    # the centraliser of g in S_23
    per_length = []
    for length, cs in sorted(cyc.items()):
        opts = []
        for perm in itertools.permutations(range(len(cs))):
            for shifts in itertools.product(range(length), repeat=len(cs)):
                opts.append([(cs[a], cs[perm[a]], shifts[a]) for a in range(len(cs))])
        per_length.append(opts)
    systems = {}
    for choice in itertools.product(*per_length):
        c = [0] * 23
        for part in choice:
            for src, dst, s in part:
                for j, pt in enumerate(src):
                    c[pt] = dst[(j + s) % len(dst)]
        for flag, base in start.items():
            systems.setdefault(golay.transport(base, c), flag)
    out = [(tuple(tuple(sorted(b)) for b in sorted(s, key=sorted)), flag) for s, flag in systems.items()]
    out.sort()
    basis = g0_basis()
    return g, trace_on(basis, g), trace_on(basis, inv(g)), out


# ---------------------------------------------------------------- the family

@lru_cache(maxsize=None)
def family():
    """(F, numerator of n, denominator of n, c23): the plane model and the rational function J_5."""
    F = data.F()
    j5 = json.loads((ROOT / "data" / "J5_family.json").read_text())
    c23 = [int(c) for c in j5["c23"]]
    assert c23 == [F[i][23] for i in range(5)]
    return F, [int(c) for c in j5["n_numerator"]], int(j5.get("n_denominator", 1)), c23


def j5_value(t0: Fraction) -> Fraction:
    _, n_num, n_den, c23 = family()
    n = sum(Fraction(c) * t0**i for i, c in enumerate(n_num)) / n_den
    return n / sum(Fraction(c) * t0**i for i, c in enumerate(c23))


def fibre_polynomial(p: int, x):
    """Integer coefficients (ascending) of a multiple of F(t0, V), t0 a lift of x in P^1(F_p)."""
    F = family()[0]
    if x == "inf":
        return [sum(F[i][j] * p ** (4 - i) for i in range(5)) for j in range(24)], Fraction(1, p)
    return [sum(F[i][j] * x**i for i in range(5)) for j in range(24)], Fraction(x)


# ---------------------------------------------------------------- p-adic roots

GP = r"""
default(parisize, 400000000);
{
my(p = %(p)d, N = %(N)d, g = Pol(%(g)s), T, r, K, done = 0);
foreach(%(ks)s, k,
  if(!done,
    T = if(k == 1, 't, lift(ffinit(p, k, 't)));
    r = if(k == 1, polrootspadic(g, p, N), polrootspadic(g, [T, p], N));
    if(#r == 23, done = 1; K = k)));
if(!done, print("FAIL"); quit);
print("K ", K); print("T ", Vecrev(T));
for(i = 1, 23,
  my(z = Pol(if(type(r[i]) == "t_POLMOD", lift(r[i]), r[i]), 't), pr = N, cs = vector(K));
  for(j = 0, K - 1,
    my(c = polcoef(z, j));
    if(type(c) == "t_PADIC", pr = min(pr, padicprec(c, p)); cs[j + 1] = lift(c), cs[j + 1] = c));
  print("R ", pr, " ", cs));
}
quit
"""


def padic_roots(g, p: int, ks, N: int = PRECISION):
    """The 23 roots of the integer polynomial g (ascending coefficients, leading coefficient
    prime to p) in the unramified extension of degree k of Q_p, k the first entry of ks that
    works.  Returns (k, T, roots as coefficient lists, absolute precision)."""
    prog = GP % {"p": p, "N": N, "g": list(reversed(g)), "ks": list(ks)}
    res = subprocess.run(["gp", "-q"], input=prog, capture_output=True, text=True, timeout=1800)
    lines = res.stdout.split("\n")
    if not lines or lines[0].startswith("FAIL") or res.returncode != 0:
        raise RuntimeError(f"PARI found no 23 roots (p = {p}, degrees {ks}): {res.stdout[:200]} {res.stderr[:200]}")
    K = T = None
    roots, precs = [], []
    for line in lines:
        if line.startswith("K "):
            K = int(line[2:])
        elif line.startswith("T "):
            T = json.loads(line[2:])
        elif line.startswith("R "):
            _, pr, rest = line.split(" ", 2)
            precs.append(int(pr))
            roots.append(json.loads(rest))
    assert len(roots) == 23 and K is not None
    return K, T, roots, min(precs)


def moebius(f, m: int):
    """Ascending coefficients of U^23 f(m + 1/U): the roots are u = 1/(v - m)."""
    shifted = [0] * 24                       # f(V + m)
    for j, c in enumerate(f):
        # (V + m)^j
        b = 1
        for i in range(j + 1):
            shifted[i] += c * b * m ** (j - i)
            b = b * (j - i) // (i + 1)
    return shifted[::-1]


class Fibre:
    """The 23 roots of F(t0, V), scaled by p^E, in (Z/p^M)[t]/(T), with the Frobenius permutation."""

    def __init__(self, p, f, ks, mob, m, N: int = PRECISION):
        g = moebius(f, m) if mob else f
        K, T, roots, prec = padic_roots(g, p, ks, N)
        self.p, self.k = p, K
        E = 0
        if mob:
            # v = m + 1/u; a root u = p^e u' with u' a unit gives a pole of order e
            ctx0 = fmpz_mod_poly_ctx(fmpz_mod_ctx(p**prec))
            ctx1 = fmpz_mod_poly_ctx(fmpz_mod_ctx(p))
            T0, T1 = ctx0(T), ctx1(T)
            parts = []
            for r in roots:
                assert any(r), "a root is zero to the working precision"
                e = min(_val(c, p) for c in r if c)
                u = ctx0([c // p**e for c in r])
                x = ctx0([int(c) for c in ctx1([int(c) for c in u.coeffs()]).inverse_mod(T1).coeffs()])
                for _ in range(prec.bit_length() + 1):                      # Newton for 1/u'
                    x = x.mul_mod(ctx0([2]) - u.mul_mod(x, T0), T0) if K > 1 else x * (ctx0([2]) - u * x)
                parts.append((e, x))
            E = max(e for e, _ in parts)
            prec -= 2 * E                                                    # u' is known to p^(prec - e)
            roots = [[int(c) for c in (ctx0([m * p**E]) + ctx0([p ** (E - e)]) * x).coeffs()] for e, x in parts]
        self.E = E
        self.M = M = prec - 2
        assert M >= 8, "too little precision"
        self.ctx = ctx = fmpz_mod_poly_ctx(fmpz_mod_ctx(p**M))
        self.T = ctx(T)
        self.roots = [ctx(r) for r in roots]
        # the scaled roots are roots of p^(23 E) f(W / p^E)
        for r in self.roots:
            acc = ctx([0])
            for j in range(23, -1, -1):
                acc = self.mul(acc, r) + ctx([f[j] * p ** (E * (23 - j))])
            assert acc.is_zero(), "a root returned by PARI does not satisfy the equation"
        if K == 1:
            self.sigma = tuple(range(23))
        else:
            y = arith.frobenius_lift(T, p, M).roots[1]            # sigma(t)
            where = {tuple(int(c) for c in r.coeffs()): i for i, r in enumerate(self.roots)}
            assert len(where) == 23, "roots are not distinct to the working precision"
            self.sigma = tuple(where[tuple(int(c) for c in r.compose_mod(y, self.T).coeffs())]
                               for r in self.roots)
        self.type = tuple(sorted(len(c) for c in cycles_of(self.sigma)))

    def mul(self, a, b):
        return a.mul_mod(b, self.T) if self.k > 1 else a * b

    def const(self, a) -> int:
        if a.degree() > 0:
            return None
        return int(a.constant_coefficient()) if a.degree() == 0 else 0

    def e5(self, vals, system):
        total = self.ctx([0])
        for block in system:
            e = [self.ctx([1])] + [self.ctx([0])] * 5
            for i in block:
                for j in range(5, 0, -1):
                    e[j] = e[j] + self.mul(e[j - 1], vals[i])
            total = total + e[5]
        return total

    def t5(self, vals, system):
        total = self.ctx([0])
        for block in system:
            s = vals[block[0]]
            for i in block[1:]:
                s = s + vals[i]
            s2 = self.mul(s, s)
            total = total + self.mul(self.mul(s2, s2), s)
        return total

    def label(self, name: str, target: Fraction):
        """Find the Steiner system on the roots; return (flag, number of candidates, digits by
        which the best wrong candidate agrees with the target)."""
        g, _, _, systems = split_class(name)
        # pi0 : standard points -> root indices, with pi0 g pi0^-1 = sigma
        cg, cs = ordered_cycles(g), ordered_cycles(self.sigma)
        vals = [None] * 23
        for length in cg:
            for a, b in zip(cg[length], cs[length]):
                for pt, r in zip(a, b):
                    vals[pt] = self.roots[r]
        p, M = self.p, self.M
        mod = p**M
        tgt = target * p ** (5 * self.E)
        assert tgt.denominator % p, "the target value is not p-integral"
        tgt = tgt.numerator * pow(tgt.denominator, -1, mod) % mod
        ref = systems[0][0]
        sym = self.t5(vals, ref) - self.ctx([120]) * self.e5(vals, ref)     # the same for every system
        sym = self.const(sym)
        assert sym is not None
        want = (sym + 120 * tgt) % mod
        hits, near = [], 0
        for system, flag in systems:
            v = self.const(self.t5(vals, system))
            assert v is not None, "T5 of an invariant system is not Frobenius-invariant"
            d = (v - want) % mod
            if d == 0:
                hits.append(flag)
            else:
                e = 0
                while d % p == 0:
                    d //= p
                    e += 1
                near = max(near, e)
        if len(hits) != 1:
            raise RuntimeError(f"{len(hits)} candidates match J5 (p = {p}, class {name})")
        return hits[0], len(systems), near


# ---------------------------------------------------------------- one prime

def local_term(p: int, x):
    """(class label, trace of geometric Frobenius on the stalk of j_* G_0 at x, note)."""
    f, t0 = fibre_polynomial(p, x)
    fp = nmod_poly([c % p for c in f], p)
    if fp.degree() < 0:
        raise RuntimeError(f"the plane model degenerates at p = {p}")
    fac = fp.factor()[1] if fp.degree() > 0 else []
    regular = fp.degree() == 23 and all(e == 1 for _, e in fac)
    if regular:
        typ = tuple(sorted(g.degree() for g, _ in fac))
        if typ in PLAIN:
            return PLAIN_NAME[typ], PLAIN[typ], ""
        if typ not in SPLIT:
            raise RuntimeError(f"cycle type {typ} is not a cycle type of M23 (p = {p}, x = {x})")
    pole = fp.degree() < 23
    m = 0
    if pole:
        m = next((a for a in range(p) if int(fp(a)) != 0), None)
        if m is None:
            raise RuntimeError(f"no F_p-point off the fibre to move the pole (p = {p}, x = {x})")
        # degrees for the transformed polynomial: the factors of f mod p and one point at infinity
    k0 = lcm(*[g.degree() for g, _ in fac]) if fac else 1
    ks = [k0] if regular else [k0, 2 * k0, 3 * k0, 4 * k0, 6 * k0]
    fib = Fibre(p, f, ks, pole, m)
    typ = fib.type
    note = "" if regular else ("pole" if pole and all(e == 1 for _, e in fac) else "node" if not pole else "pole+node")
    if typ in PLAIN:
        return PLAIN_NAME[typ], PLAIN[typ], note
    if typ not in SPLIT:
        raise RuntimeError(f"cycle type {typ} is not a cycle type of M23 (p = {p}, x = {x})")
    name = SPLIT[typ]
    flag, ncand, near = fib.label(name, j5_value(t0))
    _, tr_g, tr_ginv, _ = split_class(name)
    # 'A': sigma acts on the true system as g; the geometric Frobenius is B -> sigma^-1(B)
    tau = tr_ginv if flag == "A" else tr_g
    return f"{name[:-2]}[{tau}]", tau, note + f" {ncand} candidates, best wrong one agrees to p^{near}, M = {fib.M}"


@lru_cache(maxsize=None)
def fibre_at_zero():
    f0 = fmpz_poly([family()[0][0][j] for j in range(24)])
    facs = f0.factor()[1]
    (A, ea), = [(g, e) for g, e in facs if e == 1]
    (B, eb), = [(g, e) for g, e in facs if e == 2]
    assert A.degree() == 7 and B.degree() == 8
    return [int(c) for c in A.coeffs()], [int(c) for c in B.coeffs()]


def term_at_zero(p: int):
    A, _ = fibre_at_zero()
    ap = nmod_poly([c % p for c in A], p)
    fac = ap.factor()[1]
    if any(e > 1 for _, e in fac) or ap.degree() < 6:
        raise RuntimeError(f"the seven unramified points above 0 are not separated by V mod {p}")
    typ = sorted([g.degree() for g, _ in fac] + [1] * (7 - ap.degree()))
    return typ, 0 if typ == [7] else 1


def parse_poly_f2(s: str):
    """'x^4+x^3+1' -> ascending coefficients mod 2."""
    cs = [0] * 5
    for term in s.replace(" ", "").split("+"):
        if term == "1":
            cs[0] ^= 1
        elif term == "x":
            cs[1] ^= 1
        else:
            cs[int(term.split("^")[1])] ^= 1
    return cs


def poly_str(cs):
    terms = [("1" if i == 0 else "x" if i == 1 else f"x^{i}") for i in range(len(cs) - 1, -1, -1) if cs[i]]
    return "+".join(terms)


def prime_report(p: int) -> dict:
    counts, total, notes = Counter(), 0, []
    points = list(range(p)) + ["inf"]
    for x in points:
        if x == 0:
            typ, tau = term_at_zero(p)
            counts["branch 0: " + " ".join(map(str, typ))] += 1
            total ^= tau
            continue
        if x != "inf" and (x * x + 23) % p == 0:
            counts["branch +-sqrt(-23)"] += 1
            continue
        name, tau, note = local_term(p, x)
        counts[name] += 1
        total ^= tau
        if note and not note.startswith(" "):
            notes.append(f"x = {x}: {name}, {note.strip()}")
    return {"p": p, "trace_of_inverse_Frobenius_on_W": total, "fibres": dict(sorted(counts.items())),
            "irregular_fibres": notes}


def main():
    table = {r["p"]: r for r in json.loads((ROOT / "data" / "rustmath_wpf_tables.json").read_text())["X"]}
    primes = [int(a) for a in sys.argv[1:]] or [p for p in table if p not in (23, 131)]
    for name in SPLIT.values():
        split_class(name)                              # warm the cache before forking
    with Pool(4) as pool:
        reports = pool.map(prime_report, primes, chunksize=1)
    out = []
    for rep in reports:
        p, s = rep["p"], rep["trace_of_inverse_Frobenius_on_W"]
        row = table.get(p)
        if row:
            q = parse_poly_f2(row["Q"])
            a, c = q[3], q[1]
            rep["Q_from_point_counts"] = row["Q"]
            if a == c:
                rep["kind"] = "check"
                rep["agrees"] = (s == c)
                rep["charpoly_of_Frobenius_on_W"] = poly_str(q)
            else:
                rep["kind"] = "decides"
                chi = q if c == s else q[::-1]
                rep["charpoly_of_Frobenius_on_W"] = poly_str(chi)
        out.append(rep)
        print(p, rep.get("kind"), rep.get("agrees", ""), "Tr =", s, rep.get("charpoly_of_Frobenius_on_W"),
              rep["fibres"], rep["irregular_fibres"], flush=True)
    if not sys.argv[1:]:
        (ROOT / "data" / "golay_trace_formula.json").write_text(json.dumps(
            {"description": "Trace formula for the Golay local system: for each prime the sum over "
                            "P^1(F_p) of the local traces on j_* G_0, equal to the coefficient of x in "
                            "the characteristic polynomial of the arithmetic Frobenius on W. "
                            "kind = check: the two candidates from the point counts have the same "
                            "coefficient; kind = decides: the formula selects one of them.",
             "primes": out}, indent=1) + "\n")
    bad = [r["p"] for r in out if r.get("kind") == "check" and not r["agrees"]]
    print("failed checks:", bad)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
