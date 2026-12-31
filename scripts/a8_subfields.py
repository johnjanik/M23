#!/usr/bin/env python3
"""The octic of data/a8_field.json: its Galois group and its two subfields of degree 15.

Everything here is a statement about the polynomials f_8 and f_15 of data/a8_field.json, and is
independent of the p-adic computation that produced them.

  1. Galois group.  The discriminant of f_8 is a square.  The factorization types modulo small
     primes include 1 7 and 3 5, so f_8 is irreducible, and 1 7 and 1^3 5: a transitive group of
     degree 8 with a 7-cycle is 2-transitive, and a primitive group of degree 8 with a 5-cycle
     contains A_8 (Jordan; Wielandt, Finite permutation groups, Theorem 13.9).  So the group
     is A_8.

  2. Subfields of degree 15.  A_8 = GL_4(F_2) has two classes of subgroups of index 15, the
     stabilizers of the points and of the hyperplanes of PG(3, 2).  On the eight letters they
     are the stabilizers of the 30 Steiner systems S(3, 4, 8), which form two orbits of 15.
     With the roots x_1 .. x_8 of f_8 and

         theta_T = sum over the blocks B of T of prod_{i in B} x_i,

     the polynomial prod_T (y - theta_T) of degree 30 has integer coefficients.  It is computed
     from complex roots to 600 digits and is the product of two irreducible factors of degree
     15.  One of them defines the field of f_15 (PARI, nfisisom); the other is new.  So f_8 and
     f_15 have the same splitting field, and the second factor gives the other subfield of
     degree 15: the field of a nonzero vector of W, when f_15 is the field of a nonzero vector
     of the dual of W.

  3. Local data.  Discriminants, signatures and the decomposition of 2, 3 and 23 in the three
     fields.  The two fields of degree 15 are arithmetically equivalent (their zeta functions
     agree to 2000 terms here) and not isomorphic (3 splits differently).

Writes data/a8_subfields.json.  Needs gp on PATH.  A few seconds.

Usage:  a8_subfields.py
"""
from __future__ import annotations

import itertools
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RAMIFIED = (2, 3, 23)
SMALL_PRIMES = [p for p in range(5, 132) if all(p % q for q in range(2, p)) and p != 23]


def steiner_systems():
    """The 30 Steiner systems S(3, 4, 8) on the letters 1 .. 8, each a sorted list of 14 blocks."""
    base = frozenset(b for b in itertools.combinations(range(8), 4) if b[0] ^ b[1] ^ b[2] ^ b[3] == 0)
    assert len(base) == 14                       # the planes of the affine space F_2^3
    gens = [(1, 0, 2, 3, 4, 5, 6, 7), (1, 2, 3, 4, 5, 6, 7, 0)]            # generators of S_8
    found, frontier = {base}, [base]
    while frontier:
        s = frontier.pop()
        for g in gens:
            t = frozenset(tuple(sorted(g[i] for i in b)) for b in s)
            if t not in found:
                found.add(t)
                frontier.append(t)
    assert len(found) == 30
    return sorted(sorted([i + 1 for i in b] for b in s) for s in found)


def pol(coeffs) -> str:
    return " + ".join(f"({c})*x^{i}" for i, c in enumerate(coeffs))


def gp(program: str) -> list[str]:
    r = subprocess.run(["gp", "-q"], input="default(parisizemax, 4000000000);\n" + program + "\nquit;\n",
                       capture_output=True, text=True, timeout=3600)
    text = r.stdout + r.stderr
    errors = [ln for ln in text.splitlines() if "***" in ln and "Warning" not in ln]
    if errors:
        raise RuntimeError("PARI: " + " ".join(errors[:3]))
    return [ln for ln in r.stdout.splitlines() if ln.strip() and "***" not in ln]


def main():
    field = json.loads((ROOT / "data" / "a8_field.json").read_text())
    f8, f15 = field["octic"]["polynomial"], field["degree_15"]["polynomial"]
    systems = steiner_systems()
    sqs = json.dumps(systems).replace(" ", "")
    lines = gp(f"""
default(realprecision, 600);
f8 = {pol(f8)}; f15 = {pol(f15)};
J(v) = Str("[", strjoin(apply(t -> Str(t), v), ","), "]");
D(g) = my(F = factor(g)); J(vector(#F~, i, J([F[i, 1], F[i, 2]])));
dec(n, p) = J(apply(q -> J([q.e, q.f]), idealprimedec(n, p)));
typ(g, p) = my(F = factormod(g, p, 1)); J(vecsort(concat(vector(#F~, i, vector(F[i, 2], j, F[i, 1])))));
info(g) = my(n = nfinit(g)); print(D(abs(n.disc))); print(J(n.sign)); print(J(apply(p -> dec(n, p), {list(RAMIFIED)})));
print(D(abs(poldisc(f8)))); print(issquare(poldisc(f8)));
print(J(apply(p -> typ(f8, p), {SMALL_PRIMES})));
sqs = {sqs};
r = polroots(f8);
th = vector(30, j, sum(k = 1, 14, prod(i = 1, 4, r[sqs[j][k][i]])));
R = prod(j = 1, 30, 'y - th[j]);
print(precision(vecmax(apply(c -> abs(c - round(real(c))), Vec(R))), 9) < 1e-300);
R = subst(round(real(R)), 'y, x);
F = factor(R);
print(J(apply(poldegree, F[, 1]~)), " ", J(F[, 2]~));
iso = apply(g -> nfisisom(f15, g) != 0, F[, 1]~);
print(J(iso));
other = polredbest(F[if(iso[1], 2, 1), 1]);
print(J(Vecrev(other)));
print(nfisisom(f15, other) != 0);
info(f8); info(f15); info(other);
print(J(apply(p -> typ(other, p), {SMALL_PRIMES})));
print(dirzetak(nfinit(f15), 2000) == dirzetak(nfinit(other), 2000));
""")
    it = iter(lines)
    nxt = lambda: json.loads(next(it))
    disc_pol = {str(p): e for p, e in nxt()}
    square = next(it).strip() == "1"
    types8 = dict(zip(SMALL_PRIMES, nxt()))
    integral = next(it).strip() == "1"
    degs, exps = (json.loads(t) for t in next(it).split(" "))
    iso = nxt()
    g15 = nxt()
    other_iso = next(it).strip() == "1"

    def info():
        disc = {str(p): e for p, e in nxt()}
        sign = nxt()
        return {"discriminant": disc, "signature": sign,
                "decomposition_e_f": {str(p): sorted(d) for p, d in zip(RAMIFIED, nxt())}}

    i8, i15, iother = info(), info(), info()
    types_other = dict(zip(SMALL_PRIMES, nxt()))
    zeta_equal = next(it).strip() == "1"

    # the group of f_8
    seven = next(p for p in SMALL_PRIMES if types8[p] == [1, 7])
    five = next(p for p in SMALL_PRIMES if types8[p] == [1, 1, 1, 5])
    three_five = next(p for p in SMALL_PRIMES if types8[p] == [3, 5])
    failures = []
    if not square:
        failures.append("the discriminant of the octic is not a square")
    if not integral or degs != [15, 15] or exps != [1, 1]:
        failures.append("the resolvent of degree 30 is not a product of two factors of degree 15")
    if sorted(iso) != [0, 1] or other_iso:
        failures.append("exactly one factor should define the field of f_15")
    if i15["discriminant"] != iother["discriminant"] or i15["signature"] != iother["signature"] or not zeta_equal:
        failures.append("the two fields of degree 15 are not arithmetically equivalent")
    f15_types = {int(p): t for p, t in field["degree_15"]["frobenius"].items()}
    if any(types_other[p] != f15_types[p] for p in f15_types):
        failures.append("the two fields of degree 15 have different factorization types")

    out = {
        "description": "Properties of the octic f_8 of data/a8_field.json that do not depend on "
                       "how it was found. Its Galois group is A_8: the discriminant is a square, "
                       "and the factorization types 1 7, 3 5 and 1^3 5 occur. The resolvent of "
                       "degree 30 attached to the 30 Steiner systems S(3,4,8) on the roots splits "
                       "into two factors of degree 15; one defines the field of f_15, the other "
                       "('other_degree_15', coefficients from the constant term) the second "
                       "subfield of degree 15 of the splitting field. decomposition_e_f lists "
                       "[e, f] for the primes above 2, 3 and 23.",
        "octic": {"polynomial": f8, "discriminant_of_the_polynomial": disc_pol, "discriminant_is_a_square": square,
                  "primes_with_types": {"1 7": seven, "3 5": three_five, "1^3 5": five},
                  "factorization_types": {str(p): t for p, t in types8.items()}, **i8},
        "steiner_systems": systems,
        "resolvent_of_degree_30": {"integral_to_1e-300": integral, "degrees": degs, "exponents": exps,
                                   "factor_isomorphic_to_f15": iso},
        "degree_15": {"polynomial": f15, **i15},
        "other_degree_15": {"polynomial": g15, "isomorphic_to_f15": other_iso, **iother,
                            "factorization_types": {str(p): t for p, t in types_other.items()}},
        "zeta_functions_agree_to_2000_terms": zeta_equal,
    }
    (ROOT / "data" / "a8_subfields.json").write_text(json.dumps(out, indent=1) + "\n")
    print("octic: disc of the polynomial", disc_pol, "square:", square, "types 1 7, 3 5, 1^3 5 at", seven, three_five, five)
    print("resolvent:", degs, exps, "isomorphic to f_15:", iso)
    print("other field of degree 15:", g15)
    for name, d in (("f_8", i8), ("f_15", i15), ("other", iother)):
        print(name, d)
    print("failures:", failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
