"""Checks of data/a8_field.json (instant; no msolve, GAP or PARI).  Run: python3 -m pytest -q"""
import json
from math import isqrt
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
D = json.loads((ROOT / "data" / "a8_field.json").read_text())
PRED = json.loads((ROOT / "data" / "a8_frobenius_predictions.json").read_text())
OCTIC = D["octic"]["polynomial"]
P15 = D["degree_15"]["polynomial"]


def norm(s):
    return sorted(int(t.split("^")[0]) for t in s.split() for _ in range(int(t.split("^")[1]) if "^" in t else 1))


def types(coeffs, p):
    flint = pytest.importorskip("flint")
    fac = flint.nmod_poly([c % p for c in coeffs], p).factor()[1]
    assert all(e == 1 for _, e in fac)
    return sorted(g.degree() for g, _ in fac)


def real_roots(coeffs) -> int:
    flint = pytest.importorskip("flint")
    seq = [flint.fmpq_poly(coeffs), flint.fmpq_poly(coeffs).derivative()]
    while seq[-1].degree() > 0:
        seq.append(-(seq[-2] % seq[-1]))
    changes = lambda s: sum(a != b for a, b in zip(s, s[1:]))
    lead = [1 if q[q.degree()] > 0 else -1 for q in seq]
    return changes([s * (-1) ** q.degree() for s, q in zip(lead, seq)]) - changes(lead)


def test_polynomials():
    assert OCTIC == [4480, 256, 576, -1088, 672, -128, 8, 0, 1]
    assert len(P15) == 16 and P15[-1] == 1 and len(D["degree_15"]["from_invariants"]) == 16
    assert D["octic"]["galois_group"] == '[20160, 1, 49, "A8"]'
    # two primes, the same polynomials, a wide margin in the rational reconstruction
    assert [r["p"] for r in D["runs"]] == [59, 71]
    for r in D["runs"]:
        assert 2 * r["bits_of_degree_15_coefficients"] + 1000 < r["bits_available"]
        assert r["bits_of_octic_coefficients"] + 1000 < r["bits_available"]


def test_ramification_and_signature():
    flint = pytest.importorskip("flint")
    for key, coeffs, real in (("octic", OCTIC, 0), ("degree_15", P15, 7)):
        disc = D[key]["discriminant"]
        assert set(disc) == {"2", "3", "23"}
        field = 1
        for p, e in disc.items():
            field *= int(p) ** e
        # the discriminant of the polynomial is the field discriminant times a square
        d = abs(int(flint.fmpz_poly(coeffs).discriminant()))
        assert d % field == 0 and isqrt(d // field) ** 2 == d // field
        assert D[key]["real_roots"] == real == real_roots(coeffs)
    assert D["octic"]["discriminant"] == {"2": 20, "3": 4, "23": 6}
    assert D["degree_15"]["discriminant"] == {"2": 28, "3": 4, "23": 14}


def test_frobenius_predictions():
    """Both polynomials have the predicted factorization types, and the pair of types belongs
    to one class of A_8."""
    pairs = {(tuple(norm(c["cycle_type_8"])), tuple(norm(c["cycle_type_15"]))) for c in PRED["classes"]}
    count = 0
    for p, row in PRED["primes"].items():
        if int(p) in (2, 3, 23):
            continue
        t8, t15 = types(OCTIC, int(p)), types(P15, int(p))
        assert t8 in [norm(t) for t in row["cycle_types_8"]], p
        assert t15 in [norm(t) for t in row["cycle_types_15"]], p
        assert (tuple(t8), tuple(t15)) in pairs
        assert D["octic"]["frobenius"][p] == t8 and D["degree_15"]["frobenius"][p] == t15
        count += 1
    assert count == 29 == D["predictions"]["primes"] == D["predictions"]["octic"] == D["predictions"]["degree_15"]


def test_invariant_polynomial_defines_the_same_field():
    """The polynomial of the traces and its reduction factor in the same way modulo primes."""
    from fractions import Fraction
    raw = [Fraction(n, d) for n, d in D["degree_15"]["from_invariants"]]
    den = 1
    for c in raw:
        den = den * c.denominator // __import__("math").gcd(den, c.denominator)
    ints = [int(c * den) for c in raw]
    flint = pytest.importorskip("flint")
    seen = 0
    for p in (101, 103, 107, 109, 113, 127, 131, 137):
        fp = flint.nmod_poly([c % p for c in ints], p)
        if den % p == 0 or fp.degree() < 15 or any(e > 1 for _, e in fp.factor()[1]):
            continue
        assert sorted(g.degree() for g, _ in fp.factor()[1]) == types(P15, p)
        seen += 1
    assert seen >= 5
