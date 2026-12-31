"""Checks of data/trace_formula_motives.json (seconds; no GAP, PARI or external data).
Run: python3 -m pytest -q"""
import json
from fractions import Fraction
from pathlib import Path

from m23golay import ldata

ROOT = Path(__file__).resolve().parent.parent
T = json.loads((ROOT / "data" / "trace_formula_motives.json").read_text())
L = ldata.load()
NAMES = L["classes"]["names"]
CHARS = L["characters"]
DEG = [c["degree"] for c in CHARS]
I22 = DEG.index(22)
ROOTS = [next((q[2] for q in c["values"] if q[1]), 1) for c in CHARS]


def pair(q):
    """[a, b, r, d] as the pair (a/d, b/d)."""
    return Fraction(q[0], q[3]), Fraction(q[1], q[3])


def value(i, cls):
    return pair(CHARS[i]["values"][NAMES.index(cls)])


def conjugate(i: int) -> int:
    vals = [ldata.value(q).conjugate() for q in CHARS[i]["values"]]
    return next(j for j, c in enumerate(CHARS)
                if all(abs(ldata.value(q) - v) < 1e-9 for q, v in zip(c["values"], vals)))


def test_ranks():
    """chi(1) - dim V^{g1} - 2 dim V^{g2}; even for the rational characters."""
    assert T["degrees"] == DEG
    assert T["ranks"][1:] == [8, 22, 22, 84, 90, 90, 90, 98, 326, 326, 372, 372, 416, 416, 414, 832]
    assert all(T["ranks"][i] % 2 == 0 for i in range(1, 17) if ROOTS[i] == 1)


def test_sum_of_local_terms():
    """a_p is minus the sum of the stored local terms, for every character."""
    zero = {(tuple(z["points"]), tuple(z["pairs"]), z["orientation"]): z["trace"] for z in T["term_at_zero"]}
    by_res = T["frobenius_at_branch_points_by_p_mod_23"]
    for row in T["primes"]:
        p = row["p"]
        assert len(row["classes"]) == sum(row["census"].values())
        assert len(row["classes"]) == p + 1 - 1 - (2 if row["branch_points_rational"] else 0)
        z = row["zero"]
        zterm = zero[(tuple(z["points"]), tuple(z["pairs"]), z["orientation"])]
        for i in range(1, 17):
            a = b = Fraction(0)
            for cls in row["classes"].values():
                u, v = value(i, cls)
                a, b = a + u, b + v
            u, v = pair(zterm[i])
            a, b = a + u, b + v
            if row["branch_points_rational"]:
                cls = by_res[str(p % 23)]
                assert cls == row["frobenius_at_branch_points"]
                if cls == "1A":                       # Frobenius in the inertia group: dim V^{g2}
                    u = (DEG[i] + 11 * (value(i, "23A")[0] + value(i, "23B")[0])) / 23
                    v = 11 * (value(i, "23A")[1] + value(i, "23B")[1]) / 23
                else:
                    u, v = value(i, cls)
                a, b = a + 2 * u, b + 2 * v
            assert (-a, -b) == pair(row["a_p"][i]), (p, i)


def test_points_of_X():
    """The character of degree 22 counts the points of X."""
    certified = {r["p"]: r["counts"][0] for r in json.loads((ROOT / "data" / "zeta_X.json").read_text())}
    table = {r["p"]: r["counts"][0]
             for r in json.loads((ROOT / "data" / "rustmath_wpf_tables.json").read_text())["X"]
             if r.get("counts")}
    seen = 0
    for row in T["primes"]:
        p = row["p"]
        a, b = pair(row["a_p"][I22])
        assert b == 0 and row["points_check"] is True
        for counts in (certified, table):
            if p in counts:
                assert p + 1 - a == counts[p]
                seen += 1
    assert seen >= 40


def test_weil_bound_and_conjugates():
    for row in T["primes"]:
        p = row["p"]
        for i in range(1, 17):
            a, b = pair(row["a_p"][i])
            z = complex(a) + complex(b) * complex(ROOTS[i]) ** 0.5
            assert abs(z) <= T["ranks"][i] * p**0.5
            c, d = pair(row["a_p"][conjugate(i)])
            assert (c, d) == (a, -b)


def test_specializations():
    """The fibres over t = 2 and t = -3703/947 have the Frobenius classes of f1 and f2."""
    count = split = 0
    for row in T["primes"]:
        for name, (x, here, known) in row.get("specializations", {}).items():
            assert here == known == L["fields"][name]["frobenius"][str(row["p"])]
            count += 1
            split += here[-1] == "B" or here[:-1] in ("7", "11", "14", "15", "23")
    assert count >= 50 and split >= 30


def test_branch_points():
    """Fibres next to a branch point: Frobenius in the coset of the Frobenius at the branch
    point modulo inertia."""
    oriented, elevens = set(), set()
    for row in T["primes"]:
        for what, seen, allowed in row["branch_checks"]:
            assert seen in allowed, (row["p"], what)
            if what.startswith("t = sqrt"):
                elevens.add(seen)
            elif row["zero"]["orientation"]:
                oriented.add((row["zero"]["orientation"], seen[-1]))
    assert elevens == {"11A", "11B"}
    for p, eps, seen, allowed in T["fano"]["orientation_tests"]:
        assert seen in allowed and eps in (1, -1)
        oriented.add((eps, seen[-1]))
    # each orientation of the Fano plane goes with one letter, and both occur
    assert oriented == {(1, "A"), (-1, "B")}
