"""Checks of data/tritangent_planes.json (instant; no msolve).  Run: python3 -m pytest -q"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ROWS = json.loads((ROOT / "data" / "tritangent_planes.json").read_text())["primes"]


def orbit_sum(cycle_type: str) -> int:
    total = 0
    for part in cycle_type.split():
        n, _, m = part.partition("^")
        total += int(n) * int(m or 1)
    return total


def test_planes_and_two_torsion():
    assert {r["p"] for r in ROWS} == {47, 59, 71, 73, 101}
    for r in ROWS:
        assert (r["sqrt_minus_23"] ** 2 + 23) % r["p"] == 0
        assert orbit_sum(r["frobenius_on_planes"]) == 120
        assert r["zeros_of_an_odd_quadratic_form"] is True
        # the model has the points of X and Frobenius on Jac[2] has the L-polynomial mod 2
        assert r["points"] == r["expected"]["points"]
        assert r["charpoly_on_Jac2"] == r["expected"]["P_mod_2"] and r["charpoly_check"] is True
        for lag in r["stable_lagrangians"]:
            assert orbit_sum(lag["on_15_sets_of_planes"]) == orbit_sum(lag["on_15_points"]) == 15
        assert r["candidates_for_W"] >= 1


def test_both_square_roots_agree():
    by_p = {}
    for r in ROWS:
        by_p.setdefault(r["p"], []).append(r)
    for p, (a, b) in by_p.items():
        for key in ("frobenius_on_planes", "charpoly_on_Jac2", "stable_lagrangians", "field_degree"):
            assert a[key] == b[key], (p, key)


def test_unique_stable_lagrangian():
    """At 59 and 71 Frobenius stabilizes one Lagrangian only: the Golay Lagrangian."""
    for r in ROWS:
        if r["p"] in (59, 71):
            assert len(r["stable_lagrangians"]) == 1
            assert r["stable_lagrangians"][0]["charpoly"] == r["expected"]["charpoly_on_W"]
