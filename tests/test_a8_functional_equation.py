"""Checks of data/a8_functional_equation.json (instant).  Run: python3 -m pytest -q"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
D = json.loads((ROOT / "data" / "a8_functional_equation.json").read_text())
FIELD = json.loads((ROOT / "data" / "a8_field.json").read_text())


def test_data_of_the_l_function():
    assert D["octic"] == FIELD["octic"]["polynomial"]
    assert D["conductor"] == 2**20 * 3**4 * 23**6
    assert sorted(D["gamma_shifts"]) == [0, 0, 0, 1, 1, 1, 1] and D["root_number"] == 1
    # 2 is totally ramified, 3 has one prime of degree 4, 23 two primes of degree 1
    loc = D["local_degrees_at_special_primes"]
    assert loc["2"] == [1] and loc["3"] == [4] and sorted(loc["23"]) == [1, 1]
    # the series must reach well past sqrt(N)
    assert D["bound"] ** 2 > 4 * D["conductor"]


def test_functional_equation():
    worst = max(r["relative_difference"] for r in D["tests"])
    assert len(D["tests"]) >= 2 and worst < 1e-5
    for r in D["tests"]:
        assert abs(r["theta_of_1_over_t"]) > 1
    # changing one ingredient destroys the identity
    assert all(c["relative_difference"] > 100 * worst for c in D["controls"])


def test_chebotarev():
    """The primes are distributed over the cycle types as the classes of A_8."""
    sizes = {"[1, 1, 1, 1, 1, 1, 1, 1]": 1, "[1, 1, 1, 1, 2, 2]": 210, "[2, 2, 2, 2]": 105,
             "[1, 1, 1, 1, 1, 3]": 112, "[1, 1, 3, 3]": 1120, "[4, 4]": 1260, "[1, 1, 2, 4]": 2520,
             "[1, 1, 1, 5]": 1344, "[1, 2, 2, 3]": 1680, "[2, 6]": 3360, "[1, 7]": 5760, "[3, 5]": 2688}
    assert sum(sizes.values()) == 20160
    total = sum(D["primes_by_cycle_type"].values())
    for typ, count in D["primes_by_cycle_type"].items():
        expected = total * sizes[typ] / 20160
        assert abs(count - expected) < 6 * expected**0.5 + 5, (typ, count, expected)
