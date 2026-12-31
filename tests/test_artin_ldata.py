"""Checks of data/artin_ldata.json (seconds; no GAP or PARI).  Run: python3 -m pytest -q"""
import json
from collections import Counter
from pathlib import Path

import pytest

from m23golay import ldata

ROOT = Path(__file__).resolve().parent.parent
D = ldata.load()
NAMES = D["classes"]["names"]
CHARS = D["characters"]
DEG = [c["degree"] for c in CHARS]
I22, I230 = DEG.index(22), DEG.index(230)
ENTROPY = json.loads((ROOT / "data" / "artin_entropy.json").read_text())["fields"]
RES = json.loads((ROOT / "data" / "golay_resolvents.json").read_text())


def conjugate(i: int) -> int:
    """The index of the complex conjugate character."""
    vals = [ldata.value(q).conjugate() for q in CHARS[i]["values"]]
    hits = [j for j, c in enumerate(CHARS)
            if all(abs(ldata.value(q) - v) < 1e-9 for q, v in zip(c["values"], vals))]
    assert len(hits) == 1
    return hits[0]


def test_table():
    assert sorted(DEG) == [1, 22, 45, 45, 230, 231, 231, 231, 253, 770, 770, 896, 896, 990, 990, 1035, 2024]
    assert sum(d * d for d in DEG) == D["classes"]["centralizers"][0] == 10_200_960
    # seven orthogonal characters, five complex pairs
    assert [c["indicator"] for c in CHARS].count(1) == 7
    assert sum(1 for i in range(17) if conjugate(i) != i) == 10


def test_eigenvalues_match_values():
    """The eigenvalue lists have the trace of the table; this fixes their orientation."""
    for c in CHARS:
        for q, m, n in zip(c["values"], c["eigenvalues"], D["classes"]["orders"]):
            assert len(m) == n and sum(m) == c["degree"]
            assert abs(ldata.power_traces(m, 1)[0] - ldata.value(q)) < 1e-8


def test_permutation_character():
    """1 + chi_22 is the character on the 23 points: a cycle of length l contributes the l-th
    roots of unity."""
    for j, (typ, n) in enumerate(zip(D["classes"]["cycle_types"], D["classes"]["orders"])):
        want = [0] * n
        for length in typ:
            for k in range(1, n + 1):
                if k * length % n == 0:
                    want[k - 1] += 1
        got = [a + b for a, b in zip(CHARS[0]["eigenvalues"][j], CHARS[I22]["eigenvalues"][j])]
        assert got == want


@pytest.mark.parametrize("name", ["f1", "f2"])
def test_local_data(name):
    F = D["fields"][name]
    assert F["real_roots"] == 7
    for (a, b), c in zip(F["gamma_factor"], CHARS):
        assert a + b == c["degree"] and a - b == ldata.value(c["values"][NAMES.index("2A")]).real
    assert [r for r in F["root_number"]] == [1 if c["indicator"] == 1 else None for c in CHARS]
    assert set(F["ramified"]) == {p for p, w in ENTROPY[name].items() if w.get("ramified")}
    for p, R in F["ramified"].items():
        w = ENTROPY[name][p]
        fexp, dims = R["conductor_exponent"], R["dim_inertia_invariants"]
        assert all(isinstance(x, int) and x >= 0 for x in fexp) and fexp[0] == 0
        # chi_22 has the conductor of the stem field
        assert fexp[I22] == w["v_p_disc_stem"]
        assert (R["wild_order"] == 1) == (R["break"] == 0)
        for i, (cands, dim) in enumerate(zip(R["frobenius_eigenvalues"], dims)):
            assert all(len(m) == R["residue_degree"] and sum(m) == dim for m in cands)
            # conjugate characters: equal conductors, conjugate Euler factors
            j = conjugate(i)
            assert fexp[j] == fexp[i] and dims[j] == dims[i]
            assert {tuple(m[-2::-1] + m[-1:]) for m in cands} == {tuple(m) for m in R["frobenius_eigenvalues"][j]}
        # primes of the stem field and of the two fields of degree 253: residue degree one
        ones = lambda ef: sum(1 for e, f in ef if f == 1)
        tr = lambda i: ldata.power_traces(R["frobenius_eigenvalues"][i][0], 1)[0]
        assert abs(1 + tr(I22) - ones(w["stem_ef"])) < 1e-9
        for key in ("ef_duads", "ef_heptads"):
            assert abs(1 + tr(I22) + tr(I230) - ones(w[key])) < 1e-9
            assert sum(f for e, f in w[key]) == dims[0] + dims[I22] + dims[I230]
    # the only undetermined factors: the two characters of degree 990, for f2 at 7
    open_ = {(p, CHARS[i]["degree"]) for p, R in F["ramified"].items()
             for i, ok in enumerate(R["determined"]) if not ok}
    assert open_ == ({("7", 990)} if name == "f2" else set())


@pytest.mark.parametrize("name", ["f1", "f2"])
def test_frobenius_classes(name):
    flint = pytest.importorskip("flint")
    F = D["fields"][name]
    f = RES[name]["f"]
    types = dict(zip(NAMES, map(tuple, D["classes"]["cycle_types"])))
    for p, cls in F["frobenius"].items():
        fac = flint.nmod_poly([c % int(p) for c in f], int(p)).factor()[1]
        if all(e == 1 for _, e in fac):
            assert tuple(sorted(g.degree() for g, _ in fac)) == types[cls]
        else:
            assert F["labelling"][p]["squarefree_mod_p"] is False
    assert sum(F["class_counts"].values()) == len(F["frobenius"])
    assert Counter(F["frobenius"].values()) == Counter({k: v for k, v in F["class_counts"].items() if v})
    # every decision between two classes was unique, with a wide margin
    for w in F["labelling"].values():
        if "candidates" in w:
            assert w["best_wrong_agreement"] + 10 <= w["precision"]
    # 23A / 23B against the independent signs of data/frobenius_signs.json
    signs = json.loads((ROOT / "data" / "frobenius_signs.json").read_text())[name]
    common = [p for p in signs if p in F["frobenius"]]
    assert len(common) >= 10
    for p in common:
        assert F["frobenius"][p] == ("23A" if signs[p] == F["sign_of_23A_in_frobenius_signs"] else "23B")


@pytest.mark.parametrize("name", ["f1", "f2"])
def test_dedekind_zeta(name):
    """zeta_K = zeta * L(chi_22): the coefficients of the product count ideals of the stem
    field.  At p and p^2, p unramified, the count is read off the factorization of f mod p."""
    flint = pytest.importorskip("flint")
    f = RES[name]["f"]
    N = 400
    a = ldata.dirichlet_coefficients(D, name, I22, N)
    assert all(abs(x.imag) < 1e-8 and abs(x.real - round(x.real)) < 1e-8 for x in a)
    a = [round(x.real) for x in a]
    for p, cls in D["fields"][name]["frobenius"].items():
        p = int(p)
        fac = flint.nmod_poly([c % p for c in f], p).factor()[1]
        if p * p > N or any(e != 1 for _, e in fac):
            continue
        c1 = sum(1 for g, _ in fac if g.degree() == 1)
        c2 = sum(1 for g, _ in fac if g.degree() == 2)
        assert 1 + a[p - 1] == c1
        assert 1 + a[p - 1] + a[p * p - 1] == c1 * (c1 + 1) // 2 + c2


def test_conjugate_characters_have_conjugate_series():
    i = DEG.index(45)
    j = conjugate(i)
    a = ldata.dirichlet_coefficients(D, "f1", i, 200)
    b = ldata.dirichlet_coefficients(D, "f1", j, 200)
    assert all(abs(x - y.conjugate()) < 1e-7 for x, y in zip(a, b))
    assert any(abs(x.imag) > 0.1 for x in a)
