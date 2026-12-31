"""Reading data/artin_ldata.json: Euler factors and Dirichlet coefficients of the Artin
L-functions of the M23-fields of f1 and f2.

An Euler factor is stored through its eigenvalues: a list m of length n stands for

    prod_{k=1}^{n} (1 - z^k T)^{m[k-1]},        z = exp(2 pi i / n),

the reciprocal of the factor of L(s, chi) at p when T = p^-s.  At an unramified prime n is the
order of Frobenius and m is the list `eigenvalues` of the character at the class of Frobenius.
At a ramified prime n = |D/I| and m describes Frobenius on the inertia invariants.

The numbers returned here are floating point complex numbers.  The data file is exact.
"""
from __future__ import annotations

import cmath
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def load(path=None) -> dict:
    return json.loads(Path(path or ROOT / "data" / "artin_ldata.json").read_text())


def value(q) -> complex:
    """The character value (a + b sqrt(r)) / d stored as [a, b, r, d]."""
    a, b, r, d = q
    return (a + b * cmath.sqrt(r)) / d


def power_traces(m, count: int) -> list[complex]:
    """tr(F^r), r = 1 .. count, for an operator F with eigenvalue multiplicities m."""
    n = len(m)
    return [sum(mk * cmath.exp(2j * cmath.pi * ((k + 1) * r % n) / n) for k, mk in enumerate(m) if mk)
            for r in range(1, count + 1)]


def inverse_factor(m, count: int) -> list[complex]:
    """The coefficients c_0 .. c_count of 1 / prod (1 - z^k T)^{m_k}: c_j is the coefficient of
    the Dirichlet series at p^j."""
    tr = power_traces(m, count)
    c = [1 + 0j]
    for j in range(1, count + 1):
        c.append(sum(tr[r - 1] * c[j - r] for r in range(1, j + 1)) / j)
    return c


def eigenvalues_at(data: dict, field: str, chi: int, p: int):
    """The eigenvalue multiplicities of Frobenius at p for the character of index chi (0-based),
    on the inertia invariants if p ramifies.  Raises if p is beyond the bound of the file or if
    the factor is one of the undetermined ones."""
    F = data["fields"][field]
    ram = F["ramified"].get(str(p))
    if ram is not None:
        cands = ram["frobenius_eigenvalues"][chi]
        if len(cands) != 1:
            raise ValueError(f"the Euler factor of chi{chi + 1} at {p} is not determined for {field}")
        return cands[0]
    cls = F["frobenius"].get(str(p))
    if cls is None:
        raise ValueError(f"no Frobenius class at {p}: the file stops at {data['bound']}")
    return data["characters"][chi]["eigenvalues"][data["classes"]["names"].index(cls)]


def dirichlet_coefficients(data: dict, field: str, chi: int, count: int) -> list[complex]:
    """a_1 .. a_count of L(s, chi) = sum a_n n^-s; needs count <= the bound of the file."""
    a = [0j] * (count + 1)
    a[1] = 1 + 0j
    sieve = bytearray([1]) * (count + 1)
    for p in range(2, count + 1):
        if not sieve[p]:
            continue
        for q in range(p * p, count + 1, p):
            sieve[q] = 0
        k = 1
        while p ** (k + 1) <= count:
            k += 1
        c = inverse_factor(eigenvalues_at(data, field, chi, p), k)
        # multiply the series built from the smaller primes by the factor at p
        for n in range(count, 0, -1):
            if a[n] == 0 or n % p == 0:
                continue
            q = p
            for j in range(1, k + 1):
                if n * q > count:
                    break
                a[n * q] = a[n] * c[j]
                q *= p
    return a[1:]
