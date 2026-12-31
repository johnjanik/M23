#!/usr/bin/env python3
"""A numerical check of the Artin L-function of degree 7 of K_W against its functional equation.

Let K be the octic field of data/a8_field.json, with Galois group A_8 on its closure K_W.  Then
zeta_K(s) = zeta(s) L(s), where L is the Artin L-function of the irreducible representation of
degree 7 of A_8.  Its conductor is N = |d_K| = 2^20 3^4 23^6, its gamma factor is
gamma(s) = Gamma_R(s)^3 Gamma_R(s+1)^4 (K is totally complex), and

    Lambda(s) = N^(s/2) gamma(s) L(s) = Lambda(1 - s).

This is a theorem, the quotient of the functional equations of zeta_K (Hecke) and of zeta.  So
the script checks the computed data: the Dirichlet coefficients, the Euler factors at the bad
primes and the conductor.  It is not a test of the Artin conjecture (L entire): a pole of L at a
zero of zeta would change the identity below by roughly 10^-31 of its size, far below the
precision reached here.

For an entire L the functional equation is equivalent to the identity

    Theta(1/t) = t Theta(t),      Theta(t) = sum_n a_n k(n t / sqrt(N)),

for all t > 0, where k is the inverse Mellin transform of gamma.  This script computes both sides
for a few t.  The coefficients a_n come from the factorization of the octic modulo every prime
up to the bound (PARI), the kernel k from PARI's gammamellininv on a fine grid.

PARI's own lfuncheckfeq needs more than 13 GB at this conductor; the sum here is streamed.
Since sqrt(N) is about 1.1 * 10^8, the series needs about 2.6 * 10^8 terms for six digits.

As a control the same sums are formed with the Euler factor at 3 replaced by 1, and with the
conductor divided by 9; both must fail.

Writes data/a8_functional_equation.json.  Needs gp on PATH and numpy.  About 6 GB of memory and
ten minutes on four cores.

Usage:  a8_functional_equation.py [--bound X]
"""
from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
# the cycle types of A_8 on 8 letters; the code of a prime is the index of its type
TYPES = [[1] * 8, [1, 1, 1, 1, 2, 2], [2, 2, 2, 2], [1, 1, 1, 1, 1, 3], [1, 1, 3, 3], [4, 4],
         [1, 1, 2, 4], [1, 1, 1, 5], [1, 2, 2, 3], [2, 6], [1, 7], [3, 5]]
GAMMA = [0, 0, 0, 1, 1, 1, 1]


def gp(program: str, timeout: int = 7200) -> str:
    r = subprocess.run(["gp", "-q"], input="default(parisizemax, 2000000000);\n" + program + "\nquit;\n",
                       capture_output=True, text=True, timeout=timeout)
    errors = [ln for ln in (r.stdout + r.stderr).splitlines() if "***" in ln and "Warning" not in ln]
    if errors:
        raise RuntimeError("PARI: " + " ".join(errors[:3]))
    return "\n".join(ln for ln in r.stdout.splitlines() if "***" not in ln)


def pol(coeffs) -> str:
    return " + ".join(f"({c})*x^{i}" for i, c in enumerate(coeffs))


def local_series(degrees, count: int):
    """Coefficients c_0 .. c_count of (1 - T) / prod (1 - T^f) over the residue degrees f."""
    c = [1] + [0] * count
    for f in degrees:
        for k in range(f, count + 1):
            c[k] += c[k - f]
    return [c[0]] + [c[k] - c[k - 1] for k in range(1, count + 1)]


def frobenius_codes(octic, bad, bound: int, jobs: int, tmp: Path):
    """codes[i] = type of the i-th prime p <= bound outside `bad`, as bytes."""
    key = lambda v: sum(9 ** (d - 1) for d in v)
    keys = ", ".join(str(key(t)) for t in TYPES)
    cuts = [1 + bound * j // jobs for j in range(jobs)] + [bound + 1]

    def run(j):
        out = tmp / f"codes{j}.txt"
        prog = f"""
oct = {pol(octic)};
keys = [{keys}]; M = Map(); for(i = 1, #keys, mapput(M, keys[i], i));
bad = Set({list(bad)});
buf = List();
flush() = if(#buf, write1("{out}", Strchr(Vec(buf))); buf = List());
{{forprime(p = {cuts[j]}, {cuts[j + 1] - 1},
  if(!setsearch(bad, p),
    my(F = factormod(oct, p, 1), s = 0);
    for(i = 1, #F~, s += F[i, 2] * 9^(F[i, 1] - 1));
    listput(buf, 64 + mapget(M, s));
    if(#buf >= 200000, flush())))}};
flush(); print("done");
"""
        assert "done" in gp(prog)
        return np.frombuffer(out.read_bytes(), dtype=np.uint8) - 65

    with ThreadPoolExecutor(jobs) as ex:
        return np.concatenate(list(ex.map(run, range(jobs))))


def kernel_table(lo: float, hi: float, points: int, tmp: Path):
    """k on a grid of `points` values of u = log x, lo <= x <= hi."""
    out = tmp / "kernel.txt"
    u0, h = math.log(lo), (math.log(hi) - math.log(lo)) / (points - 1)
    gp(f"""
default(realprecision, 38);
G = gammamellininvinit({GAMMA});
for(i = 0, {points - 1}, write("{out}", gammamellininv(G, exp({u0!r} + i * {h!r}))));
""")
    assert out.exists(), "PARI did not write the kernel"
    return u0, h, np.array([float(t.replace(" E", "e")) for t in out.read_text().split("\n") if t.strip()])


def coefficients(bound: int, primes, codes, bad_local):
    """a_n for n <= bound (int64): multiplicative, from the local series at every prime."""
    a = np.ones(bound + 1, dtype=np.int64)
    a[0] = 0
    ones = np.array([t.count(1) - 1 for t in TYPES], dtype=np.int64)       # a_p for each type
    limit = 1000                       # primes above bound/limit divide n <= bound at most once
    small = primes <= bound // limit
    # small primes and the bad primes: the whole local series
    todo = [(int(p), TYPES[c]) for p, c in zip(primes[small].tolist(), codes[small].tolist())] + list(bad_local.items())
    for p, degrees in todo:
        m = bound // p
        kmax = int(math.log(bound) / math.log(p)) + 1
        c = np.array(local_series(degrees, kmax), dtype=np.int64)
        val = np.ones(m, dtype=np.int64)
        pj = p
        while pj <= m:
            val[pj - 1::pj] += 1
            pj *= p
        a[p::p] *= c[val]
    # large primes: n = j p with j < limit, multiply by a_p
    big_p, big_a = primes[~small], ones[codes[~small]]
    for j in range(1, limit + 1):                     # big_p is increasing
        cnt = int(np.searchsorted(big_p, bound // j, side="right"))
        if cnt == 0:
            break
        a[big_p[:cnt] * j] *= big_a[:cnt]
    return a


def theta(a, t: float, sqrtN: float, table, chunk: int = 20_000_000):
    u0, h, k = table
    total, last = 0.0, 0.0
    for start in range(1, len(a), chunk):
        n = np.arange(start, min(start + chunk, len(a)), dtype=np.float64)
        u = np.log(n * (t / sqrtN))
        pos = (u - u0) / h
        assert pos.min() >= 0 and pos.max() <= len(k) - 1, "the kernel table is too short"
        i = np.minimum(pos.astype(np.int64), len(k) - 2)
        frac = pos - i
        vals = k[i] * (1 - frac) + k[i + 1] * frac
        last = float(np.dot(a[start:start + len(n)], vals))
        total += last
    return total, last


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--bound", type=int, default=260_000_000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    X = args.bound
    octic = json.loads((ROOT / "data" / "a8_field.json").read_text())["octic"]["polynomial"]

    # the field: discriminant, the primes where the polynomial does not show the splitting
    lines = gp(f"""
oct = {pol(octic)}; nf = nfinit(oct);
print(abs(nf.disc)); print(nf.r1);
bad = factor(poldisc(oct))[,1]~;
print(bad);
for(i = 1, #bad, print(bad[i], " ", apply(q -> q.f, idealprimedec(nf, bad[i]))));
""").strip().splitlines()
    N, r1 = int(lines[0]), int(lines[1])
    assert r1 == 0
    bad_local = {}
    for ln in lines[3:]:
        p, fs = ln.split(" ", 1)
        bad_local[int(p)] = json.loads(fs)
    sqrtN = math.sqrt(N)
    print("conductor", N, "primes treated through the ring of integers:", bad_local, flush=True)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        sieve = np.ones(X + 1, dtype=bool)
        sieve[:2] = False
        for i in range(2, int(X**0.5) + 1):
            if sieve[i]:
                sieve[i * i::i] = False
        primes = np.nonzero(sieve)[0]
        del sieve
        primes = primes[~np.isin(primes, list(bad_local))]
        codes = frobenius_codes(octic, bad_local, X, args.jobs, tmp)
        assert len(codes) == len(primes) and codes.max() < len(TYPES)
        print("primes:", len(primes), flush=True)
        taus = [1.1, 1.25]
        # the control with the conductor divided by 9 evaluates k three times further out
        table = kernel_table(0.5 / (max(taus) * sqrtN), 3.1 * X * max(taus) / sqrtN, 1_500_000, tmp)

    a = coefficients(X, primes, codes, bad_local)
    density = {str(TYPES[i]): int(c) for i, c in enumerate(np.bincount(codes, minlength=len(TYPES)))}
    rows = []
    for tau in taus:
        left, tail_l = theta(a, 1 / tau, sqrtN, table)
        right, tail_r = theta(a, tau, sqrtN, table)
        rows.append({"t": tau, "theta_of_1_over_t": left, "t_times_theta_of_t": tau * right,
                     "relative_difference": abs(left - tau * right) / abs(left),
                     "last_block_of_terms": [tail_l, tail_r]})
        print(rows[-1], flush=True)

    # controls: a wrong Euler factor at 3, and a wrong conductor
    controls = []
    wrong = dict(bad_local)
    wrong[3] = [1]                                       # the factor (1 - T)/(1 - T) = 1
    b = coefficients(X, primes, codes, wrong)
    tau = taus[0]
    l1, _ = theta(b, 1 / tau, sqrtN, table)
    r1_, _ = theta(b, tau, sqrtN, table)
    controls.append({"change": "Euler factor at 3 replaced by 1",
                     "relative_difference": abs(l1 - tau * r1_) / abs(l1)})
    l2, _ = theta(a, 1 / tau, sqrtN / 3, table)
    r2, _ = theta(a, tau, sqrtN / 3, table)
    controls.append({"change": "conductor divided by 9",
                     "relative_difference": abs(l2 - tau * r2) / abs(l2)})
    print(controls, flush=True)

    out = {
        "description": "Test of Lambda(s) = Lambda(1 - s) for the Artin L-function of degree 7 of "
                       "the A_8 octic field, through Theta(1/t) = t Theta(t) with Theta(t) = "
                       "sum a_n k(n t / sqrt(N)), n up to the bound. The controls change one "
                       "ingredient and must fail.",
        "octic": octic, "conductor": N, "gamma_shifts": GAMMA, "root_number": 1, "bound": X,
        "primes_by_cycle_type": density, "local_degrees_at_special_primes": {str(k): v for k, v in bad_local.items()},
        "tests": rows, "controls": controls,
    }
    (ROOT / "data" / "a8_functional_equation.json").write_text(json.dumps(out, indent=1) + "\n")
    worst = max(r["relative_difference"] for r in rows)
    ok = worst < 1e-4 and all(c["relative_difference"] > 100 * worst for c in controls)
    print("functional equation holds to", worst, "; controls fail by much more:", ok)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
