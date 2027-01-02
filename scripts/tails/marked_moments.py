"""Independent replay of the four marked fibres using NumPy and SciPy.

Read only the proposed label coordinates from Lean. Regenerate the Golay
heptads, expand Q H^n and derive the two matrices by polynomial division.
This script is optional. No Lean theorem consumes its output.
"""
from itertools import combinations_with_replacement
from pathlib import Path
import re
import sys

import numpy as np
from scipy.sparse import coo_matrix

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "lean/gen"))
from golay import BASIS, comb

P = 23
ONE = np.array([1, 0, 0, 0, 0], dtype=np.int64)
X = np.polynomial.Polynomial([0, 1])
CASES = {
    "prim7": (10, (X**8+17*X)**2 * (X**7+12)),
    "prim8": (6, (X**3+X) * ((X**4+6*X**2+4)**2 * (X**2-1))**2),
    "new14": (7, (X**7+1) * (X**8+11*X)**2),
    "new15": (21, (X**5+17) * (X**6+2*X)**3),
}


def mul(a, b, op=np.multiply):
    """Convolve then reduce u^5 = u+2, with coordinates on axis zero."""
    v = [sum(op(a[i], b[d-i]) for i in range(5) if 0 <= d-i < 5)
         for d in range(9)]
    for d in range(8, 4, -1):
        v[d-5] += 2*v[d]
        v[d-4] += v[d]
    return np.stack(v[:5]).astype(np.int64) % P


def divide(numerator, divisor):
    r = numerator.copy() % P
    q = np.zeros(P, dtype=np.int64)
    top = len(divisor)-1
    inv = pow(int(divisor[-1]), -1, P)
    for d in range(len(r)-1, top-1, -1):
        q[d-top] = r[d]*inv % P
        r[d-top:d+1] = (r[d-top:d+1] - q[d-top]*divisor) % P
    assert not np.any(r[top:])
    return q, r[:P]


def operators(f, tuples, index):
    df = np.trim_zeros(np.arange(1, P+1) * f[1:] % P, "b")
    g, rem = divide(f, df)
    assert not np.any(rem)
    rows = [[[] for _ in range(P)] for _ in range(2)]
    for a in range(1, P):
        q, r = divide(np.pad(a*g, (a-1, 0)), f)
        for table, v in zip(rows, (r, q)):
            table[a] = [(j, int(c)) for j, c in enumerate(v) if c]
    for table in rows:
        ii, jj, vv = [], [], []
        for i, d in enumerate(tuples):
            for pos, a in enumerate(d):
                for b, c in table[a]:
                    dest = tuple(sorted(d[:pos]+(b,)+d[pos+1:]))
                    ii.append(i)
                    jj.append(index[dest])
                    vv.append(c)
        yield coo_matrix((vv, (ii, jj)), shape=(len(tuples),)*2, dtype=np.int64).tocsr()


def seed(roots, f, t, tuples, blocks):
    powers = [np.tile(ONE[:, None], P)]
    for _ in range(P):
        powers.append(mul(powers[-1], roots))
    assert np.all(sum(c*v for c, v in zip(f, powers)) % P == t*ONE[:, None])
    assert len(set(map(tuple, roots.T))) == P
    sums = np.stack(powers[:-1], axis=1) @ blocks % P
    # Sum over all heptads by contracting a pair and a triple of slots.
    # Exact binary64 arithmetic here. Each of the 253 terms in each
    # coordinate product is at most 22^2. Even after summation the
    # convolved and reduced coefficients are far below 2^53.
    coords = np.array(tuples)
    pairs, ix = np.unique(coords[:, :2], axis=0, return_inverse=True)
    triples, iy = np.unique(coords[:, 2:], axis=0, return_inverse=True)
    a, b = pairs.T
    c, d, e = triples.T
    left = mul(sums[:, a], sums[:, b])
    right = mul(mul(sums[:, c], sums[:, d]), sums[:, e])
    all_sums = mul(left.astype(float), right.astype(float).transpose(0, 2, 1), np.matmul)
    return all_sums[:, ix, iy]


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    src = (ROOT / "lean/M23/Monodromy/Data.lean").read_text()
    labels = src.split("def centreRoots", 1)[1].split("def eulerVector", 1)[0]
    masks = [comb(BASIS, n) for n in range(4096)]
    heptads = sorted({m for m in masks if m.bit_count() == 7})
    assert len(heptads) == 253
    blocks = np.array([[(m >> j) & 1 for m in heptads] for j in range(P)])
    tuples = list(combinations_with_replacement(range(P), 5))
    assert len(tuples) == 80730
    index = {d: i for i, d in enumerate(tuples)}
    weights = np.array(list(map(sum, tuples)))
    for name, (t, poly) in CASES.items():
        text = labels.split("| "+name+" =>", 1)[1].split("]", 1)[0]
        roots = np.array(list(map(int, re.findall(r"\d+", text)))).reshape(P, 5).T
        assert np.all(poly.coef == np.rint(poly.coef))
        f = poly.coef.astype(np.int64) % P
        assert f.shape == (24,) and f[-1] == 1
        m = seed(roots, f, t, tuples, blocks)
        assert not np.any(m[1:])
        if name == "prim7":
            bad = roots.copy()
            bad[:, [0, 1]] = bad[:, [1, 0]]
            bad_m = seed(bad, f, t, [(1,)*5], blocks)
            assert bad_m[:, 0].tolist() == [5, 20, 11, 2, 17]
        a, b = operators(f, tuples, index)
        cur = m[0]
        prev = np.zeros_like(cur)
        for i in range(10):
            rhs = a@cur + b@(t*cur + prev) - i*cur
            prev, cur = cur, pow(t*(i+1), -1, P)*rhs % P
            assert not np.any(cur[weights < P*(i+1)])
        print(name, "23 roots, 80730 moments, 10 updates passed", flush=True)


if __name__ == "__main__":
    main()
