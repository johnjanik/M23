"""Exact five-point tensor test for the three characteristic-23 polynomials.
Run with python-flint 0.9, numpy, scipy. See notes/local-tail-count.md.
"""
from itertools import combinations_with_replacement as tuples
from pathlib import Path
import sys

import numpy as np
from flint import fq_default_ctx, fq_default_poly_ctx
from scipy.sparse import coo_matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"lean"/"gen"))
from golay import BASIS, comb, G2

K = fq_default_ctx(23, 2, "i")
i = K.gen()
assert i*i == 2*i-5
R = fq_default_poly_ctx(K)
x = R.gen()
cases = {
    7: (x**23+5*x**9+6*x**2, K(1)),
    8: ((x**3+x)*(x**4+6*x**2+4)**4*(x*x-1)**2, i+4),
    15: (x**23-x**13+5*x**8-2*x**3, K(2)),
}
indices = list(tuples(range(23), 5))
degrees = np.array([sum(a) for a in indices])
pairs = list(tuples(range(23), 2))
triples = list(tuples(range(23), 3))
lookup = {a:j for j,a in enumerate(indices)}
pidx = {a:j for j,a in enumerate(pairs)}
tidx = {a:j for j,a in enumerate(triples)}
left = [pidx[a[:2]] for a in indices]
right = [tidx[a[2:]] for a in indices]


def blocks():
    orbit = [0]
    for _ in range(22):
        orbit.append(G2[orbit[-1]])
    assert len(set(orbit)) == 23 and G2[orbit[-1]] == 0
    masks = [comb(BASIS, k) for k in range(4096)]
    hs = {tuple(j for j,a in enumerate(orbit) if (m >> a) & 1)
          for m in masks if m.bit_count() == 7}
    assert len(hs) == 253 and 253*35 == 8855
    reps = {min(tuple(sorted((a-r) % 23 for a in h)) for r in h) for h in hs}
    assert len(reps) == 11
    assert {tuple(sorted((a-r) % 23 for a in h)) for r in range(23) for h in reps} == hs
    from itertools import combinations
    assert len({a for h in hs for a in combinations(h,4)}) == 8855
    return sorted(reps)


def matrix(rows):
    return np.array([[c.to_list() for c in row] for row in rows], dtype=np.int64)


def mul(a, b, op=np.multiply):
    u,v = a[...,0],a[...,1]
    r,s = b[...,0],b[...,1]
    w = op(v,s)
    return np.stack((op(u,r)-5*w, op(u,s)+op(v,r)+2*w),axis=-1) % 23


def initial(f, t, orientation):
    mod = f-t
    assert mod.is_irreducible() and mod.degree() == 23
    roots = [x]
    for _ in range(22):
        roots.append(roots[-1].pow_mod(529,mod))
    powers = [[R.one()] for _ in roots]
    for row,a in zip(powers,roots):
        for _ in range(44):
            row.append(row[-1]*a % mod)
    traces = [sum((r[j] for r in powers),R.zero()) for j in range(45)]
    assert all(a.degree() <= 0 for a in traces)
    gram = matrix([[traces[a+b][0] for b in range(23)] for a in range(23)])
    def coords(polys):
        return matrix([[p[j] for j in range(23)] for p in polys])
    out = np.zeros((len(indices),2),dtype=np.int64)
    for h in blocks():
        v = [sum((powers[(orientation*r)%23][j] for r in h),R.zero())
             for j in range(23)]
        p = [v[a]*v[b] % mod for a,b in pairs]
        q = [p[pidx[a,b]]*v[c] % mod for a,b,c in triples]
        # Trace over the 23 cyclic translates, via the trace Gram matrix.
        lhs = mul(coords(p), gram, np.matmul)
        rhs = coords(q).transpose(1,0,2)
        out += mul(lhs, rhs, np.matmul)[left,right]
    return out % 23


def derivation(f):
    # t*d/dt acting on x^j in the free algebra f(x)=t.
    g,rem = divmod(f,f.derivative())
    assert rem == 0 and f.degree() == 23 and f[23] == 1
    entries = [[],[]]
    for j in range(1,23):
        q,r = divmod(j*x**(j-1)*g, f)
        for target,p in zip(entries,(r,q)):
            assert p.degree() < 23
            for h in range(p.degree()+1):
                a,b = p[h].to_list()
                assert b == 0
                if a:
                    target.append((j,h,a))
    def tensor(terms):
        changes = [[] for _ in range(23)]
        for j,h,a in terms:
            changes[j].append((h,a))
        rows,cols,values = [],[],[]
        for l,key in enumerate(indices):
            for pos,j in enumerate(key):
                for h,a in changes[j]:
                    rows.append(l)
                    cols.append(lookup[tuple(sorted(key[:pos]+(h,)+key[pos+1:]))])
                    values.append(a)
        return coo_matrix((values,(rows,cols)),shape=(len(indices),)*2,dtype=np.int64).tocsr()
    return tuple(map(tensor, entries))


def test(f,t):
    a,b = derivation(f)
    for sign in (1,-1):
        last = np.zeros((len(indices),2),dtype=np.int64)
        current = initial(f,t,sign)
        for k in range(10):
            rhs = a@current + mul(b@current,np.array(t.to_list(),dtype=np.int64)) + b@last - k*current
            nxt = mul(rhs,np.array(((t*(k+1))**(-1)).to_list(),dtype=np.int64))
            if np.any(nxt[degrees < 23*(k+1)]):
                break
            last,current = current,nxt
        else:
            return sign
    raise ValueError("Neither cyclic orientation passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for jump,(f,t) in cases.items():
        print(jump, test(f,t), flush=True)
