"""Base points of K+k(A-B) on the three reductions. Run with SymPy 1.14."""
from sympy import GF, Matrix, Poly
from sympy.polys.matrices import DomainMatrix
from canonical import CASES, b, z, series, reduce23


def matrix(cols):
    return DomainMatrix.from_Matrix(Matrix(cols).T).convert_to(GF(23))


def calculate(m, d, k):
    n = Poly(m, b).degree()
    red = lambda f: reduce23(f, m)
    v = series(m, d)
    assert 1 <= k <= 22
    # R = ((z-b)/(z-1))^k. At infinity require f R to agree with
    # a linear combination of v modulo the conductor, in the degree-6 frame.
    # At zero for A2 require (f R)'(0)=0.
    power = red((z-b)**k)
    denom = (z-1)**k
    length = 8 if d == 3 else 6
    def constraints(f, h):
        p = Poly(red(f*power-h*denom), z)
        values = [p.nth(6+k-i) if 6+k >= i else 0 for i in range(length)]
        if d == 4:
            q = Poly(red(f*power), z)
            values.append(red(q.nth(1)+k*q.nth(0)))
        return [int(Poly(a, b).nth(j)) for a in values for j in range(n)]
    cols = [constraints(z**i*b**j, 0) for i in range(7) for j in range(n)]
    cols += [constraints(0, a*b**j) for a in v[-length//2:] for j in range(n)]
    ker = matrix(cols).nullspace().to_Matrix().tolist()
    fs = [red(sum(row[n*i+j]*b**j*z**i for i in range(7) for j in range(n)))
          for row in ker]
    assert matrix([row[:7*n] for row in ker]).rank() == len(ker)
    # Degree 11 Macaulay matrix for binary sextics multiplied by quintics.
    def column(f):
        p = Poly(f, z, b)
        return [p.coeff_monomial(z**i*b**j) for i in range(12) for j in range(n)]
    rank = matrix([column(f*z**i) for f in fs for i in range(6)]).rank()
    assert len(fs) == 3*n
    point = {1: 1, 22: b}.get(k)
    if m == b+1 and k in (3, 20):
        point = k
    if point is None:
        assert rank == 12*n, (m, k, rank)
    else:
        assert rank == 11*n
        assert all(red(f.subs(z, point)) == 0 for f in fs)
    return point


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for m, d in CASES:
        hits = {}
        for k in range(1, 23):
            point = calculate(m, d, k)
            if point is not None:
                hits[k] = reduce23(point, m)
        print(m, "multiplier -> special base point", hits)
