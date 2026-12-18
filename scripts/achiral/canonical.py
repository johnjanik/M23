"""Exact degree-six canonical series over F_23 and its quadratic extensions."""
from sympy import Matrix, Poly, symbols

z, b = symbols("z b")
CASES = ((b+1, 3), (b*b+1, 3), (b*b+b+1, 4))


def reduce23(f, modulus):
    return Poly(Poly(f, b, z, modulus=23).rem(
        Poly(modulus, b, z, modulus=23)).as_expr(), z, b, modulus=23).as_expr()


def series(modulus, d):
    if (modulus, d) not in CASES:
        raise ValueError("unknown marked reduction")
    red = lambda f: reduce23(f, modulus)
    p = red(sum(z**(6-j)*sum(b**i for i in range(j+1)) for j in range(7)))
    return [1, z**(d-2), red(z**d + 12*(1+b)*z**(d-1)), p]


def check(m, d):
    red = lambda f: reduce23(f, m)
    v = series(m, d)
    den = (z-1)*(z-b)
    if d == 3:
        assert red(den*v[3] - z**8 + 1) == 0
    if d == 4:
        assert red(v[3].coeff(z, 1)) == 0
        assert red(den*(v[3]-1) - (z**8-z**2)) == 0
    assert red((v[2]**2 - v[3]*z**(2*d-6)).expand().coeff(z, 2*d-1)) == 0
    products = [red(x*y) for i,x in enumerate(v) for y in v[i:]]
    # Represent multiplication by a+b*t on the residue field in its power basis.
    n = Poly(m,b).degree()
    cols = [Poly(red(f*b**j), z,b) for f in products for j in range(n)]
    a = Matrix([[f.coeff_monomial(z**i*b**j) for f in cols]
                for i in range(13) for j in range(n)])
    from sympy.polys.matrices import DomainMatrix
    from sympy import GF
    assert DomainMatrix.from_Matrix(a).convert_to(GF(23)).rank() == 9*n
    print(m, "degrees", [Poly(f,z).degree() for f in v], "one quadric")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for case in CASES:
        check(*case)
