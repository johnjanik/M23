"""Jet determinants on all pointed canonical reductions (SymPy 1.14)."""
from sympy import Matrix, Poly, diff, resultant, sympify
from canonical import CASES, b, reduce23, series, z


def jets(v, a):
    return [[diff(f, z, j).subs(z, a) for f in v] for j in range(4)]


def check(m, d, expected):
    v = list(map(sympify, series(m, d)))
    red = lambda f: reduce23(f, m)
    sections = []
    for a in (1, b):
        rows = jets(v, a)
        # A unit determinant gives the full vanishing sequence through order 3.
        assert red(Matrix(rows).det()) != 0
        f = red(Matrix(rows[:3] + [v]).det())
        assert Poly(f, z).degree() == 6  # no zero at infinity
        assert red(f.subs(z, 0)) != 0
        sections.append(f)
    f, g = sections
    r = red(resultant(f, g, z))
    assert r == expected
    if r == 0:
        common = Poly(f, z, modulus=23).gcd(Poly(g, z, modulus=23)).monic()
        assert common == Poly((z-4)*(z+4), z, modulus=23)
        assert all(red(h.subs(z, x)) for h, x in [(f, b), (g, 1)])
        print(m, "simple common zeros at 4 and -4")
    else:
        print(m, "resultant", r, "no geometric common zero")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for case, expected in zip(CASES, (0, -9, -6), strict=True):
        check(*case, expected)
