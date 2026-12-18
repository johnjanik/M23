"""Search the symmetric primitive ansatz and check the local tail data mod 23."""
from itertools import product
from math import gcd

from flint import nmod_poly

X = nmod_poly([0, 1], 23)


def search():
    # Coefficients of X^6, X^4, X^2 in the residual differential.
    for a, b, c in product(range(23), repeat=3):
        if b*c and all(e % 23 == 0 for e in (
            15*a+19*c+21, 11*a*c+13*a+7*b+17*c, 9*a*c+3*b*c+5*b
        )):
            yield a, b, c


def simple(p):
    assert p.gcd(p.derivative()).degree() == 0


def check():
    assert list(search()) == [(6, 4, 22)]
    p, g = X**8 + 17*X, X**7+12
    simple(p*g)
    assert (p**2*g).derivative() == 17*p
    q, f, g = X**3+X, X**4+6*X**2+4, X**2-1
    simple(q*f*g)
    h = f**2*g
    assert 2*h.derivative()*q + h*q.derivative() == 19*f
    for n, q, h, expected in (
        (2, X**7+1, X**8+11*X, 22),
        (3, X**5+17, X**6+2*X, 10)
    ):
        simple(q*h)
        assert n*h.derivative()*q + h*q.derivative() == expected
        assert q.degree()+n*h.degree() == 23
    for genus, finite, jump in ((0,8,7), (1,8,8), (3,0,14), (4,0,15)):
        different = 2*genus-2+46-finite
        assert different == 22+2*jump and different % 22 != 0
        assert gcd(jump,11) == 1
    print("Primitive ansatz (6,4,-1); squarefreeness, differentials and jumps verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
