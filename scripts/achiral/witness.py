"""Verify positive incidence over Q(sqrt(-23)) from Le Lay's degree-one data.

Input coefficients from hurwitz_{canonical_models,marked_points}_candidate.json
in data/ of research-reflexivity/frontier-math-m23-cover-investigation,
3f6ab4be53dd4320d90d1ec62932bdcd8d588f75 (CC0). See notes/torsion-spectrum.md.
"""
from sympy import Matrix, Poly, QQ, S, diff, symbols

s, x, y, z = symbols("s x y z")
# Affine chart x0 = 1. Keep divisions inside SymPy for exact arithmetic.

Q = (
    + y
    + z
    - x*x
    - x*y
    + (S(148227)/142129 - 34830*s/142129)*x*z
    + (89517*s/142129 - S(21818)/142129)*y*y
    + (161076111*s/107165266 + S(912177361)/107165266)*y*z
    + (1096389973*s/1393148458 + S(10652399731)/1393148458)*z*z
)
C = (
    + (33064483*s/752514624 + S(169166503)/752514624)*z
    + (33064483*s/752514624 + S(169166503)/752514624)*x*z
    + (593239*s/5925312 - S(2700341)/5925312)*z*z
    + (-33064483*s/752514624 - S(169166503)/752514624)*x*x*x
    + (7465535*s/752514624 - S(40515757)/752514624)*x*x*y
    + (S(1120607)/740664 - 159853*s/740664)*x*x*z
    + (60017*s/329184 - S(346915)/329184)*x*y*y
    + (2529691*s/5925312 + S(16500415)/5925312)*x*y*z
    + (23837113*s/17589312 + S(59595397)/17589312)*x*z*z
    + y*y*y
    + (-35748725*s/17589312 - S(4229585)/17589312)*y*y*z
    + (14844847*s/92099592 - S(968569469)/92099592)*y*z*z
    + (2122587235019*s/1249975662624 - S(9548030497873)/1249975662624)*z*z*z
)
A = (0, 0, 0)
B = (
    1559*s/15240 + S(3917)/15240,
    -119791*s/1935480 - S(7621)/1935480,
    14929579*s/245805960 - S(11910023)/245805960,
)
HA = z
HB = (1 + (387*s-51)*x/1508 + (4851*s-9547)*y/19604
      + (30411308*s-56608155)*z/53582633)


def red(f):
    return Poly(f, s, domain=QQ).rem(Poly(s**2+23, s, domain=QQ)).as_expr()


def contact(point, plane):
    coords = (x, y, z)
    def at(f):
        return red(f.subs(dict(zip(coords, point))))
    assert all(at(f) == 0 for f in (Q, C, plane))
    def grad(f):
        return Matrix([at(diff(f, u)) for u in coords])
    t = grad(Q).cross(grad(C)).applyfunc(red)
    assert any(t)
    # A nonzero multiple of the acceleration, obtained by solving
    # the two implicit second derivative equations with one coordinate fixed.
    j = next(i for i in range(3) if t[i] != 0)
    jac = Matrix.vstack(grad(Q).T, grad(C).T, Matrix.eye(3)[j, :])
    def second(f):
        return red(sum(t[i]*t[l]*at(diff(f, u, v))
                       for i, u in enumerate(coords) for l, v in enumerate(coords)))
    acc = (jac.adjugate()*Matrix([-second(Q), -second(C), 0])).applyfunc(red)
    assert red(jac.det()) != 0
    assert red(grad(plane).dot(t)) == red(grad(plane).dot(acc)) == 0
    assert any(t.cross(acc).applyfunc(red))


def check():
    contact(A, HA)
    contact(B, HB)
    assert red(B[2]) != 0  # HB(A) = 1 as well
    # On the line HA = HB = 0 take y = 1 and recover x0 from HB.
    # The leading coefficient checks the omitted point with y = 0.
    X0 = 1-HB.subs({y: 1, z: 0})
    def restrict(f, degree):
        p = Poly(f.subs(z, 0), x, y)
        expr = sum(c*x**i*X0**(degree-i-j) for (i,j), c in p.terms())
        return Poly(expr, x, domain=QQ[s])
    q, c = restrict(Q, 2), restrict(C, 3)
    assert red(q.nth(2)) != 0 and red(q.discriminant()) != 0
    assert all(red(a) == 0 for a in c.prem(q).all_coeffs())
    print("Two contacts of order >= 3, two distinct common points over the closure")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
