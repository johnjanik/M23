"""Exact finite checks for the local and global arithmetic in notes/geometric-local-23.md.

No external libraries needed. Optionally provide the M23 checkout directory to
check m23golay/data.py. The mathematical Hensel argument is in the accompanying note.
"""
from ast import literal_eval, parse, Assign
from itertools import product
from math import comb
from pathlib import Path
import sys

F = [4, 5, 1, -3, -3, -1, 1]


def trim(a, p):
    a = [c % p for c in a]
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim(a, p)
    while len(a) >= len(b):
        z = a[-1] * pow(b[-1], -1, p) % p
        for j, c in enumerate(b):
            a[len(a)-len(b)+j] -= z * c
        a = trim(a, p)
    return a


def mul(a, b, p):
    c = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c, p)


def cycle_type(p):
    # Number of roots fixed by each Frobenius power, via gcd(X^(p^j)-X, f).
    f = trim(F, p)
    z = [0, 1]
    counts = [0]
    for degree in range(1, 7):
        t = [1]
        for _ in range(p):
            t = remainder(mul(t, z, p), f, p)
        z = t
        a = f
        b = trim([c-int(j == 1) for j, c in enumerate(z + [0, 0])], p)
        while b:
            a, b = b, remainder(a, b, p)
        n = len(a)-1-sum(counts[d]*d for d in range(1, degree) if degree % d == 0)
        assert n >= 0 and n % degree == 0
        counts.append(n // degree)
    parts = tuple(j for j, n in enumerate(counts) for _ in range(n))
    assert sum(parts) == 6
    return parts


def translate(a):
    return [sum(F[j] * comb(j, k) * a**(j-k) for j in range(k, 7)) for k in range(7)]


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    if len(sys.argv) > 1:
        source = Path(sys.argv[1]) / "m23golay/data.py"
        coeff = [literal_eval(node.value) for node in parse(source.read_text()).body
                 if isinstance(node, Assign) and getattr(node.targets[0], 'id', '') == 'L_POLY']
        assert coeff == [F]
        print("Sextic matches the coefficients of L_POLY.")
    for p, parts in [(3, (6,)), (5, (1,5)), (31, (1,2,3))]:
        assert cycle_type(p) == parts
        print("Good prime", p, "factor degrees", parts)
    modp = [1]
    for x in [5, 5, -8, -8, -8, -8]:
        modp = mul(modp, [-x, 1], 23)
    assert trim(F, 23) == modp
    for a, n, unit, residue in ((5,2,18,7), (-8,4,8,15)):
        c = translate(a)
        assert all(c[j] % 23 == 0 for j in range(n))
        assert c[n] % 23 == unit and (c[0] // 23) % 23 == unit * residue % 23
        assert pow(residue, 11, 23) == 22
        print("Shift", a, "coefficients", c, "residual equation T^%s = %s" % (n, residue))

    # Residues (a,b) = a+b*i with i^2=-1.
    def scale(c, x):
        return (c*x[0] % 23, c*x[1] % 23)

    def prod(x, y):
        a,b = x
        c,d = y
        return ((a*c-b*d) % 23, (a*d+b*c) % 23)

    def power(x, n):
        z = (1,0)
        for _ in range(n):
            z = prod(z,x)
        return z

    roots = [(0,4), (0,19), (8,15), (15,8), (8,8), (15,15)]
    for n,r,expected in ((2,7,roots[:2]), (4,15,roots[2:])):
        solutions = {x for x in product(range(23), repeat=2) if power(x,n) == (r,0)}
        assert solutions == set(expected)
        assert all(scale(n,power(x,n-1)) != (0,0) for x in solutions)
    I = [0]+[roots.index(t if j < 2 else scale(-1,t))+1 for j,t in enumerate(roots)]
    B = [0]+[roots.index(power(t,23))+1 for t in roots]
    assert I == [0,1,2,4,3,6,5] and B == [0,2,1,5,6,3,4]
    print("Inertia and arithmetic Frobenius on the seven root labels:", I, B)
    Y = [(0,0)]+[scale(13**2,t) if j<2 else scale(-13,power(t,2))
                for j,t in enumerate(roots)]
    assert [power(x,2) for x in Y] == [(0,0)] + [(11,0)]*2 + [(5,0)]*4
    U = [(22,0)]+[scale(18,t) if j<2 else ((11+t[0])%23,t[1]) for j,t in enumerate(Y[1:])]
    assert all(power(t,2) == (22,0) for t in U[1:3])
    assert all(power(t,3) == (1,0) and t != (1,0) for t in U[3:])
    assert len(set(U)) == 5
    assert all(U[I[j]] == t and U[B[j]] == power(t,23) for j,t in enumerate(U))
    print("Ordered u residues (a,b) = a + b*i:", U)


if __name__ == "__main__":
    main()
