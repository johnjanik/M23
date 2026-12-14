"""Complex conjugation on parabolic cohomology (Lean file M23/Data/Conj.lean).

For a real row (g0, g1, g2) = (g1, b_i, c_i) of Table 1 with real structure x = c0,
conjugation acts on tuples of vectors by

    Phi(a0, a1, a2) = (g0 x^-1 a0, g1 x^-1 a2, g2 x^-1 a1)        (over F_2)

and preserves parabolic cocycles and coboundaries.  We certify the dimension of its fixed
space on H = H1par(P0) and on W = image of H1par(G0):

* `fix`: cocycles z = dif(v) whose classes are fixed, Phi z + z = cob(a), with linear
  forms mu on tuples that vanish on coboundaries and are dual to the classes;
* `ran`: cocycles y = dif(v) such that the classes (Phi + 1) y are independent, again with
  dual linear forms.

Since dim ker + dim range = dim, the two lists together determine both dimensions.

Vectors of F_2^23 are masks; a tuple (c0, c1, c2) is packed as c0 | c1 << 23 | c2 << 46.
A linear form mu = (mu0, mu1, mu2) is  c -> sum_j <mu_j, c_j>.  It vanishes on coboundaries
exactly when sum_j (g_j^-1 mu_j + mu_j) is orthogonal to P0; we take the mu_j of even
weight, and then that sum is 0.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from perm23 import N, G1, inv  # noqa: E402
from golay import BASIS, FULL, act, comb  # noqa: E402
import nielsen as ni  # noqa: E402

REAL_ROWS = [0, 1, 4]


def pack(c):
    return c[0] | c[1] << N | c[2] << 2 * N


def unpack(t):
    return (t & FULL, t >> N & FULL, t >> 2 * N & FULL)


def parity(m):
    return bin(m).count("1") & 1


class Echelon:
    """Row reduction over F_2 with a record of the combination of inputs."""

    def __init__(self):
        self.rows = {}          # pivot bit -> (vector, combination)
        self.count = 0          # number of inputs

    def reduce(self, v, c=0):
        while v:
            p = v.bit_length() - 1
            if p not in self.rows:
                return v, c
            w, d = self.rows[p]
            v ^= w
            c ^= d
        return 0, c

    def add(self, v):
        """Add an input; return True when it is independent of the earlier ones."""
        idx = self.count
        self.count += 1
        v, c = self.reduce(v, 1 << idx)
        if v:
            self.rows[v.bit_length() - 1] = (v, c)
            return True
        return False

    def solve(self, v):
        """The combination of inputs equal to v, or None."""
        v, c = self.reduce(v)
        return c if v == 0 else None


def kernel(images):
    """A basis of the kernel of the linear map sending the i-th unit vector to images[i]."""
    ech = Echelon()
    out = []
    for i, img in enumerate(images):
        v, c = ech.reduce(img, 1 << i)
        ech.count += 1
        if v:
            ech.rows[v.bit_length() - 1] = (v, c)
        else:
            out.append(c)
    return out


def solve_system(images, target):
    """x with sum_{i in x} images[i] = target."""
    ech = Echelon()
    for img in images:
        ech.add(img)
    x = ech.solve(target)
    assert x is not None
    return x


class Row:
    def __init__(self, i):
        self.g = (G1, ni.B[i], ni.C[i])
        self.x = ni.HK[i]
        self.ginv = tuple(inv(h) for h in self.g)
        self.xinv = inv(self.x)

    def dif(self, v):
        return tuple(act(self.g[j], v[j]) ^ v[j] for j in range(3))

    def cob(self, a):
        return self.dif((a, a, a))

    def rel(self, c):
        return c[0] ^ act(self.g[0], c[1]) ^ act(self.g[0], act(self.g[1], c[2]))

    def phi(self, c):
        y = [act(self.xinv, m) for m in c]
        return (act(self.g[0], y[0]), act(self.g[1], y[2]), act(self.g[2], y[1]))

    def phi1(self, c):
        p = self.phi(c)
        return tuple(p[j] ^ c[j] for j in range(3))

    def pair(self, mu, c):
        return parity(mu[0] & c[0]) ^ parity(mu[1] & c[1]) ^ parity(mu[2] & c[2])

    def co(self, mu):
        out = 0
        for j in range(3):
            out ^= act(self.ginv[j], mu[j]) ^ mu[j]
        return out

    # ------------------------------------------------------------------
    def even(self, v):
        return tuple(m ^ FULL if parity(m) else m for m in v)

    def dual_forms(self, cocycles):
        """Even linear forms, vanishing on coboundaries, dual to the given cocycles."""
        n = len(cocycles)
        images = []
        for bit in range(3 * N):
            mu = unpack(1 << bit)
            img = self.co(mu)                                   # 23 bits
            img |= sum(parity(mu[j]) << (N + j) for j in range(3))
            img |= sum(self.pair(mu, c) << (N + 3 + k) for k, c in enumerate(cocycles))
            images.append(img)
        forms = []
        for k in range(n):
            mu = unpack(solve_system(images, 1 << (N + 3 + k)))
            assert self.co(mu) == 0 and not any(parity(m) for m in mu)
            assert [self.pair(mu, c) for c in cocycles] == [int(j == k) for j in range(n)]
            forms.append(mu)
        return forms

    def analyse(self, prims):
        """prims: primitives v (tuples of masks) spanning the cocycles dif(v) of a subspace S
        of H that is stable under Phi.  Returns (dim S, fix, ran)."""
        cob = Echelon()
        for i in range(N):
            cob.add(pack(self.cob(1 << i)))
        assert len(cob.rows) == N - 1

        def classdim(vs):
            e = Echelon()
            e.rows = dict(cob.rows)
            return sum(e.add(pack(self.dif(v))) for v in vs)

        dim = classdim(prims)
        # classes fixed by Phi: combinations whose (Phi + 1) image is a coboundary
        red = []
        for v in prims:
            w, _ = cob.reduce(pack(self.phi1(self.dif(v))))
            red.append(w)
        fixed_prims = []
        for comb_ in kernel(red):
            v = (0, 0, 0)
            for k, p in enumerate(prims):
                if comb_ >> k & 1:
                    v = tuple(v[j] ^ p[j] for j in range(3))
            fixed_prims.append(v)
        # a basis of the fixed classes
        e = Echelon()
        e.rows = dict(cob.rows)
        fix = []
        for v in fixed_prims:
            if e.add(pack(self.dif(v))):
                c = self.dif(v)
                a_comb = cob.solve(pack(self.phi1(c)))
                assert a_comb is not None
                a = a_comb
                if parity(a):
                    a ^= FULL
                assert self.cob(a) == self.phi1(c)
                fix.append([self.even(v), a])
        for entry, mu in zip(fix, self.dual_forms([self.dif(v) for v, _ in fix])):
            entry.append(mu)
        # independent classes in the image of Phi + 1
        e = Echelon()
        e.rows = dict(cob.rows)
        ran = []
        for v in prims:
            if e.add(pack(self.phi1(self.dif(v)))):
                ran.append([self.even(v)])
        for entry, mu in zip(ran, self.dual_forms([self.phi1(self.dif(v)) for v, in ran])):
            entry.append(mu)
        assert len(fix) + len(ran) == dim, (len(fix), len(ran), dim)
        for v, *_ in fix + ran:
            assert self.rel(self.dif(v)) == 0
        return dim, fix, ran

    def cocycle_prims(self, basis_vectors):
        """Primitives v with entries in the span of the given vectors and rel(dif v) = 0."""
        n = len(basis_vectors)
        images = []
        for bit in range(3 * n):
            v = [0, 0, 0]
            v[bit // n] = basis_vectors[bit % n]
            images.append(self.rel(self.dif(v)))
        out = []
        for comb_ in kernel(images):
            v = [0, 0, 0]
            xs = [0, 0, 0]
            for bit in range(3 * n):
                if comb_ >> bit & 1:
                    v[bit // n] ^= basis_vectors[bit % n]
                    xs[bit // n] ^= 1 << (bit % n)
            out.append((tuple(v), tuple(xs)))
        return out


def build(i):
    row = Row(i)
    # H: primitives in F_2^23
    all_prims = [v for v, _ in row.cocycle_prims([1 << k for k in range(N)])]
    dim_h, fix_h, ran_h = row.analyse(all_prims)
    # W: primitives in the Golay code
    golay_prims = row.cocycle_prims(BASIS)
    lookup = {}
    for v, xs in golay_prims:
        lookup[v] = xs
    dim_w, fix_w, ran_w = row.analyse([v for v, _ in golay_prims])
    return row, (dim_h, fix_h, ran_h), (dim_w, fix_w, ran_w)


def golay_coords(v):
    """Coordinates of a triple of Golay words in the basis, entry by entry."""
    from golay import solver
    solve = solver(BASIS)
    xs = []
    for m in v:
        x = solve(m)
        if x is None:
            x = solve(m ^ FULL)
            assert x is not None
        xs.append(x)
    return tuple(xs)


DATA = {i: build(i) for i in REAL_ROWS}


def emit(out_dir, header):
    def m3(t):
        return "(%d, %d, %d)" % tuple(t)

    out = [header, "import M23.Kit.BitCode", "", "namespace M23.Data", "open M23.Kit", ""]
    for i in REAL_ROWS:
        row, (dim_h, fix_h, ran_h), (dim_w, fix_w, ran_w) = DATA[i]
        out.append(f"/-- Row {i}: primitives of cocycles whose classes in `H¹par(P0)` are fixed by\n"
                   "conjugation, each with a vector `a` such that `Φ z + z` is the coboundary of `a`\n"
                   "and a linear form; the forms are dual to the classes. -/")
        out.append(f"def conjFixH{i} : List (M3 × Nat × M3) :=\n  ["
                   + ",\n   ".join(f"({m3(v)}, {a}, {m3(mu)})" for v, a, mu in fix_h) + "]\n")
        out.append(f"/-- Row {i}: primitives of cocycles `y` such that the classes of `Φ y + y` are\n"
                   "independent, with dual linear forms. -/")
        out.append(f"def conjRanH{i} : List (M3 × M3) :=\n  ["
                   + ",\n   ".join(f"({m3(v)}, {m3(mu)})" for v, mu in ran_h) + "]\n")
        out.append(f"/-- Row {i}, fixed classes in `W`: the primitives are the combinations of the basis\n"
                   "of the Golay code with the given coordinates. -/")
        out.append(f"def conjFixW{i} : List (M3 × Nat × M3) :=\n  ["
                   + ",\n   ".join(f"({m3(golay_coords(v))}, {a}, {m3(mu)})" for v, a, mu in fix_w)
                   + "]\n")
        out.append(f"/-- Row {i}, the image of `Φ + 1` on `W`, with primitives given by coordinates. -/")
        out.append(f"def conjRanW{i} : List (M3 × M3) :=\n  ["
                   + ",\n   ".join(f"({m3(golay_coords(v))}, {m3(mu)})" for v, mu in ran_w) + "]\n")
    out.append("end M23.Data")
    open(os.path.join(out_dir, "Conj.lean"), "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    for i in REAL_ROWS:
        row, (dim_h, fix_h, ran_h), (dim_w, fix_w, ran_w) = DATA[i]
        print("row", i, "H: dim", dim_h, "fixed", len(fix_h), "image", len(ran_h),
              "| W: dim", dim_w, "fixed", len(fix_w), "image", len(ran_w))
