"""Compute the image of fixed Golay classes modulo ambient norms.

Run python3 gen/achiral_tate.py from lean/. This finite calculation uses
the same row and cocycle conventions as conj.py. It is separate from Lean.
"""
from conj import BASIS, DATA, Echelon, N, REAL_ROWS, pack


def rank(vectors):
    e = Echelon()
    for v in vectors:
        e.add(v)
    return len(e.rows)


def check(i):
    row, (dv, fixed_v, ran_v), (dw, fixed_w, ran_w) = DATA[i]
    # Work before quotienting by coboundaries. A basis for P0 is e_j + e_last.
    even = [(1 << j) ^ (1 << (N - 1)) for j in range(N - 1)]
    boundaries = [pack(row.cob(a)) for a in even]

    def cycles(basis):
        return [row.dif(v) for v, _ in row.cocycle_prims(basis)]

    v, w = cycles(even), cycles(BASIS)
    norms = [pack(row.phi1(z)) for z in v]
    golay = [pack(z) for z in w]
    fixed = [pack(row.dif(p)) for p, _, _ in fixed_w]
    base = rank(boundaries)
    total = boundaries + norms
    rv = rank(total) - base
    rw = rank(boundaries + [pack(row.phi1(z)) for z in w]) - base
    # Quotient rank and image rank computed separately, with no duality input.
    quotient = rank(total + golay) - rank(boundaries + golay)
    intersection = rv - quotient
    image = rank(total + fixed) - rank(total)
    assert rank(boundaries + list(map(pack, v))) - base == dv == 8
    assert rank(boundaries + golay) - base == dw == 4
    assert rank(boundaries + fixed) - base == len(fixed_w)
    assert rank(boundaries + golay + fixed) == base + dw
    assert rv == len(ran_v) == dv - len(fixed_v)
    assert rw == len(ran_w) == dw - len(fixed_w) == quotient
    assert intersection == 2
    assert image == len(fixed_w) - intersection == int(i == 1)
    print(f"row {i}: rank on V/W={quotient}, intersection={intersection}, "
          f"Tate(V)={dv-2*rv}, Tate(W)={dw-2*rw}, image={image}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    for index in REAL_ROWS:
        check(index)
