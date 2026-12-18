# The marked 23-torsion differences

## Result relative to the marked-model inputs

Let X be a smooth genus-four quotient in the passport, A and B the two
totally ramified points and ξ = [A−B]. The map gives 23ξ = 0, and ξ is
nonzero because a principal difference of distinct points would make X
rational. Over an algebraic closure put

    S = { k = 1,…,11 | kξ lies in X−X }.

Using the [pointed model hypotheses](canonical-degeneration.md), the
[local multiplicities](osculating-incidence.md) and the identification of
Le Lay's marked characteristic-zero example, we obtain **S = {1,3} on the
harmonic lift and S = {1} on the other six**. Including zero, the two
intersections of the cyclic subgroup with the difference variety have
cardinalities five and three. This statement concerns geometric points,
not scheme multiplicities.

## Detecting differences by base points

For 1 ≤ k ≤ 22 put L = O(k(A−B)) and M = ω ⊗ L. In characteristic zero,
Riemann–Roch gives h⁰(M) = 3 since L is nontrivial of degree zero. At P,

    h⁰(M(−P)) = 2 + h⁰(L⁻¹(P)).

Thus P is a base point exactly when kξ = [P−Q] for some Q. This tests
all geometric points at once. On the relative models use the same line
bundle, since both marked sections are Cartier. We compute h⁰ = 3 also
on each special fibre. The integral sections form a free rank-three
module over the DVR and reduce injectively modulo the uniformizer into
the special sections by the uniformizer exact sequence. Equal dimensions
make this an isomorphism. The base locus of their evaluation is proper,
so an empty special base locus excludes any generic base point.
No identification of the singular Jacobian with the generic one is used.

## The finite linear calculation

Use the coordinates, frames and bases v of the canonical series lemma.
Write R = ((z−b)/(z−1))ᵏ. On the normalization a twisted section is fR
times the frame, with f a polynomial of degree at most six. R cancels
the twist in the trivialization, so its marked zero and pole do not
supply base points. Vanishing of the section upstairs is vanishing of
the homogenized sextic f, including at infinity.

At the principal cusp divide by the canonical section P from the lemma.
Its coefficient in the sextic frame is a unit there. Membership of fR/P
in the completed local ring is determined modulo the conductor wᶜ,
where w = 1/z. For E₈ the ratios v/P have distinct orders 6,5,3,0
and span the four-dimensional local ring modulo w⁸. For A₆ the last
three ratios have orders 4,2,0 and span the ring modulo w⁶. This follows
from the semigroup counts and independence by leading orders. Thus for
some linear combination h of the corresponding basis polynomials, require
the highest c coefficients (starting at degree 6+k) of

    f(z)(z−b)ᵏ − h(z)(z−1)ᵏ

to vanish. At A₂ the frame dz/z² is a generator, so the remaining
condition is (fR)′(0) = 0. This is exactly the conductor-two condition.

Run `python3 scripts/achiral/spectrum.py` with SymPy 1.14. The script
expands the equations over F₂₃ in the residue power basis, checks that
projection to f is injective, and computes three sections over each
residue field. It multiplies these binary sextics by all quintics. Full
rank 12 in degree eleven rules out even a geometric common zero, since
evaluation there would annihilate the span. In the exceptional cases the
rank is 11 and the indicated linear factor divides every sextic. The span
is then the entire degree-eleven part of that linear ideal, ruling out
additional zeros or multiplicity. All ranks below are over the residue
field. Both signs were run separately.

| b | k with rank 11 | Corresponding base point z | All other nonzero k |
|---|---|---|---|
| −1 | 1, 3, 20, 22 | 1, 3, −3, −1 | rank 12 |
| b² = −1 | 1, 22 | 1, b | rank 12 |
| b²+b+1 = 0 | 1, 22 | 1, b | rank 12 |

These are 66 systems covering the three residue types. In particular the
special base points ±3 differ from the common osculating zeros ±4.

## Positive witnesses in characteristic zero

The marks themselves realize ±ξ. For 3ξ run
`python3 scripts/achiral/witness.py`. It uses the rational and √−23
coefficients of the degree-one component in the [canonical model and marked
point records](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/tree/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/data)
and the two linear forms in Le Lay's paper. It checks the implicit
first and second jets at both marks over Q[s]/(s²+23). On the common
line the homogeneous quadratic has two distinct roots and divides the
cubic. The omitted chart point is checked by the leading coefficient.
Neither mark lies on the line. Thus with common divisor E of degree two
the sections have divisors 3A+E+D and 3B+E+C for residual points D,C.
Taking their ratio gives [C−D] = 3ξ, and reversing the ratio gives −3ξ.

This positive calculation uses one generic model. Its identification
as a smooth marked cover is taken from Le Lay, not certified by the
jet script. The exclusions use no generic equations beyond the external
pointed-reduction inputs. In particular a special base point alone was
never used to infer its lift.
