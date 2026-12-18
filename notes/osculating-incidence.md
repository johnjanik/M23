# Excluding incidence by specialization

**Claim under the pointed model inputs.** If the osculating planes at
the two totally ramified marks meet the generic canonical curve in a
common point, the principal cusp in the normalized reduction must be
harmonic. Here “meet in a common point” allows arbitrary algebraic residue
extensions. Fix a place above 23 throughout.

Use the [canonical series lemma](canonical-degeneration.md), including its
external hypotheses. For the ordered polynomial basis v given there set

    Hₐ(z) = det(rows v(a), v′(a), v″(a), v(z)).

The two quadratic residue polynomials below are irreducible over F₂₃,
since 23 is −1 modulo both 4 and 3. Computing once in each quotient field
also checks its Frobenius conjugate. Run
`python3 scripts/achiral/incidence.py` from the repository root.

| Parameter b | Resultant of H₁ and H_b mod 23 | Monic gcd |
|---|---:|---|
| −1 | 0 | z²−16 |
| b²+1 = 0 | −9 | 1 |
| b²+b+1 = 0 | −6 | 1 |

The four-row jet determinant with last row v‴(a) is nonzero at both marks
in every case. The first three jets thus impose independent conditions.
The sections have degree six and nonzero constant term, so their binary
sextic homogenizations miss both infinity and zero. This includes every
cusp. Surjectivity of normalization excludes a hidden common point downstairs.
For b = −1 both roots ±4 are smooth unmarked points and the gcd is squarefree.
Thus the special common scheme has length two in this case.

## Why exclusion lifts

On the relative complete intersection, the four linear forms give a basis
of relative canonical sections by adjunction and the complete intersection
resolution. At each smooth marked section the bundle of jets through order
two has rank three over the DVR. Evaluation has a unit maximal minor by
the special computation (2 is invertible). Its kernel is a direct summand
of rank one and commutes with base change. Take the common zero scheme of
the two kernel lines on the projective model. It is proper, so its image
is closed. A nonempty generic fibre would force a nonempty special fibre.
This proves the claim without computing any generic resultant.

## Counting and the direction of implication

Take as input the exhaustion by distinct marked maps and the local types
in Le Lay's [pointed reduction data](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/HURWITZ_LOCAL_23.md).
Over the completion of Q(√−23), a closed point of the normalized integral
model with ramification e and residue degree f accounts for ef geometric
generic embeddings. The pairs are (1,1), (1,2), (2,2) in table order.
Hence at most one of seven has incidence. This counting step only needs
local multiplicities. Their available certification uses explicit models
and a coefficient algebra already split globally. We have not recovered
the local list from the bare branch classes.

A special common point can disappear on lifting. Existence uses the separate
[characteristic-zero harmonic reconstruction](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/HARMONIC_RECONSTRUCTION.md)
or the direct characteristic-zero calculation. Since exchange of the marks
preserves the incidence condition, the unique geometric point is Galois
fixed. The descent invariant is the characteristic-zero incidence condition.
The special position depends on a choice of place.
