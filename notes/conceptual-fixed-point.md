# A geometric test for the fixed Mathieu cover

**Result with explicit model inputs.** On the seven marked genus-four
quotients in the passport (2A,23A,23B), set ξ = [A−B] for the two total
ramification points. Test whether 3ξ is a difference of two points.
The test is independent of the order of A,B and has exactly one positive
geometric instance under the inputs below. It therefore defines a rational
Hurwitz point. The stronger computation determines the full intersection
of the cyclic subgroup with X−X.

| Geometric points | Multipliers modulo sign | Size including zero |
|---|---|---:|
| Harmonic lift | 1, 3 | 5 |
| Other six lifts | 1 | 3 |

## Argument

1. **Existence over characteristic zero.** On one known marked model the
   two osculating sections have divisors 3A+E+D and 3B+E+C. Here E has
   degree two. Their ratio gives 3ξ = [C−D]. The independent exact check
   in [witness.py](../scripts/achiral/witness.py) uses Le Lay's coefficients.
   The verification that the model belongs to this Hurwitz problem is external.
2. **Exclusion at 23.** Fix a place above 23. The normalized local models
   account for 1+2+4 lifts. The [canonical series lemma](canonical-degeneration.md)
   recovers the unknown coefficient by the impossible local orders 7 and 5.
   On the last two types the [osculating determinants](osculating-incidence.md)
   have nonzero resultant. Independently, the [twisted canonical calculation](torsion-spectrum.md)
   excludes every extra torsion difference on those types, and all except
   ±3 on the first. Properness carries these exclusions to the generic fibre.
   Either exclusion argument suffices when paired with its own generic test.
3. **Descent.** Galois transport preserves the difference variety and
   transports ξ up to sign. It preserves the generic test even if it moves
   the place at 23. Every conjugate of a witness must pass that same test
   and hence belong to the single remaining slot. This proves fixedness.
   For the fine Hurwitz scheme it gives a rational moduli point. Passage
   to a cover uses the usual centerless moduli theory.
4. **Comparison.** The triple identification in Janik's paper matches this
   point with row 1 using the published model. The signature, disconnected
   real locus and exceptional real Tate image are consistent with the test.
   None is used to transport a chosen complex conjugation through Galois.

## Proof boundaries

| Statement | Status and source |
|---|---|
| Seven rows and mirror permutation | Lean, M23.Passport and M23.Achiral. Interpretation as complex points uses HurwitzData. |
| Pointed degenerations, local degrees, and identification of the generic example | External model certificates in [Le Lay's repository](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/tree/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75). |
| Dualizing series and special-to-generic exclusions | Written arguments under the model hypotheses, with exact SymPy checks. |
| Generic incidence and multiplier 3 | Le Lay's criterion, with one positive model rechecked here. |
| All other multipliers | Explicit rank tests on the three reductions, including both signs. |
| Fixed K-point descends to Q | Lean, Mathieu.FixedPoint.descends, for any Galois extension K/Q. |
| Unique rational witness | Lean, Mathieu.FixedPoint.unique_rational_witness, conditional on a labelling by local slots, invariance, existence and exclusion. |
| Real Tate image dimensions 0,1,0 | Lean conditional on the row-1 intersection dimension, checked separately in Python. |
| Other six form one orbit | External theorem of [Huang et al., §3.7](https://arxiv.org/abs/2608.08538v2). Uniqueness of a positive witness alone does not prove transitivity on the complement. |

In the Lean application L denotes the Hurwitz algebra and K can be an
algebraic closure of Q. The equivalence with the seven slots is only a
bijection of sets. No equivariance of the local labels is required.
The geometric data are arguments, not new axioms. There is no formal
construction here of the Hurwitz algebra or the relative models.

## Reproduce from the repository root

Use Python with SymPy 1.14 and the pinned Lean toolchain. On a fresh
checkout fetch the Mathlib cache with `cd lean && lake exe cache get`
in a subshell before building.

```sh
set -e
for test in canonical incidence spectrum witness; do
  python3 "scripts/achiral/$test.py"
done
python3 lean/gen/achiral_tate.py
(cd lean && lake build)
```

## What remains unexplained

The local multiplicities used here are known through models whose
coefficient algebra already exhibits the global splitting. The argument
replaces the six generic exclusions by a special-fibre calculation. It
does not derive the list of reductions from the abstract branch tuple.
The next geometric problem is to recover that local enumeration from
admissible tail and gluing data before computing any coefficient fields.
A separate open problem is to construct a comparison between the
exceptional torsion differences and the real Golay norm quotient.
