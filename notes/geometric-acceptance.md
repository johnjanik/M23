# Geometric acceptance checklist at 23

**Rerun on 2 January 2027.** The explicit ordered model passes. The four-cycle
counterexample fails on four of the seven lifts. The joint fixed point and the orbit
partition are identical in the two records.

## Rule for a supplied patch

Fix the setting of [the model comparison](geometric-compatibility.md). Use one
prime $q$ over 23, $\pi^4=-23$, $i^2=-1$, the ordered base fixing $\pi^2$,
a realization $R$, a labelling $e$ of the seven algebra maps and the supplied
patch $D$. Keep all of them fixed during these two tests.

1. **Marked agreement.** For every position $j$ and choice $t$, evaluate
   `Marked` on $e^{-1}(D.\mathrm{patch}(j,t))$ and check the value at position
   $j$. For an existing `Reduction`, compare its `value` on every point with the
   normalized chart using `reduction_iff`.
2. **Frobenius on the seven lifts.** Require
   `∀ x : Points, D.frob (D.frob x) = x`. Check both lifts of each double
   position separately. Evaluating the square on the five positions loses the
   information this test needs.

[Acceptance.lean](../lean/M23/Geometric/Acceptance.lean) defines `Accepted` as
the conjunction. Under the prime and root hypotheses, `accepted_iff` proves
that this is equivalent to marked agreement together with
`Nonempty (AtPlace q π D e)`. Use `c.toCompatible` for joint descent.
The test concerns the induced permutation. It imposes no order-two requirement
on a field automorphism on the entire splitting field.

This condition belongs to this ordered arithmetic model. The general
[PatchData](../lean/M23/LocalTails.lean) still describes the combinatorial
count. The weaker [Compatible](../lean/M23/Geometric/JointDescent.lean)
does not constrain a prime or ordering field.

## What the counterexample changes

With the local labelling fixed, [the exhaustive check](../scripts/geometric/check_frobenius.py)
tried all $7! = 5040$ Frobenius permutations. The five positions force the maps
on three singleton fibres. The two bijections between double fibres leave
$2!\cdot 2! = 4$ possibilities. All four commute with inertia $I=(3\ 4)(5\ 6)$.
Squaring to the identity forces those bijections to be mutual inverses.

| Frobenius in local labels | Marked transport | Square on points | Group with I | Decision |
|---|---|---|---|---|
| (1 2)(3 5)(4 6) | Pass | Identity | Klein four | Accept |
| (1 2)(3 6)(4 5) | Pass | Identity | Klein four | Accept |
| (1 2)(3 5 4 6) | Pass | I | Cyclic of order four | Reject |
| (1 2)(3 6 4 5) | Pass | I | Cyclic of order four | Reject |

For example, the third permutation takes $3$ to $5$ and then to $4$.
The second step brings the position back and leaves the point on the other
lift. [NegativeControl.lean](../lean/M23/Geometric/NegativeControl.lean)
constructs this record with the same choices, tags, values and inertia as
the accepted one. `acceptance_regression` proves that both records occur in
one test at the same prime with the same labelling. The rejected one has
no ordered arithmetic realization there.

All four permutations give exactly the joint fixed set $\{0\}$ and orbits
$\{0\},\{1,2\},\{3,4,5,6\}$. The Lean theorem `twist_effect` proves equality
of the fixed sets and the entire orbit relation under the twist. The
counterexample invalidates the inference from these counts or from position
transport to an ordered decomposition action. It leaves `harmonic_unique`,
`local_orbit` and the descent result for the accepted model intact.

In a **separate** test, changing the labelling of the good action preserves
the square test in all 5,040 cases. Each of the seven rows is the singleton
720 times. Local index 0 becomes Janik row 1 through the
[degree-one model and loop comparison](geometric-branch-cycles.md).
The square test alone cannot select a row.

## Ten acceptance checks

| Check | Rerun and decision |
|---|---|
| 1. Match the intended statement | The result concerns the ordered image on seven points at a specified prime. It makes no general claim about Frobenius at other primes. |
| 2. Inspect definitions | `Marked` uses evaluated forms and an invertible denominator. `AtPlace` requires actual inertia and arithmetic Frobenius fixing the ordered base. |
| 3. Establish joint satisfiability | `acceptance_regression` supplies one common prime, realization and labelling with both a positive and a negative record. |
| 4. Compare the intended object | Both required checks above pass for the explicit patch. The negative record passes marked agreement and fails the pointwise square test. The identification with the Hurwitz scheme remains external. |
| 5. Detect a hidden conclusion | The chosen algebra already contains a rational factor. Descent for its degree-one record does not derive existence from branch classes alone. |
| 6. Test degeneracies | Holding the core fixed exposes the four-cycle. Varying the labelling separately exposes the freedom to move the singleton. |
| 7. Test redundant hypotheses | Commutation with inertia holds in all four cases. Requiring a particular Frobenius lift would exclude the other valid lift. |
| 8. Run negative controls | Both cyclic actions fail. In a temporary Lean mutation, checking only `pos (p (p j)) = pos j` in `squareTest` made `test_lifts` fail as expected. |
| 9. Audit axioms and assumptions | The 66 geometric guards pass. All 614 geometric declarations, including 409 theorem entries, use only standard Lean dependencies. |
| 10. Check downstream use | [ModelDescent](../lean/M23/Geometric/ModelDescent.lean) applies `rational_row_one` with the degree-one registration. [HurwitzComparison](../lean/M23/Geometric/HurwitzComparison.lean) explicitly states the inputs needed to transfer the result. |

## Applying the checklist to affine patching

For a proposed [Wewers chart](wewers-affine-patching.md), fix both projection
maps and the overlap isomorphism throughout. Require equality after restriction
on every section. In a coefficient-adic family also check that the maps on
the closed fibre use the specified boundary identification and that both
components reduce as claimed modulo every power of the coefficient parameter.

- [Positive controls](../lean/M23/Wewers/Example.lean) verify nonzero
  charts, overlap, source and positive-order thickenings at 23. The
  [coefficient-adic test](../lean/M23/Wewers/AdicExample.lean) applies the
  lifted boundary theorem and proves the cardinality $23^n$ at level $n$.
- [Negative control](../lean/M23/Wewers/Split.lean) transposes the two
  completed sheets. An abstract algebra isomorphism survives. The same
  pair of marked idempotents fails the overlap equation, and no map
  preserves both original projections. Thus abstract isomorphism alone
  cannot certify a marked gluing.
- The 64 [Wewers guards](../lean/M23/Wewers/Audit.lean) pass. All 322
  declarations in those modules, including 192 theorem entries, use only
  standard Lean dependencies. The examples test affine constructions.
  They supply no geometric identification of the two Mathieu tails.

## Reproduction and limits

Use Lean 4.36.0, the pinned Mathlib dependencies, Python 3.10 or newer with
assertions enabled and [Le Lay's data at 3f6ab4b](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/tree/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75).
Run from the repository root.

```sh
(cd lean && lake exe cache get)
bash scripts/geometric/run_checklist.sh /path/to/frontier-math-m23-cover-investigation
```

Without external files, `(cd lean && lake build)` checks the Lean proofs,
and `python3 scripts/geometric/check_frobenius.py` reproduces both enumerations.
The full script also checks the algebra, the reduced forms, the branch scaling,
the normalization maps and the 21 recorded loops. The source comparison uses
pinned digests. The checks do not rerun analytic continuation or construct
a global Wewers lift of the Mathieu cover.

The full build passed with module-system import warnings. The
[inventory](../scripts/geometric/Inventory.lean) found 6,236 distinct declarations
in the default build, including 4,547 theorem entries with generated helpers.
Of these, 1,224 had no outer binders, 3,316 gave no contradiction and seven
were generated impossible branches already reviewed at
[712d2ca](https://github.com/johnjanik/M23/tree/712d2ca31589b64ac6eae049eb25346c88ec5854).
The prior 5,914 declaration records and 4,355 theorem records were unchanged.
The project's six documented compiled evaluations remain confined to older
results. The [inventory check](../scripts/geometric/audit_inventory.py)
flags additional dependencies and unreviewed contradiction candidates.
A bounded search with fuel eight and decision evaluation disabled can miss
inconsistency. The explicit witnesses supply the positive evidence for this model.
