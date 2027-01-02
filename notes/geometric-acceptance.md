# Geometric acceptance checklist at 23

**Rerun on 2 January 2027.** The explicit ordered model passes. The four-cycle
counterexample fails on four of the seven lifts. The joint fixed point and the orbit
partition are identical in the two records.
The [two-tail checks](#applying-the-checklist-to-the-two-pairs-of-tails)
pass for the local equations and for the labelled $M_{23}$ actions
on the generic tails and their Witt lifts. The four positive moment
checks use a single compiled Lean evaluation. The [inertia calculation](#inertia-at-infinity)
passes on all four characteristic-23 closures. The
[integral and special-fibre checks](#common-integral-model-and-special-map)
pass for the global normalization and the pointed affine presentation.
The invariant quotient on the centre needs a further inseparable
map. The mixed-characteristic tame disks and the framed lift remain open.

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

## Applying the checklist to the two pairs of tails

For each position keep the same central constants and marked branch.
For each tail, require a single labelling valid for all automorphisms,
verify the heptad relation on five-sets and exhibit an element with
$g^{253}\ne1$ in the Galois group **after** $t=T^n$. Compare the lifted
action on every sheet with its reduction. For a full geometric claim
also require the original formal base and both punctured restrictions.

| Check | Rerun and decision |
|---|---|
| 1. Match the statement | [two_tail_actions](../lean/M23/Monodromy/Result.lean) covers $(7,15)$ and $(8,14)$ at all five positions, over the geometric residue field of a common local domain. |
| 2. Inspect definitions | [ActionWitness](../lean/M23/Wewers/ActionWitness.lean) specifies the image, the relation, a preimage of $g_1$ and the action of the full automorphism group on the lifted roots. Its base is the fraction field of the Witt ring of the perfected parameter field. |
| 3. Establish joint satisfiability | [two_tails](../lean/M23/Wewers/TwoTails.lean) supplies the coefficient maps and scales. The auxiliary fields have degree 253. Each concrete fibre has 23 distinct simple roots. All four tests return true. |
| 4. Compare the intended object | [CentreAction](../lean/M23/Wewers/CentreAction.lean) transports interpolation to the splitting field. [power_preserves](../lean/M23/Wewers/PowerBaseChange.lean) transports the labels to the quotient sheets before recognition. The same labels mark the Witt lift. |
| 5. Detect a hidden conclusion | The polynomial order witness comes from rotating a ramified series. The tower of splitting fields forces a factor 5 in the actual group order. The element of order 5 suffices for recognition. Only afterward is the preimage of $g_1$ used to specify an involution. |
| 6. Test degeneracies | The Jacobian proof includes $y=0$. Both new quotient charts are formally étale even over zero. The moment test checks distinctness, nonzero centres, all recurrence denominators and all sorted tuples. |
| 7. Test redundant hypotheses | A 23-cycle has trivial 253rd power. The proof supplies the extra witness. The existing `at_jump_iff` and `fresh_obstruction` tests still detect incorrect residual marks. |
| 8. Run negative controls | [swapped_fails](../lean/M23/Monodromy/Negative.lean) rejects the transposition of labels 0 and 1 despite valid distinct roots. The lost zero modulo $23^2$, swapped boundary and both cyclic Frobenius actions still fail. |
| 9. Audit axioms and assumptions | The [58 monodromy guards](../lean/M23/Monodromy/Audit.lean) separate 51 standard-axiom results from the seven theorems using `checked_moments`. The [Wewers guards](../lean/M23/Wewers/Audit.lean) still pass. |
| 10. Check downstream use | [Recognition](../lean/M23/Monodromy/Recognition.lean) supplies both premises of `recognize_lift`. Descending to the original disks, matching boundaries, `Descent.patching`, `Descent.algebraize` and `Reduction` remain open. The local count stays conditional. |

The [independent replay](../scripts/tails/marked_moments.py) recomputed all
80,730 sorted moments and ten updates for each tail. In the transposed
`prim7` fibre it found the seed $(5,20,11,2,17)$ at $(1,1,1,1,1)$. The
Lean kernel proves that the second coordinate 20 rules out a scalar seed.
This is a failure of that labelling. The group of the underlying polynomial
does not change. The earlier Frobenius counterexample above concerns a
different set of seven points.

## Inertia at infinity

Accept a jump only after choosing a place of the actual splitting field
and checking the valuation-ring congruences on both sides of the proposed
break. Keep the quotient, its closure and the later mixed-characteristic
disk distinct. The [proof guide](inertia-at-infinity.md) lists the
four rows and the Lean entry points.

| Check | Rerun and decision |
|---|---|
| 1. Match the statement | [`inertia_at_infinity`](../lean/M23/Wewers/InfinityResult.lean) quantifies over every tail and algebraically closed field of characteristic 23. The only choices constructed are local to that tail. |
| 2. Inspect definitions | [`Infinity.lower`](../lean/M23/Wewers/InfinityPlace.lean) tests every integral element. `Ramification.lower_iff` identifies the test with membership of each difference in the $(r+1)$st power of the maximal ideal. |
| 3. Establish joint satisfiability | `quotient_place` supplies the fraction field and unique normalized pole. [`infinity_chart`](../lean/M23/Wewers/InfinityEmbed.lean) puts all 23 roots into one Laurent field. An order-one element belongs to the splitting field itself. |
| 4. Compare the intended object | [`square`](../lean/M23/Wewers/InfinitySquare.lean) compares every quotient function with its image on sheet zero. [`labelled_inertia`](../lean/M23/Monodromy/Infinity.lean) identifies the normalizer using the global labelling of the lifted action. |
| 5. Detect a hidden conclusion | The proposed $s$ sets the rescaling exponent. The [root calculation](../lean/M23/Wewers/InfinityRoots.lean) proves separability of the rescaled equation. The actual [automorphisms](../lean/M23/Wewers/InfinityAction.lean) prove the order and depth. No ramification data are hypotheses of the main theorem. |
| 6. Test degeneracies | The leading term of the derivative vanishes in characteristic 23. The next term is nonzero in all four cases. Distinct lifted leading coefficients distinguish the sheets. |
| 7. Test redundant hypotheses | The local order 253 and the filtration hold before global group recognition. [`tame_index_forced`](../lean/M23/Wewers/InfinityIndex.lean) independently excludes index one using the quotient exponents and the conductor formula. |
| 8. Run negative controls | `Ramification.exact_jump` moves sheet zero to sheet one, passes at $s$ and fails at $s+1$. The [tame character](../lean/M23/Wewers/InfinityCharacter.lean) has kernel exactly the first wild group. The four-cycle Frobenius counterexample still fails on four lifts. |
| 9. Audit axioms and assumptions | [131 additional guards](../lean/M23/Monodromy/InfinityAudit.lean) include the shared root enumeration. Only `labelled_inertia` among the new results depends on `checked_moments`. |
| 10. Check downstream use | `Ramification.differents` equates the quotient exponent with the Artin sum in the same chart. The numerical genus check is separate. [The common model](integral-special-map.md) uses both pointed closures on the same residue field. |

## Common integral model and special map

**Acceptance rule.** Exhibit one complete DVR before using any of the
scales. Require an actual witness of each marked fibre. For each
normalization, check the field as well as the integral equations.
For the special map, check the overlap isomorphisms on the same finite
charts used to give the actions. Preserve both projections and both
ordered wild orbits. The [construction](integral-special-map.md) records
the formulas. Require compatibility on every normalized function,
a genuine map of completed rings and an identification of the two
chosen generators. Check all closed points on the pointed charts.
Keep the fixed ring distinct from the target pullback whenever the
central map has a purely inseparable part.

| Check | Rerun and decision |
|---|---|
| 1. Match the statement | [`global_models`](../lean/M23/Monodromy/GlobalResult.lean) chooses one complete DVR, uniformizer and system of roots before all five positions. Both pairs of pointed closures use the same marked subgroup. |
| 2. Inspect definitions | [`FiniteAtlas`](../lean/M23/Wewers/GlobalCompletionAtlas.lean) normalizes every chart inside one degree-253 field. [`Compared`](../lean/M23/Wewers/GlobalCompare.lean) requires a tensor isomorphism and the evaluation formula on every pure tensor. |
| 3. Establish joint satisfiability | The [DVR](../lean/M23/Wewers/IntegralDVR.lean), [auxiliary model](../lean/M23/Wewers/GlobalAuxiliary.lean) and [pointed presentation](../lean/M23/Wewers/GlobalPointed.lean) are constructed. Both pointings come from the actual labelled closures. |
| 4. Compare the intended object | [Both nodes](../lean/M23/Wewers/GlobalNode.lean) and [both products of eleven disks](../lean/M23/Wewers/GlobalCompletionSplit.lean) use the global integral closure. [Generator transport](../lean/M23/Wewers/GlobalLabel.lean) sends the transformations on these disks to the specified horizontal element and $G_2$. |
| 5. Detect a hidden conclusion | [Descent](../lean/M23/Wewers/GlobalDescent.lean) and [node generation](../lean/M23/Wewers/GlobalGeneration.lean) prove the comparison. The [central order](../lean/M23/Wewers/GlobalCentral.lean) is the localization over the vertical prime. [Reduction](../lean/M23/Wewers/GlobalResidue.lean) intertwines the actions on all its elements. |
| 6. Test degeneracies | [Stalks](../lean/M23/Wewers/GlobalRegular.lean) are DVRs off the 80,640 ordinary source nodes. There are [887,040 distinct wild marks](../lean/M23/Wewers/GlobalFlags.lean) and [5,100,480 primitive tame marks](../lean/M23/Wewers/GlobalFiniteMarks.lean) of class $2A$. No finite branch on the new tail. |
| 7. Test redundant hypotheses | The auxiliary comparison uses no Mathieu moment input. The proof of [`global_pointed`](../lean/M23/Wewers/GlobalPointed.lean) uses two explicit pointings. The final theorem supplies both. The earlier unbounded scale assumption is excluded. |
| 8. Run negative controls | [Holding a wild label fixed](../lean/M23/Wewers/GlobalControl.lean) fails on $X$. [The fixed element](../lean/M23/Wewers/GlobalQuotient.lean) $(z^{11},0)$ is outside the target pullback, although its 23rd power lies in it. The four-cycle fails on four lifts. |
| 9. Audit axioms and assumptions | [315 additional guards](../lean/M23/Monodromy/GlobalAudit.lean) check the new results. Only `global_models` among them depends on the existing moment evaluation. There are no new axiom declarations or contradiction candidates. |
| 10. Check downstream use | The two characters and [logarithmic differential](../lean/M23/Wewers/GlobalCharacter.lean) agree on the induced charts. The [target](../lean/M23/Wewers/GlobalProperTarget.lean) and [finite chart](../lean/M23/Wewers/GlobalValuative.lean) valuative tests pass. The presentation is in rings and gluing maps. A bundled scheme theorem and the [framed lift](../THINGSTODO.md) are outside these checks. |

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
[inventory](../scripts/geometric/Inventory.lean) found 10,550 distinct
declarations, including 7,406 theorem entries with generated helpers.
Of those, 1,444 had no outer binders and the contradiction search found
nothing in 5,955. The same seven generated impossible branches were
reviewed at [712d2ca](https://github.com/johnjanik/M23/tree/712d2ca31589b64ac6eae049eb25346c88ec5854).
All 1,445 direct guards passed. Relative to the
[local integral model](https://github.com/johnjanik/M23/commit/59170354df86f3988946fef8832a0708cc138ca3),
the net changes are 1,341 declarations and 719 theorem entries.
The reviewed list and search settings are unchanged.

| Scope | Declarations | Theorem entries | Direct guards | Compiled evaluations used |
|---|---:|---:|---:|---:|
| Geometric | 614 | 409 | 66 | 0 |
| Wewers | 4,395 | 2,908 | 957 | 0 |
| Monodromy including MarkedMoments | 241 | 143 | 40 | 1 |
| Full project | 10,550 | 7,406 | 1,445 | 7 |

The [inventory check](../scripts/geometric/audit_inventory.py) pins the
ten compiler-dependent theorem names for the marked moment calculation,
along with its generated axiom. On separate copies of the inventory,
the checker rejected both an unexpected dependency on that evaluation
in `Global.compare` and a new contradiction candidate in that theorem.
Neither change was present in the real inventory.
The contradiction search uses fuel eight with decision evaluation disabled.
It can miss inconsistencies. The explicit field, sheet and action witnesses
supply positive evidence for the generic result.
