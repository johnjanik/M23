# Completing the Wewers lift for the Mathieu tails

**Next proof** — §3, lift the full tame covers over the original formal disks. [Section 2](#2-construct-a-common-integral-model-and-the-special-map) is verified in the affine presentation. The [combined theorem](lean/M23/Monodromy/GlobalResult.lean) constructs the common DVR, the auxiliary normalization and the pointed special map at all five positions.

**Finish line** — For every marked position, construct a stable three-point $M_{23}$-cover for each admissible frame. Prove that specialization recovers the frame, that the framed lift is unique up to marked equivariant isomorphism, and that the correspondence respects the Galois action. Then construct the geometric inputs to the ordered seven-point count.

## Starting point

At [686cba6](https://github.com/johnjanik/M23/commit/686cba664ed0dc5cc09d707a002151df6fe97bd5) the following pieces are available.

- [`Tail.two_tails`](lean/M23/Wewers/TwoTails.lean) constructs the common central data, auxiliary equations and completed degree-23 tame quotients.
- [`Tail.two_tail_actions`](lean/M23/Monodromy/Result.lean) identifies the generic groups and the actions on the lifted roots. The lift is over the fraction field of Witt vectors of a **perfected** function field. Its proof uses [one compiled moment check](notes/tail-monodromy.md).
- [Affine patching](notes/wewers-affine-patching.md) constructs compatible pairs and proves recovery and uniqueness under explicit hypotheses on a chart.
- [`FramedLifts.lean`](lean/M23/FramedLifts.lean) proves the consequences of geometric descent. The fields `Descent.patching` and `Descent.algebraize` still require constructions.

Follow [Wewers, §§2.2 and 4.2, especially Theorem 4.5 and map (23)](https://arxiv.org/pdf/math/0205026#page=33). The scope here is the Mathieu case. Section 3 needs the pointed closures of §1 and the common model of §2. The two boundary comparisons in §4 must use the same central model and group identification. Sections 5–7 consume their results in order.

## 1. Prove inertia and jumps at infinity

Work over an algebraically closed field $k$ of characteristic 23. Use the [factored quotient equations](lean/M23/Wewers/TailEquations.lean) and [finite branch calculations](lean/M23/Wewers/TailPoints.lean). The table records the proved local data on the degree-23 quotients. The genus column gives the input to the numerical Riemann–Hurwitz check.

| Tail | Genus | Source uniformizer | Finite different | Different at infinity | Lower jump $s$ | Upper jump |
|---|---:|---|---:|---:|---:|---:|
| `prim7` | 0 | $1/x$ | 8 | 36 | 7 | $7/11$ |
| `prim8` | 1 | $x/y$ | 8 | 38 | 8 | $8/11$ |
| `new14` | 3 | $x^3/y$ | 0 | 50 | 14 | $14/11$ |
| `new15` | 4 | $y/x^2$ | 0 | 52 | 15 | $15/11$ |

- [x] [`quotient_place`](lean/M23/Wewers/InfinityResult.lean) constructs the function field with its unique normalized pole. [`normalized_pole`](lean/M23/Wewers/InfinityValuation.lean) gives the orders, and [`completed_pole`](lean/M23/Wewers/InfinityLocalRing.lean) computes the derivative and different in the listed parameter.
- [x] [`finite_critical_count` and `degree_check`](lean/M23/Wewers/InfinityFinite.lean) verify the finite support and $2g-2=-46+\delta_{\rm fin}+\delta_\infty$ numerically. [`finite_different`](lean/M23/Wewers/InfinityDivisor.lean) gives exponent one at each critical point. An independent cohomological genus computation remains outside this check.
- [x] [`inertia_at_infinity`](lean/M23/Wewers/InfinityResult.lean) constructs a place in the actual splitting field, proves decomposition equals inertia and gives the complement. [`labelled_inertia`](lean/M23/Monodromy/Infinity.lean) identifies the group with $N_{M_{23}}(P)$ in the lifted labelling.
- [x] [`groups`](lean/M23/Wewers/InfinityFiltration.lean) computes $I_0=P\rtimes H$, $I_1=\cdots=I_s=P$, $I_{s+1}=1$, $|P|=23$ and $|H|=11$. The [character](lean/M23/Wewers/InfinityCharacter.lean) has kernel $P$. [`tame_index_forced`](lean/M23/Wewers/InfinityIndex.lean) cross-checks the result using $m\mid11$ and $\delta_\infty=22+22s/m$.

**Acceptance** — [`Ramification.exact_jump`](lean/M23/Wewers/InfinityResult.lean) exhibits an element moving sheet zero to sheet one that passes the congruence at $s$ and fails it at $s+1$. The [checklist](notes/geometric-acceptance.md#inertia-at-infinity) records the proof dependencies and outstanding geometric work.

## 2. Construct a common integral model and the special map

[Lean entry point](lean/M23/Monodromy/GlobalResult.lean) · [Construction and limits](notes/integral-special-map.md) · [Acceptance](notes/geometric-acceptance.md#common-integral-model-and-special-map)

- [x] Construct $R=W(k)[\varpi]$ with $\varpi^{18480}=-23$, prove completeness, the residue identification and fraction-field degree, and produce the three roots of unity. Use $\lambda_s=\varpi^{840/s}$ at all four conductors. The [DVR obstruction](lean/M23/Wewers/IntegralScales.lean) rules out the old unbounded root requirement.
- [x] Give the [marked target](lean/M23/Wewers/IntegralNodeGlobal.lean) in projective coordinates with four affine charts. Check sections, flat charts, reductions and exact node thicknesses. Normalize the [22 wild sections](lean/M23/Wewers/IntegralBranch.lean), including the denominator, and [both completed node branches](lean/M23/Wewers/IntegralNormalization.lean) in their Kummer fields.
- [x] Identify the [central special map](lean/M23/Wewers/IntegralCentralFibre.lean) $z\mapsto z^{253}$, compute the logarithmic differential, its two orders, signed residues and ordered wild classes. Establish the common inertia, generation, intersection, complementary characters and marked graph for the [two pointed closures](lean/M23/Wewers/IntegralMatchPointed.lean).
- [x] Construct the [special map in affine charts](lean/M23/Wewers/IntegralSpecial.lean) at each position. Glue the translates using actual valuation rings, finite crossing algebras and localized transition isomorphisms. Check equivariance on the shared central open and agreement with the target projection.
- [x] Construct the [finite normalization in a single field](lean/M23/Wewers/GlobalCompletionAtlas.lean). Identify the normalized functions on the three overlaps, the [two completed nodes](lean/M23/Wewers/GlobalNode.lean) and the [eleven completed disks over each wild mark](lean/M23/Wewers/GlobalCompletionSplit.lean). The comparisons specify the images of rational functions.
- [x] Match the [two deck generators](lean/M23/Wewers/GlobalLabel.lean) to the marked inertia subgroup. Transport them on the same disks and both node rings. Identify the [actual central reduction](lean/M23/Wewers/GlobalResidue.lean) and its action, the reciprocal character and the logarithmic differential on the induced charts.
- [x] Verify [the pointed curves](lean/M23/Wewers/GlobalPointed.lean) in the affine presentation. Check the stalks and their completions, regularity off the nodes, incidence, marking, stability and the full branch locus of the closures. The primitive finite inertia is $2A$. The new tail has no finite branch. The [crossing quotient](lean/M23/Wewers/GlobalQuotient.lean) retains the inseparable step.
- [x] Check unique valuative extension on the [projective target](lean/M23/Wewers/GlobalProperTarget.lean) and [finite source charts](lean/M23/Wewers/GlobalValuative.lean). The same proofs apply with both smoothing parameters zero.

**Scope of §2.** The verified objects use coordinate rings, principal-open isomorphisms and marked ideals. This is the chart presentation of Wewers §2.2, Definitions 2.13–2.14, for both pairs $(7,15)$ and $(8,14)$. A separate translation to bundled Mathlib schemes and a scheme-level properness theorem are outside this presentation. The special map does not supply the mixed-characteristic $M_{23}$-cover.

## 3. Lift the full tame covers over the original formal disks

- [ ] For each tail take the formal open $D_j$ corresponding to the tail minus its attaching node. Construct the tame lift of the **full** residual $G$-cover there, for instance by lifting the finite étale cover off the marked branch and extending over the tame section. Prove existence and uniqueness with the marking.
- [ ] Prove the $G$-action, quotient by $G$, and recovery of the [completed degree-23 chart](lean/M23/Wewers/TailCompletion.lean) by the point stabilizer. Verify the primitive tame index 2 and absence of finite branch on the new tails. Check reduction and compatibility modulo every $\varpi^n$.
- [ ] Compare the generic sheets and action with [the Witt lift](lean/M23/Wewers/WittClosure.lean) after specifying the common base change. If constructing by descent instead, exhibit the descent datum, prove its cocycle and effectivity, and recover the original parameter and marked sections.

**Done when** the covers, actions and comparison maps are defined over the actual formal disks. Retain the [jump-7 test modulo $23^2$](lean/M23/Wewers/TameLevels.lean) against losing the marked branch.

## 4. Match both punctured boundaries equivariantly

- [ ] Construct the central open together with the node completions, denoted $U$ in Wewers §4.2.3. Identify each boundary $B_j=U\times_{\widehat X_R}D_j$ with the appropriate completed punctured chart. Distinguish the inverted node parameter from the coefficient parameter $\varpi$.
- [ ] Choose a single identification $\lambda$ of the auxiliary group with $D\subset G$ fixing $H$. Form the induced $G$-cover over $U$. On each reduced boundary construct a pointed $G$-equivariant isomorphism from the tail restriction to the induced auxiliary restriction. Prove the base map extends over the tail and carries the primitive branch mark correctly. Check the coordinate normalization even when the [auxiliary equation](lean/M23/Wewers/Auxiliary.lean) has $w=0$.
- [ ] After identifying the bases, instantiate [`BoundaryProblem`](lean/M23/BoundaryLifting.lean) twice per frame. Prove formal étaleness and completeness on the overlaps. Lift the specified reduced isomorphisms, prove equivariance by uniqueness and check both restriction diagrams, including the direction of the algebra maps.

**Done when** every admissible frame gives two actual boundary solutions sharing $\lambda$. The [transposed-sheet control](lean/M23/Wewers/Split.lean) must still reject an isomorphism that changes a marked projection.

## 5. Patch the formal cover and prove uniqueness

- [ ] On each chart prove finiteness of the reduced pairs, surjectivity of the reduced difference map and the required regularity and completeness. Apply [`Affine.patch_adic_boundary`](lean/M23/Wewers/Formal.lean). Recover both restrictions and every positive thickening via the given projections.
- [ ] Prove compatibility on intersections, including cocycles on any triple intersections. Glue the finite algebras and their actions. Check the quotient, the special fibre, the two node models and uniqueness of the marked comparison. Use [invariants](lean/M23/Wewers/Invariants.lean) without dividing by $|G|$ in residue characteristic 23.
- [ ] Define `Formal` using marked formal covers up to equivariant isomorphism. Construct `restrict` geometrically and prove `∀ b, ∃! y, restrict y = b` for the two-boundary family. Do not define `Formal` as the boundary data themselves.

**Done when** the actual restriction map satisfies `Descent.patching`, with both existence and uniqueness.

## 6. Algebraize and identify specialization

- [ ] Over the projective marked target, prove the required formal existence and full faithfulness statements for the coherent finite algebra. Algebraize its multiplication, unit, action, map to the target and markings. Check that completion recovers the entire marked diagram.
- [ ] Verify the resulting curve is a stable model of a connected three-point $G$-cover. Check generic smoothness, the ordered branch classes $2A,23A,23B$, special-fibre identification and stability. Establish uniqueness up to the chosen marked isomorphism, including compatibility on enlarging $R$.
- [ ] Define `Lift` and `complete` geometrically. Prove `∀ y, ∃! l, complete l = y` for `Descent.algebraize`. Identify `(restrict (complete l)).1` with Wewers' specialization map (23). Prove naturality of completion, restriction and reduction, then apply `Descent.equivariant`.

**Done when** specialization and reconstruction are inverse Galois-equivariant maps on the actual framed objects. A general algebraization theorem left as a hypothesis keeps this milestone open.

## 7. Pass from framed lifts to the ordered count

- [ ] Derive the [frame coordinates](notes/local-tail-count.md#5-constructing-and-counting-lifts) from the common $\lambda$. For primitive jump $h$, prove there are $11h$ ordered primitive choices and $22-h$ compatible new choices per primitive choice. Prove tame inertia acts by `advance` on the first coordinate and derive the second-coordinate `twist`. Do not assume transitivity on all frames.
- [ ] Construct `TwoTail.forget` into the ordered Nielsen set. Prove the new-tail scalings act freely on compatible choices and preserve the forgotten cover. Establish `compareFrames` using at most 11 central restrictions and at most 7 or 4 primitive restrictions for $h=7$ or $8$ respectively.
- [ ] Construct `Reduction` with one inertia and Frobenius pair across the five positions. Recover the marked cross-ratio and its 23rd-power law. Apply `Reduction.patchData` and the exhaustion theorem. Recover multiplicities $1,1,1,2,2$ and local degrees $1,2,4$ from the construction.
- [ ] For comparison with the explicit ordered model, run [`Accepted`](lean/M23/Geometric/Acceptance.lean) at the same prime and labelling. Check Frobenius squared on **all seven lifts**. The four-cycle counterexample preserves the joint fixed point and orbit sizes.

## Checks for every milestone

1. Link the implementing Lean theorem beside each completed item. Record its remaining hypotheses, construct a joint witness and test a failure case. Keep conditional steps open until their geometric hypotheses have been supplied.
2. Include new modules in the default build. Add axiom guards and inspect transitive dependencies, including any inherited use of `checked_moments`. The [inventory checker](scripts/geometric/audit_inventory.py) pins its current users. Review any change before extending that list.
3. From the repository root, run the [geometric acceptance checklist](notes/geometric-acceptance.md#reproduction-and-limits) with the pinned source checkout. Record the results and any outstanding external assumptions.

```sh
(cd lean && lake build)
bash scripts/geometric/run_checklist.sh /path/to/frontier-math-m23-cover-investigation
```
