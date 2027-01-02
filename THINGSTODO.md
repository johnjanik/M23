# Completing the Wewers lift for the Mathieu tails

**Next proof** — At the unique pole of each degree-23 quotient, compute the difference by pulling back the target parameter $1/T$. Start with `prim7`, then reuse the calculation for the other three tails. The four target values appear in §1.

**Finish line** — For every marked position, construct a stable three-point $M_{23}$-cover for each admissible frame. Prove that specialization recovers the frame, that the framed lift is unique up to marked equivariant isomorphism, and that the correspondence respects the Galois action. Then construct the geometric inputs to the ordered seven-point count.

## Starting point

At [686cba6](https://github.com/johnjanik/M23/commit/686cba664ed0dc5cc09d707a002151df6fe97bd5) the following pieces are available.

- [`Tail.two_tails`](lean/M23/Wewers/TwoTails.lean) constructs the common central data, auxiliary equations and completed degree-23 tame quotients.
- [`Tail.two_tail_actions`](lean/M23/Monodromy/Result.lean) identifies the generic groups and the actions on the lifted roots. The lift is over the fraction field of Witt vectors of a **perfected** function field. Its proof uses [one compiled moment check](notes/tail-monodromy.md).
- [Affine patching](notes/wewers-affine-patching.md) constructs compatible pairs and proves recovery and uniqueness under explicit hypotheses on a chart.
- [`FramedLifts.lean`](lean/M23/FramedLifts.lean) proves the consequences of geometric descent. The fields `Descent.patching` and `Descent.algebraize` still require constructions.

Follow [Wewers, §§2.2 and 4.2, especially Theorem 4.5 and map (23)](https://arxiv.org/pdf/math/0205026#page=33). The scope here is the Mathieu case. Sections 1 and 2 can start in parallel. Section 3 needs both. The two boundary comparisons in §4 must use the same central model and group identification. Sections 5–7 consume their results in order.

## 1. Prove inertia and jumps at infinity

Work over an algebraically closed field $k$ of characteristic 23. Use the [factored quotient equations](lean/M23/Wewers/TailEquations.lean) and [finite branch calculations](lean/M23/Wewers/TailPoints.lean). The table gives **targets to prove**. Both different columns refer to the degree-23 quotient.

| Tail | Genus | Candidate source uniformizer | Finite different | Different at infinity | Lower jump $s$ | Upper jump |
|---|---:|---|---:|---:|---:|---:|
| `prim7` | 0 | $1/x$ | 8 | 36 | 7 | $7/11$ |
| `prim8` | 1 | $x/y$ | 8 | 38 | 8 | $8/11$ |
| `new14` | 3 | $x^3/y$ | 0 | 50 | 14 | $14/11$ |
| `new15` | 4 | $y/x^2$ | 0 | 52 | 15 | $15/11$ |

- [ ] Construct the smooth completion or equivalent function-field places. Prove there is one pole of $T=yH(x)$, of order 23. Give a uniformizer there and compute the order of $d(1/T)$ in that parameter. Prove its equality with the local different. In characteristic 23 the derivative of the leading pole term vanishes.
- [ ] Cross-check with Riemann–Hurwitz, using $2g-2=-46+\delta_{\rm fin}+\delta_\infty$. Prove the finite ramification contributions, including the eight simple ramification points on each primitive quotient.
- [ ] Choose a place in the actual [Galois closure](lean/M23/Wewers/TailClosure.lean) above infinity. Show decomposition equals inertia over $k$. Identify the wild subgroup $P$ of order 23 and embed inertia in $D=N_G(P)$ for $G=M_{23}$. Use [`card_Nrm`](lean/M23/Transitive.lean) after conjugating $P$ to the marked subgroup.
- [ ] For inertia of order $23m$ prove $m\mid11$ and derive the quotient formula $\delta_\infty=22+22s/m$ from the ramification filtration. Each row excludes $m=1$. Deduce inertia $D=P\rtimes H$, with $|H|=11$, and prove $I_0=D$, $I_1=\cdots=I_s=P$, $I_{s+1}=1$.

For the first case, set $z=1/x$. In characteristic 23 one has $1/T=z^{23}/(1+7z^{14}+18z^{21})$. Differentiating gives first nonzero term $-98z^{36}\,dz$. Use this as the first local test before proving the general formula.

**Done when** each pointed closure comes with its place, embedding in the labelled group, complement, character and filtration. A 23-cycle in the generic group alone does not locate inertia.

## 2. Construct a common integral model and the special map

- [ ] Choose a complete mixed-characteristic discrete valuation ring $R$ with geometric residue field $k$ and uniformizer $\varpi$. Specify any finite extension of the fraction field of $W(k)$ needed for the roots of unity and scales. Transport the [central identities](notes/wewers-tail-covers.md) to this ring and verify their reductions. The current local-domain witness supplies no complete DVR structure.
- [ ] Construct the marked semistable target with its central component and two tails. Normalize the auxiliary cover on the required charts, including the denominator locus and both nodes. Compute the completed local equations, thicknesses and special fibre. Check that the chosen auxiliary model gives the required deformation datum and monodromy action.
- [ ] Match the primitive and new pointed closures to the two attachments. Check the complement characters, the ordered wild classes and the central differential. Glue the translates on the special fibre and verify the special $G$-map conditions of Wewers, Definition 2.13.

**Done when** one marked special map and its auxiliary model exist at each of the five positions, with the pairs $(7,15)$ and $(8,14)$ and both chosen points over the nodes.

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
