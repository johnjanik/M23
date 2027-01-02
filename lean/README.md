# Lean 4 formalization

Machine-checked results and conditional theorems for

* **[J]** J. A. Janik, *Real structure and the Galois fixed point in the Nielsen class
  (2, 23A, 23B) of M23* ([revised manuscript](../refs/Janik_2026_achiral_fixed_point_2026-12-17.pdf)), and
* **[GM]** Results A to F of `paper/golay_m23.tex`.

Lean 4.36.0 with Mathlib v4.36.0. The plan, with every definition and theorem and the
dependencies between them, is in `blueprint/BLUEPRINT.md`.

## Status

The first table covers the original finite group results of [J]. Theorems 1.1 and
1.2 use `Nielsen.HurwitzData`. For the December 18 revision, the following
distinctions matter.

| Section | Lean result | Remaining input |
|---|---|---|
| §6 | [Tate image dimensions](M23/AchiralTate.lean) | [Independent rank check](gen/achiral_tate.py) for row 1 |
| §7 | [Central differential](M23/CentralDatum.lean), [framed count](M23/FramedLifts.lean), [local degrees](M23/LocalTails.lean) | Geometric construction of the framed lifts and marked reduction |
| §8 | [Descent and uniqueness](M23/FixedPoint.lean) | The [model inputs and geometric proof](../notes/conceptual-fixed-point.md) of existence, exclusion and invariance |
| §10 | [Generic tail monodromy and equivariant Witt lifts](M23/Monodromy/Result.lean) (compiled) | [Marked disk covers and gluing](../notes/tail-monodromy.md#checks-and-limits) |
| §10 | [Inertia, jumps and differents](M23/Wewers/InfinityResult.lean) and [labelled normalizer](M23/Monodromy/Infinity.lean) | [Disk lifts and boundary comparisons](../THINGSTODO.md) |

For §7, [affine patching](../notes/wewers-affine-patching.md) constructs the
source algebra and its restriction maps. Start with
[`Affine.effective`](M23/Wewers/Effective.lean) for one divisor and
[`Affine.patch_adic_boundary`](M23/Wewers/Formal.lean) for a family over a
complete coefficient ring. [The tests](M23/Wewers/Audit.lean) include a
transposition of the two sheets and reductions over the 23-adic integers.

[TwoTails](M23/Wewers/TwoTails.lean) proves `Tail.two_tails` over a
common mixed-characteristic coefficient ring for all five positions.
The [construction and limits](../notes/wewers-tail-covers.md) distinguish
the degree-253 auxiliary covers, the completed tame quotients and their
generic Galois lifts over Witt vectors of perfect closures.
[Result](M23/Monodromy/Result.lean) discharges both hypotheses of
[TailMonodromy](M23/Wewers/TailMonodromy.lean). `five_preserved` proves
preservation on the quotient sheets and `generic_order` gives an element
of order 5. `lifted_action` identifies the action with $M_{23}$ and
`lifted_involution` specifies a lifted element by its permutation.
`two_tail_actions` applies this to the residue field closure of one
mixed-characteristic model. The full tame $G$-covers on
the formal disks and the marked boundary comparison remain open.
The global fields `Descent.patching` and `Descent.algebraize` remain hypotheses.

[`inertia_at_infinity`](M23/Wewers/InfinityResult.lean) constructs the
place and ramification groups directly on each characteristic-23
splitting field. The [proof guide](../notes/inertia-at-infinity.md)
explains the quotient and closure differents. The [axiom guards](M23/Monodromy/InfinityAudit.lean)
isolate the existing compiled evaluation in `labelled_inertia`.

[`integral_models`](M23/Wewers/IntegralResult.lean) constructs the common
complete DVR, marked target charts, normalized sections and nodes, and
central differential. [`special_models`](M23/Monodromy/IntegralResult.lean)
adds both pointed Mathieu closures, finite crossing charts and transition
maps. [`global_models`](M23/Monodromy/GlobalResult.lean) proves the global
normalization comparisons, generator transport and marked stability in
these charts. It inherits the same compiled moment check. See the
[proof guide](../notes/integral-special-map.md), [guards](M23/Monodromy/GlobalAudit.lean)
and [disk lifting plan](../THINGSTODO.md).

The [explicit model comparison](../notes/geometric-compatibility.md) is a separate
route through §§7–8. The default build checks [the local actions](M23/Geometric/GeometricCompatibility.lean),
[descent](M23/Geometric/ModelDescent.lean) and the
[axiom guards](M23/Geometric/CompatibilityAudit.lean). This route uses the known
coefficient algebra and the recorded branch cycles. It leaves the construction of
framed lifts and the specialization of the Jacobian test open.
For a fixed patch, apply [Accepted](M23/Geometric/Acceptance.lean) with the
[same labelling and prime](../notes/geometric-acceptance.md) throughout.

Of [GM], the statement of Result A about monodromy
tuples, Proposition 4.5, Corollary 4.4 on lifts to 2¹¹:M23, the dimensions and the fifteen
lifts of Result B, the Steiner system, the two cyclic codes G± of Section 2.1 with their Steiner systems, Lemma 2.1 for the conjugates of M23 and the sign of an element of order 23 (Definition 2.2), the stabilizers of J5 and J7, the invariants of degree at most five and the Molien table (Proposition 8.1, Table 7), Proposition 8.2 (covariants are Tschirnhaus maps), Lemma 5.4 (distinct heptad sums and duad sums), Corollary 6.2 with Perlis's theorem (Gassmann-equivalent subgroups have fixed fields with the same Dedekind zeta function), Proposition 5.1 with Frobenius elements at a prime where f is irreducible, Proposition 3.2 on the centralizer of g₁, the census of Table 1,
Proposition 6.1 (every element fixes as many duads as heptads), the statement on the class
8A of Proposition 7.4, the fact that a transitive subgroup of M23 with an element of order not
dividing 253 is M23 (the paper quotes the list of maximal subgroups for it), and the
monodromy side of Result E and of
Theorem 7.2 (real roots form a heptad; the real structure c₀; the oval graph with 2, 1, 1
components; conjugation on H¹par(P0) and on the Golay Lagrangian, with the transvection of
Result B (ii)), the class vectors (C, 23A, 23B) of Theorem E (iv) with their real classes,
the sizes and real classes of all 57 rational three-point class vectors of Section 7 (Result F),
and the group lemma of Theorem 4.8 (ii) for GL₄(𝔽₂) are formalized (second table below); the
remaining parts of Results B to F are in progress. The rows of the second table marked "compiled" rest on evaluations by compiled code
(five for the tables, plus a separate tail tensor evaluation); every other row is checked by the kernel alone.

| Statement of [J] | Lean | File |
|---|---|---|
| M23 = ⟨g1, g2⟩ with the printed generators, g1 g2 g3 = 1 | `Mathieu.M23`, `generators_as_printed`, `g₁_mul_g₂_mul_g₃` | `M23/Group.lean` |
| \|M23\| = 10 200 960, with a decision procedure for membership | `card_M23`, `mem_M23_iff` | `M23/Group.lean` |
| g1 is a product of eight transpositions and fixes seven points; g2 and g3 are 23-cycles; M23 lies in the alternating group | `cycleType_g₁`, `cycleType_g₂`, `cycleType_g₃`, `card_fixedPoints_g₁`, `M23_le_alternatingGroup` | `M23/Even.lean` |
| M23 is 4-transitive on the 23 points | `fourTransitive`, `exists_mem_apply` | `M23/FourTransitive.lean` |
| \|Ni^in(2A, 23A, 23B)\| = 7, represented by Table 1 (Section 2, Section 7) | `ncard_NiIn`, `NiIn_eq`, `table_as_printed` | `M23/Passport.lean` |
| The classes 2A, 23A, 23B are distinct | `C2A_ne_C23A`, `C2A_ne_C23B`, `C23A_ne_C23B` | `M23/Passport.lean` |
| Section 2: the centralizer of g2 in S23 is ⟨g2⟩; every element of order 23 of M23 is conjugate in M23 to g2 or to g3; 23B = 23A⁻¹; an element x of order 23 lies in the class of g2 exactly when the permutations of S23 that conjugate g2 to x are even | `centralizer_g₂`, `conj_of_order_23`, `mk_eq_C23A_or_C23B`, `C23B_eq_mk_inv`, `conj_g₂_iff_even`, `conj_g₃_iff_odd` | `M23/Classes23.lean` |
| Proposition 3.1: real points are the fixed points of conjugation | `Nielsen.realPtEquiv` | `M23/RealPoints.lean` |
| Corollary 3.2: parity | `Nielsen.card_realPt_modEq`, `Nielsen.nonempty_realPt_of_odd` | `M23/RealPoints.lean` |
| Proposition 4.1: 42 classes, 7 braid orbits of 6, one class of each ordering per orbit | `proposition_4_1` | `M23/Achiral.lean` |
| Lemma 4.2, combinatorial part: the braid orbit of (g3⁻¹, g2⁻¹, g1⁻¹) | `Nielsen.Triple.Q₁_Q₂_mirror`, `Nielsen.braidOrbit_mirror` | `M23/Nielsen.lean` |
| Theorem 4.4: the involution is (2 6)(3 5), fixed rows 0, 1, 4 | `theorem_4_4`, `kappa_T` | `M23/Achiral.lean` |
| Proposition 5.1, Theorem 1.3: the triple of Huang et al. is row 1, a fixed row | `proposition_5_1`, `theorem_1_3` | `M23/Achiral.lean` |
| Theorem 1.1: a real point, by parity | `theorem_1_1` (conditional, see below) | `M23/Achiral.lean` |
| Theorem 1.2: degree 7, exactly three real embeddings | `card_complexPt`, `theorem_1_2` (conditional) | `M23/Achiral.lean` |
| Lemma 7.1: N(M23) = M23 in S23; the centralizer is trivial | `normalizer_M23`, `centralizer_M23` | `M23/Normalizer.lean` |
| Lemma 7.1: the automorphism group of the Steiner system S(4, 7, 23) is M23; a permutation of the 23 points that maps heptads to heptads lies in M23 | `AutS`, `AutS_eq`, `mem_M23_of_pres` | `M23/AutSteiner.lean` |

All names are in the namespace `Mathieu` unless another namespace is written.

| Statement of [GM] | Lean | File |
|---|---|---|
| Section 9: parabolic cohomology of a tuple with product one, for any group, field and number of branch points | `Parabolic.Zpar`, `Bpar`, `H1par` | `M23/Parabolic.lean` |
| Theorem 4.1 (a), (b), abstract form: short exact sequence in parabolic cohomology | `Parabolic.H1par.map_injective`, `H1par.exact`, `H1par.map_surjective` | `M23/Parabolic.lean` |
| Dimension formula: dim H¹par = (r − 2) dim V − ∑ dim V^{gᵢ} | `Parabolic.finrank_H1par` | `M23/Parabolic.lean` |
| Cup product on parabolic cohomology; Poincaré duality; vanishing on isotropic submodules | `Parabolic.cup`, `cup_nondegenerate`, `cup_eq_zero_of_isotropic` | `M23/Cup.lean` |
| Theorem 4.1, abstract form: an invariant Lagrangian of the coefficients gives a Lagrangian of H¹par | `Parabolic.IsLagrangian.exact`, `finrank_H1par_eq`, `orthogonal_W` | `M23/Lagrangian.lean` |
| Lemma 2.3 (coset leaders) and Corollary 2.4 (fixed spaces), for every perfect code C = C^⊥ ⊕ ⟨𝟙⟩ of odd length | `PerfectCode.exists_fixed_lift`, `finrank_fixed_even`, `finrank_fixed_quot` | `M23/PerfectCode.lean` |
| Remark 4.6: Theorem 4.1 for every such code (Golay, Hamming) | `PerfectCode.isLagrangian`, `admissible`, `finrank_H1par_P0` | `M23/PerfectCode.lean` |
| Section 2.3: the Golay code G is stable under M23, has dimension 12 and minimum weight 7 | `golay_stable`, `finrank_golay`, `card_golay`, `min_weight` | `M23/Golay.lean` |
| Equation (1): G^⊥ = G ∩ P0; G is perfect | `golay_orth`, `one_mem_golay`, `golay_perfect` | `M23/Golay.lean` |
| The even Golay code G₀ has dimension 11 and is an M23-stable Lagrangian of P0 | `finrank_golay₀`, `golay_lagrangian` | `M23/ResultA.lean` |
| Theorem 4.1 (Result A) for every tuple of M23 with product one generating a transitive group: exact sequence, dim H¹par(P0) from Riemann-Hurwitz, dim W = half, W^⊥ = W | `resultA_exact`, `resultA_genus`, `resultA_half`, `resultA_lagrangian`, `cupP0_nondegenerate` | `M23/ResultA.lean` |
| The cup product on H¹par(P0) is alternating (it has the invariant quadratic refinement "half the weight") | `cupP0_self`, `PerfectCode.q0_add`, `Parabolic.cup_self` | `M23/ResultA.lean`, `M23/PerfectCode.lean`, `M23/Cup.lean` |
| Proposition 4.5, linear algebra: quadratic refinements of a symplectic form over 𝔽₂ with a Lagrangian W; those vanishing on W form one coset of W and are even; the other cosets are half even, half odd, and correspond to the nonzero linear forms on W | `Theta.Refines.shift_vanishes_iff`, `signSum_shift`, `sum_coset_eq_zero`, `ker_domRestrict₂`, `surjective_domRestrict₂` | `M23/Theta.lean` |
| Proposition 4.5 for M23 tuples; for the Nielsen class, 136 even and 120 odd refinements | `exists_theta`, `theta_vanishing`, `theta_parity`, `theta_coset`, `theta_linear_forms`, `theta_count_Ni` | `M23/ResultA.lean` |
| Remark 4.6 and Result B, dimensions: for every triple of Ni(2A, 23A, 23B), dim H¹par(P0) = 8 and W is a Lagrangian of dimension 4 | `finrank_H1par_Ni`, `finrank_WG_Ni`, `orthogonal_WG_Ni`, `resultB_dimensions` | `M23/ResultA.lean` |
| Result B, explicit bases: for the triple (g1, g2, g3) of Huang et al., eight listed cocycles whose classes are a basis of H¹par(P0); the first four have their primitives in the Golay code and their classes are a basis of W | `basisH1par`, `basisH1par_apply`, `basisWG`, `basisWG_coe`, `WG_eq_span` | `M23/Bases.lean` |
| Corollary 4.4, first part: for any group, representation and tuple with product one, the lifts of the tuple to V ⋊ Γ with product one and entries conjugate to (gᵢ, 0) are the parabolic cocycles, and their classes under conjugation by V are in bijection with H¹par(V) | `Parabolic.Semi`, `mem_Zpar_iff_lift`, `lift_conj_iff`, `liftEquiv` | `M23/Lifts.lean` |
| Corollary 4.4, second part, over 𝔽₂: if the tuple generates Γ, V is irreducible and H¹(Γ, V) = 0, a lift generates V ⋊ Γ exactly when its class is not zero | `Parabolic.closure_lift_eq_top`, `closure_lift_ne_top`, `generates_iff_ne_zero` | `M23/Lifts.lean` |
| H¹(H, C₀) = 0 for a transitive group H preserving a perfect code C = C^⊥ ⊕ ⟨𝟙⟩, when the point stabilizer has no quotient of order 2 (Shapiro's lemma and coset leaders) | `PermModule.crossed_eq_coboundary`, `PerfectCode.mem_of_forall_sub_mem`, `PerfectCode.h1Vanishes` | `M23/PermModule.lean`, `M23/PerfectCode.lean` |
| G₀ is irreducible, already under the 23-cycle g₂ | `golay_irreducible`, `repG_irreducible` | `M23/Irreducible.lean`, `M23/ResultB.lean` |
| The stabilizer M22 of a point in M23 is generated by elements of odd order; H¹(M23, G₀) = 0 | `stabilizer_odd`, `repG_h1` | `M23/Stabilizer.lean`, `M23/ResultB.lean` |
| Corollary 4.4 for M23: W ≃ H¹par(G₀) ≃ classes of lifts to 2¹¹:M23, a group of order 20 891 566 080; if the tuple generates M23, the nonzero classes are the generating lifts | `wgEquiv`, `liftsEquiv`, `corollary_lifting`, `lift_generates_iff`, `card_twoM23` | `M23/ResultB.lean` |
| Result B, lifts: for every triple of Ni(2A, 23A, 23B), in particular the triple of Huang et al., 16 classes of lifts, of which the 15 nonzero ones generate 2¹¹:M23 | `card_lifts_Ni`, `ncard_nonzero_Ni`, `lifts_generate_Ni`, `resultB_lifts` | `M23/ResultB.lean` |
| Section 2.1: the Steiner system S(4,7,23). The heptads (images of Fix(g1) under M23) are the supports of the code words of weight 7; two distinct heptads share at most 3 points; every 4-set lies in exactly one heptad; there are 253 | `IsHeptad`, `isHeptad_iff`, `weight7_orbit`, `heptad_inter`, `steiner`, `ncard_heptads` | `M23/Steiner.lean` |
| Section 2.1: z²³ − 1 = (z − 1) g₊ g₋ over 𝔽₂; each cyclic code G± (the span of the shifts of the coefficients of g±) is a perfect [23, 12, 7] code with weight distribution 1, 253, 506, 1288, 1288, 506, 253, 1 in weights 0, 7, 8, 11, 12, 15, 16, 23; the supports of its 253 words of weight 7 form a Steiner system S(4, 7, 23), invariant under the shift and under i ↦ a i for every nonzero square a modulo 23; i ↦ −i exchanges G₊ and G₋, and G₊ ≠ G₋ | `X_pow_23_sub_one`, `cyclicCode`, `cyclicCode_le`, `Gplus_perfect`, `Gminus_perfect`, `weights_Gplus`, `weights_Gminus`, `steiner_Gplus`, `steiner_Gminus`, `ncard_blocks_Gplus`, `ncard_blocks_Gminus`, `isBlock_shift_Gplus`, `isBlock_mul_Gplus`, `isBlock_neg_iff`, `map_neg_Gplus`, `Gplus_ne_Gminus` | `M23/CyclicCodes.lean` |
| Lemma 2.1, for the conjugates of M23: if a conjugate τ M23 τ⁻¹ in Sym(ℤ/23) contains the shift, its Steiner system τ(S) is S₊ or S₋ (τ maps the Golay code onto G₊ or G₋) | `map_golay_of_shift`, `steiner_of_shift`, `steiner_of_shift_mem` | `M23/CyclicSteiner.lean` |
| Definition 2.2: labelling the points by the powers of an element σ of order 23 of M23 transports S to S₊ or to S₋, independently of the labelling (the sign of σ); for k prime to 23, σᵏ has the sign of σ exactly when k is a square modulo 23 (the Legendre symbol); g₂ has sign −, g₃ sign + | `IsPlus`, `IsMinus`, `isPlus_or_isMinus`, `not_isPlus_and_isMinus`, `map_labelling_eq`, `sign_pow`, `isPlus_pow_iff`, `isMinus_g₂`, `isPlus_g₃` | `M23/CyclicSteiner.lean` |
| Proposition 8.1 (i): a seven-set all of whose five-subsets lie in heptads is a heptad, so a permutation mapping five-subsets of heptads to five-subsets of heptads lies in M23; the stabilizers in Sym(23) of J5 (the sum of the squarefree monomials over the five-subsets of heptads) and of J7 (over the heptads) are M23 | `J5`, `J7`, `isHeptad_of_fives`, `mem_M23_of_fives`, `rename_J5_iff`, `rename_J7_iff` | `M23/Invariants.lean` |
| Proposition 8.1 (ii): M23-invariant polynomials of total degree at most 4 are symmetric; M23 has two orbits on five-subsets, the 5313 contained in heptads and the 28336 others; a homogeneous invariant of degree 5 is a symmetric polynomial plus a multiple of J5 | `isSymmetric_of_totalDegree_le_four`, `orbit_five_iff`, `card_fiveSet`, `card_not_fiveSet`, `exists_isSymmetric_sub_J5` | `M23/InvariantsLow.lean` |
| Lemma 5.4: let K be a field of characteristic 0 and α₀, …, α₂₂ ∈ K distinct, labelled so that every element of M23 is induced by an automorphism of K (for instance by the Galois group of a polynomial f over ℚ acting on its roots); then a relation ∑ vᵢ αᵢ = 0 with rational vᵢ and ∑ vᵢ = 0 is trivial, so the 253 heptad sums are pairwise distinct, and so are the 253 duad sums. The proof averages over the 2-transitive group M23: ∑_g ⟨g v, u⟩ g v = (|M23| ‖v‖² / 22) u when ∑ vᵢ = ∑ uᵢ = 0 | `RealizesM23`, `sum_smul_eq`, `relation_eq_zero`, `heptad_sums_ne`, `duad_sums_ne`, `heptad_sums_ne_of_gal`, `duad_sums_ne_of_gal` | `M23/HeptadSums.lean` |
| Proposition 8.1 (iii), Table 7 (compiled): the homogeneous M23-invariant polynomials of degree d in ℚ[x₀, …, x₂₂] form a space of dimension 1, 1, 2, 3, 5, 8, 14, 23, 40, 67, 116, 202, 361 for d = 0, …, 12. In every degree the dimension is the number of orbits of M23 on the monomials of degree d (the orbit sums are a basis), and by Burnside's lemma |M23| times this number is the sum over M23 of the numbers of fixed monomials; these depend only on the cycle type and are computed on representatives whose cycles are blocks of consecutive points, then weighted by Table 1 | `invariants`, `finrank_invariants`, `card_orbits_mul`, `fixCnt_eq_of_cycleType`, `fixCnt_blocks`, `fixCnt_blockRep`, `sum_fixCnt`, `natCard_orbits`, `finrank_invariants_table` | `M23/Molien.lean` |
| Proposition 8.2: let K be a field of characteristic 0, finite and Galois over ℚ, and α₀, …, α₂₂ ∈ K distinct roots of a nonzero f ∈ ℚ[x] of degree at most 23, labelled so that the automorphisms of K permute them by the elements of M23, each element arising; for an M23-covariant D₀, …, D₂₂ ∈ ℚ[x₀, …, x₂₂] (rename g Dᵢ = D_{g i}) there is a unique P ∈ ℚ[x] of degree at most 22 with Dᵢ(α) = P(αᵢ) for all i; the αᵢ have degree 23 | `ActsThroughM23`, `IsCovariant`, `aeval_covariant`, `natDegree_minpoly`, `exists_unique_tschirnhaus` | `M23/Tschirnhaus.lean` |
| Corollary 6.2 (compiled, through Proposition 6.1): in the same setting, for a duad d and a heptad H, the duad field ℚ(∑_{i∈d} αᵢ) and the heptad field ℚ(∑_{i∈H} αᵢ) have degree 253 and are not isomorphic, every automorphism fixes as many conjugates of the duad sum as of the heptad sum (the two permutation characters agree), and, when K is a number field, the two fields have the same Dedekind zeta function (Perlis's theorem, next row) | `rootSum`, `finrank_adjoin_eq_ncard_orbit`, `finrank_duadField`, `finrank_heptadField`, `duadField_not_equiv_heptadField`, `ncard_fixed_conj_duad_eq_heptad`, `natCard_fixedBy_quotient_stabilizer`, `card_fixedBy_duad_eq_heptad`, `dedekindZeta_duadField_eq_heptadField` | `M23/DuadHeptadFields.lean`, `M23/DuadHeptadZeta.lean` |
| Perlis's theorem (Gassmann's criterion, used for Corollary 6.2): let L be a number field, Galois over ℚ, and H, H′ subgroups of Gal(L/ℚ) such that every automorphism has as many fixed points on the cosets of H as on those of H′. Then for every prime p and every n the fixed fields of H and H′ have the same number of primes over p of inertia degree n, the same number of ideals of norm n, and the same Dedekind zeta function. The proof counts the primes over p by the orbits of the decomposition group on the orbits of the inertia group on the cosets, and these by fixed points (twisted Burnside lemma, Möbius inversion over divisors), then counts ideals by their prime factors | `Perlis.card_mul_card_fixedBy`, `Perlis.card_orbitSize_eq`, `Perlis.psi_eq_iff`, `Perlis.inertiaDeg_psi_mul`, `Perlis.card_orbitSize_eq_mul`, `Perlis.card_primes_inertiaDeg_eq`, `Perlis.card_absNorm_eq_of_equiv`, `Perlis.card_absNorm_eq`, `Perlis.dedekindZeta_eq` | `M23/PerlisGroup.lean`, `M23/PerlisPrimes.lean`, `M23/PerlisZeta.lean` |
| Theorem 2.3 of `notes/M23_Artin_shadows.tex`: the permutation modules 𝔽₂[duads] and 𝔽₂[heptads] of M23 are not isomorphic, although the two permutation characters agree (so ℚ[duads] ≅ ℚ[heptads], and the two fields of degree 253 have the same zeta function). An equivariant map from 𝔽₂[duads] to the Golay code has rank at most 1: two elements of the stabilizer of the duad {0, 1}, of orders 4 and 3, fix only the codewords 0 and 𝟙 (a check over the 4096 codewords), and M23 is transitive on duads; the heptads span the Golay code | `no_equivariant_equiv`, `duad_image_le`, `heptadSum_rep`, `golay_le_range`, `fixed_golay` | `M23/DuadHeptadF2.lean` |
| Proposition 5.1: in the same setting, let an automorphism φ act on the roots by an element of order 23 of M23 and label the roots by its powers, αₖ₊₁ = φ(αₖ). Exactly one of the cyclic Steiner systems S₊, S₋ is preserved by the automorphisms acting on the αₖ; for that one T₅ = ∑_B (∑_{i∈B} αᵢ)⁵ is rational, and an integer of absolute value at most 253 (7M)⁵ when the roots are algebraic integers with |ι αᵢ| ≤ M for an embedding ι into ℂ. When K is a number field, the αᵢ are the roots of f ∈ ℤ[x] and f is irreducible modulo a prime p, a Frobenius element at any prime of 𝓞_K over p (which exists) acts on the roots by an element of order 23 of M23: modulo the prime it raises the roots to the power p, they stay distinct, and a root x of f mod p has x^(p²³) = x ≠ x^p. The p-adic computation is not formalized | `exists_shift_labelling`, `Preserves`, `T5`, `labelling_criterion`, `labelling_criterion_int`, `labelling_of_order_23`, `frobenius_order_23`, `exists_frobenius`, `labelling_of_frobenius` | `M23/Labelling.lean`, `M23/Frobenius.lean` |
| Section 2.2: every involution of M23 is conjugate to g₁ (Sylow's theorem and a subgroup of order 128); the class 2A has 3795 elements and the centralizer of g₁ has order 2688 | `involution_conj`, `involution_mem_C2A`, `ncard_C2A`, `card_centralizer_G₁`, `exists_conj_mem_of_card`, `card_Syl` | `M23/Sylow.lean` |
| Proposition 7.1 (Result E (i)): an element of M23 of order at most 2 is the identity or fixes a heptad; if the complex roots of f ∈ ℚ[x] are labelled by the 23 points so that the Galois group acts through M23, then all roots are real or the real roots form a heptad; f has 23 or 7 real roots | `involution_fix`, `real_roots_heptad`, `card_real_roots` | `M23/RealRoots.lean` |
| Proposition 3.2: the centralizer C of g₁ in M23 is generated by four explicit elements (a chain of order 2688); it has four orbits on the 253 heptads, of sizes 1, 28, 112, 112, the first being {Fix(g₁)}, and four orbits on the 253 duads, of sizes 8, 21, 112, 112; so it fixes no duad | `Cen_eq`, `mem_Cen_iff`, `card_centralizer_g₁`, `cenOrbit`, `cen_orbits_heptads`, `cen_orbits_duads`, `cen_moves_duad`, `orbit_of_cert` | `M23/Centralizer.lean` |
| Section 6: the stabilizer in M23 of the heptad Fix(g₁) fixes no duad, and it is not conjugate to the stabilizer of a duad, by any permutation of the 23 points | `heptad_stabilizer_moves_duad`, `stabilizers_not_conj` | `M23/Centralizer.lean` |
| Table 1 (compiled): the number of elements of M23 of each of the twelve cycle types, 1, 3795, 56672, 318780, 680064, 850080, 1457280, 1275120, 1854720, 1457280, 1360128, 887040; no other cycle type occurs | `table1`, `card_cycleType`, `cycleType_mem_table1`, `census_eq` | `M23/Census.lean`, `M23/CensusCount.lean` |
| Proposition 6.1 (compiled): every element of M23 maps as many duads to themselves as heptads, so the permutation characters on the 253 duads and on the 253 heptads are equal | `card_fixed_duads_eq_card_fixed_heptads` | `M23/Census.lean` |
| Proposition 7.4, class 8A: if x ∈ M23 has order 8 and τ ∈ M23 satisfies τ² = 1, then τ x τ⁻¹ ≠ x⁻¹; so the class vector (8A, 23A, 23B) has no real structure | `not_inverted_of_orderOf_eq_eight`, `not_inverted_of_pow_eight` | `M23/OrderEight.lean` |
| Centralizers (compiled): nine listed elements of M23 with the cycle types of 3A, 4A, 5A, 6A, 8A, 7A, 11A, 14A, 15A have centralizers of orders 180, 32, 15, 12, 8, 14, 11, 14, 15 in M23; for the first five, every element of M23 of that cycle type is conjugate to the listed one, so these five classes are determined by the cycle type | `rep`, `cycleType_rep`, `card_centralizer_rep`, `conj_rep_of_cycleType`, `mk_eq_Cl_iff`, `cen_eq` | `M23/ClassReps.lean`, `M23/ClassCount.lean`, `M23/ClassVectors.lean` |
| Theorem E (iv) (compiled): for C = 3A, 4A, 5A, 6A, 8A the inner Nielsen class Ni^in(C, 23A, 23B) has 134, 660, 1422, 1632, 2272 elements | `Cl`, `ncard_classVector`, `ncard_classVectors`, `tri_fiber`, `ncensus_eq` | `M23/ClassVectors.lean`, `M23/ClassCount.lean` |
| Proposition 7.4 (compiled): of these classes of triples, 16, 42, 32, 72, 0 are fixed by complex conjugation (real branch points) | `ncard_real_classVector`, `ncard_real_classVectors`, `kappa_tri_iff` | `M23/ClassVectors.lean` |
| Section 7, Result F (compiled): for each of the 57 rational three-point class vectors of `data/m23_three_point_nielsen.json`, the 27 of three rational classes at real branch points and the 30 of the form (C, X, X⁻¹) with X, X⁻¹ at complex conjugate points, the number of inner classes of generating triples with product one and the number fixed by complex conjugation; (2A, 7A, 7B) has no generating triple, (2A, 14A, 14B) has 17 classes, 3 of them real; 22 class vectors have covers but no real one and 34 have real covers. For three real branch points conjugation acts by (a, b, c) ↦ (a⁻¹, b⁻¹, b c⁻¹ b⁻¹), and a class is fixed exactly when some element inverts a and b; the class 2A is determined by its cycle type | `rationalPassports`, `pairPassports`, `rationalPassports_spec`, `pairPassports_spec`, `passports_census`, `ncard_2A_7A_7B`, `ncard_2A_14A_14B`, `Nielsen.rhoCls`, `Nielsen.rhoCls_cls_iff`, `ncard_search`, `triV_mem_Ni_iff`, `mk_eq_C2A_iff`, `vcensus_eq`, `vcensus_eq_r` | `M23/ClassVectorsAll.lean`, `M23/ClassVecSearch.lean`, `M23/ClassVecTheory.lean`, `M23/ClassVecCount.lean`, `M23/ClassVecCountR.lean` |
| Section 3 ("the only maximal subgroups of order divisible by 23 are the groups 23:11"), without the list of maximal subgroups: the normalizer of ⟨g₂⟩ in M23 has order 253; g₂ and an element of order 23 outside ⟨g₂⟩ generate M23; a subgroup of M23 that is transitive on the 23 points and has an element whose order does not divide 253 is M23 | `Nrm`, `card_Nrm`, `closure_eq_M23_of_pow_23`, `eq_M23_of_conj_not_mem`, `eq_M23_of_transitive` | `M23/Transitive.lean` |
| Section 7.2 (Result E (ii)): for each of the three real classes, a unique c₀ in Sym(23) with c₀ g₁ c₀⁻¹ = g₁⁻¹ and c₀ g₂ c₀⁻¹ = g₃⁻¹; it lies in M23, is an involution commuting with g₁, fixes 7 points, 3 of them in Fix(g₁) | `c₀`, `real_structure`, `c₀_unique`, `c₀_sq`, `c₀_comm`, `card_fix_c₀`, `card_fix_c₀_g₁` | `M23/Conjugation.lean` |
| Theorem 7.2 (ii) (Result E (iii)): the graph on Fix(c₀) and Fix(c₀ g₁), glued at ∞ and at 0 by the rules of the paper, has 2 connected components for row 1 (the class of the triple of Huang et al.) and 1 for each of the rows 0 and 4; the same holds for both orientation conventions at ∞ | `ovalGraph`, `oval_infinity`, `card_ovals`, `card_ovals'`, `card_connectedComponent_induce` | `M23/Ovals.lean` |
| Section 7.2: for a triple with a real structure x, the operator Φ(a₀, a₁, a₂) = (-g₀x⁻¹a₀, -g₁x⁻¹a₂, -g₂x⁻¹a₁) preserves parabolic cocycles and coboundaries, is natural in the module, and is an involution of H¹par when x² = 1 (any group, any representation) | `Parabolic.IsReal`, `conjT_dif`, `conjT_cob`, `rel_conjT`, `conjH`, `conjH_conjH`, `conjH_map`, `conjH_mem_range` | `M23/RealStructure.lean` |
| Theorem 7.2 (iii): on H¹par(P0), conjugation is an involution preserving W_G; its fixed space has dimension 5, 4, 4 for the rows 1, 0, 4, and on W_G dimension 3, 2, 2 | `conjP`, `conjQ`, `conjP_conjP`, `conjP_mem_WG`, `finrank_fixed_conjP`, `finrank_fixed_conjQ`, `finrank_range_conj` | `M23/ConjCohomology.lean` |
| Result B (ii): for row 1, conjugation acts on W_G as a transvection (Φ - 1 has rank one and square zero) | `conjQ_transvection` | `M23/ConjCohomology.lean` |
| Theorem 4.8 (ii), group lemma: a subgroup of GL₄(𝔽₂) that contains an element of order 15 and an element of order 7 is the whole group | `GL4.eq_top_of_orders`, `GL4.eq_L_of_orders`, `GL4.toPerm`, `GL4.range_toPerm`, `GL4.card_L` | `M23/GL4.lean` |

Beyond [GM], `M23/Symplectic.lean` proves the group step of Theorem 2 of the four-qubit Clifford note (*Two Frobenius Generators for the Mod-2 Galois Image of the Mathieu M23 Cover*). On 𝔽₂⁸ = 𝔽₂⁴ ⊕ 𝔽₂⁴ with the form ω((x, z), (x', z')) = x · z' + z · x', the stabilizer P of the Lagrangian W = 𝔽₂⁴ ⊕ 0 in Sp₈(𝔽₂) consists of the matrices D(A) R(S) with A ∈ GL₄(𝔽₂) and S symmetric, and has 20 643 840 elements (`eq_D_mul_R`, `card_P`). Two elements of P that act on W with orders 15 and 7, the second with seventh power R(w wᵀ) for some w ≠ 0, generate P (`closure_eq_P`, from `GL4.eq_top_of_orders`); in particular g = D(A) and h = D(B) R(E₁₁) of the note generate P (`closure_g_h`). The arithmetic inputs that give these hypotheses (point counts, good reduction, the Jordan block at 17) are not formalized.

Result A is formalized as a statement about the monodromy tuple: H¹par(P0) is the parabolic
cohomology of the tuple with coefficients in the even-weight vectors of 𝔽₂²³, with its cup
product. The identification of this space with H¹(X, 𝔽₂) = Jac(X)[2], of the cup product
with the Weil pairing, and the action of the Galois group belong to the étale cohomology of
curves, which Mathlib does not have; they are not formalized and nothing in the table
depends on them. In the same way Proposition 4.5 is formalized for the quadratic refinements
of the cup product; that these are the forms q_ϑ of the theta characteristics of the curve
is a theorem of Mumford and is not formalized. Corollary 4.4 is formalized as a statement
about tuples of the group 2¹¹:M23; that such tuples are covers of the line, unramified over
the Galois closure, is the Riemann existence theorem and is not formalized. Theorem 7.2 is
formalized in the same way: the graph and the operator Φ are defined from the triple and
c₀, and their invariants are computed; that the components of the graph are the ovals of
X(ℝ), and that Φ is complex conjugation on Jac(X)[2], is the theory of real covers and is
not formalized.

## What is assumed

Nothing about M23 is assumed: the group is defined as the subgroup of `Equiv.Perm (Fin 23)`
generated by the two permutations printed by Huang et al., and its order, its conjugacy
tests and the Nielsen class are computed from them.

The two arithmetic theorems, 1.1 and 1.2, concern the Hurwitz algebra L. Mathlib has no
Riemann existence theorem and no Hurwitz spaces, so these theorems take one explicit
hypothesis, the structure `Nielsen.HurwitzData` in `M23/RealPoints.lean`:

* a bijection between the complex points of L and the inner Nielsen class, and
* the statement that complex conjugation acts on the classes by (a, b, c) ↦ (a⁻¹, c⁻¹, b⁻¹),
  which is Lemma 4.2 of [J] followed by a braid move.

It is an argument of those two theorems, not an axiom. No instance of it is constructed.
Everything else in the table is unconditional.

## What a reader has to trust

* The Lean kernel and Mathlib. Every theorem in the tables, except the rows marked
  "compiled", depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`;
  `M23/Audit.lean` checks this during the build and fails if it changes. The finite checks
  behind these theorems are evaluated by the kernel itself (`decide +kernel`).
* For the rows marked "compiled" (Table 1, Proposition 6.1, the centralizers, Theorem E
  (iv) and Proposition 7.4 for the five class vectors, Table 7, Corollary 6.2 in part, the
  57 class vectors of Result F), in addition, the Lean compiler.
  They depend on five evaluations by compiled code (`native_decide`), each of which
  visits all 10 200 960 elements of M23: `census_eq` in `M23/CensusCount.lean`,
  `cen_eq`, `ncensus_eq` in `M23/ClassCount.lean`, and `vcensus_eq`, `vcensus_eq_r` in
  `M23/ClassVecCount.lean` and `M23/ClassVecCountR.lean` (these two visit M23 once for
  each of fourteen pairs of entries). The functions that are run are the 220 lines of
  `M23Native/Census.lean`, `M23Native/Classes.lean` and `M23Native/ClassVec.lean`; what
  they compute is proved in `M23/Kit/Enum.lean`, `M23/Kit/Count.lean`,
  `M23/Kit/Orbit.lean`, `M23/Census.lean`, `M23/ClassVectors.lean` and
  `M23/ClassVecSearch.lean` and checked by the kernel. The audit lists these theorems
  separately and checks, for each, that it depends on the evaluations named there and on
  nothing else.
* The separate compiled test `Mathieu.LocalTails.tensor_check` in
  `M23/TailCertificate.lean` runs `M23Native/TailTensor.lean` on three
  characteristic-23 polynomials. The audit isolates this sixth evaluation.
  The conditional interpolation and lifting theorems have no compiler
  dependency. See [the proof boundary](../notes/local-tail-count.md#8-lean-proof-boundary).
* The seventh evaluation `Mathieu.LocalTails.Tail.checked_moments` in
  [Evaluation](M23/Monodromy/Evaluation.lean) checks four marked fibres.
  [Verify](M23/Monodromy/Verify.lean) proves soundness in the kernel.
  [The guards](M23/Monodromy/Audit.lean) isolate this dependency from the
  older tensor check and the [recognition proof](M23/Monodromy/Recognition.lean).
* No `sorry` or hand-written axioms.
* The statements. The definitions a reader should compare with the paper are short:
  `Nielsen.Ni`, `Nielsen.NiIn`, `Nielsen.Triple.Q₁`, `Q₂`, `mirror`, `kappa`, `braidOrbit`
  in `M23/Nielsen.lean`, `Nielsen.Triple.rho` (complex conjugation for three real branch
  points) in `M23/ClassVecSearch.lean`, and `Mathieu.M23`, `T`, `C2A`, `C23A`, `C23B`.

The certificate generators in `gen/` search for witnesses (a stabilizer chain, conjugating
elements, words, the list of conjugates of g1, combinations of code words, factorizations
into elements of odd order, paths in the oval graph, cocycles and dual linear forms, orbit
trees, one subgroup of order 23 from each orbit of the normalizer of ⟨g₂⟩,
representatives of conjugacy classes, words in a Singer cycle and an element of order 7
that give a transvection). Lean
checks these certificates, so a bug in
the scripts can make the build fail but cannot make a false statement pass.

## Build

Install Lean with `elan` (https://lean-lang.org/install/), then:

```bash
cd lean && lake exe cache get && lake build
```

`lake exe cache get` downloads the compiled Mathlib (about 7 GB unpacked); `lake build`
then checks this project in about eight minutes on four cores. The longest steps run on
one core each: the two compiled counts of Result F in `M23/ClassVecCount.lean` and
`M23/ClassVecCountR.lean` (about five minutes each; they run in parallel), the compiled
census (about a minute), the two compiled counts of `M23/ClassCount.lean` (about 40
seconds), and the kernel computation of `M23/TransitiveCheck.lean` (about a minute and a
half, with 5 GB of memory). The library `M23Native` is compiled to native
code with the C compiler that ships with Lean, so no other tool is needed.

To regenerate the data files in `M23/Data/` (they are committed, so this is optional):

```bash
cd lean && python3 gen/emit.py
```

## Layout

| Path | Content |
|---|---|
| `M23/Kit/Code.lean` | Permutations of 23 points as numbers (base 32 digits); the functions the kernel evaluates. No imports. |
| `M23/Kit/Perm.lean` | The link with `Equiv.Perm (Fin 23)`: `code` is injective and multiplicative. |
| `M23/Kit/Chain.lean` | Schreier and Sims: a chain that passes the test `wf` gives the order of the group and a membership test (`chain_spec`), and generators of the stabilizer of the first base point (`chain_stab`). |
| `M23/Kit/Conj.lean` | Conjugacy of 23-cycles by one membership test; the centralizer of a 23-cycle. |
| `M23/Kit/Lists.lean` | Lists and search trees closed under conjugation; elements of odd order. |
| `M23/Data/*.lean` | Generated certificates. |
| `M23/Group.lean` | M23 and its order. |
| `M23/Nielsen.lean` | Nielsen classes and braid orbits for three branch points, for any group. |
| `M23/Passport.lean` | The seven classes of (2A, 23A, 23B). |
| `M23/RealPoints.lean` | Real points, parity, and the hypothesis `HurwitzData`. |
| `M23/Achiral.lean` | Proposition 4.1, Theorem 4.4, Proposition 5.1, Theorems 1.1 to 1.3. |
| `M23/Normalizer.lean` | Lemma 7.1. |
| `M23/Parabolic.lean` | Parabolic cohomology of a tuple: exact sequence and dimension formula. |
| `M23/Cup.lean` | The cup product and Poincaré duality for parabolic cohomology. |
| `M23/Lagrangian.lean` | The abstract Lagrangian theorem. |
| `M23/PermModule.lean` | The permutation module kⁿ, the form u · v, the subspace P0, fixed spaces and cycles. |
| `M23/PerfectCode.lean` | Perfect binary codes: coset leaders, fixed spaces, Theorem 4.1 for any such code. |
| `M23/Kit/BitCode.lean`, `M23/Kit/Bits.lean` | Vectors of 𝔽₂²³ as bit masks, and the link with `Fin 23 → ZMod 2`. |
| `M23/Golay.lean` | The Golay code of M23: dimension, minimum weight, dual, perfectness. |
| `M23/Theta.lean` | Quadratic refinements of a symplectic form over 𝔽₂ with a Lagrangian. |
| `M23/ResultA.lean` | Result A for M23, the dimensions for the Nielsen class, theta characteristics. |
| `M23/Lifts.lean` | The semidirect product V ⋊ Γ, lifts of a tuple, the bijection with H¹par, and which lifts generate. |
| `M23/Irreducible.lean` | The even Golay code is irreducible under the 23-cycle. |
| `M23/Stabilizer.lean` | The point stabilizer of M23 is generated by elements of odd order. |
| `M23/ResultB.lean` | Corollary 4.4 for M23 and the fifteen lifts of Result B. |
| `M23/Conjugation.lean` | The real structure c₀ of the three real classes. |
| `M23/Steiner.lean` | The Steiner system S(4,7,23) from the Golay code. |
| `M23/CyclicCodes.lean` | The two cyclic Golay codes G± of Section 2.1: the factorization of z²³ − 1, perfectness, weight distribution, the Steiner systems S± and their symmetries. |
| `M23/CyclicSteiner.lean` | Lemma 2.1 for the conjugates of M23 and the sign of an element of order 23 (Definition 2.2). |
| `M23/Invariants.lean` | The invariants J5 and J7 and their stabilizers in Sym(23) (Proposition 8.1 (i)). |
| `M23/InvariantsLow.lean` | Invariants of degree at most five and the two orbits on five-subsets (Proposition 8.1 (ii)). |
| `M23/HeptadSums.lean` | Lemma 5.4: rational relations among roots permuted by M23, distinct heptad sums and duad sums. |
| `M23/Molien.lean` | Proposition 8.1 (iii): dimensions of the invariants as numbers of orbits on monomials, Burnside's lemma with Table 1, fixed monomials by cycle type (Table 7). |
| `M23/Tschirnhaus.lean` | Proposition 8.2: covariants are Tschirnhaus maps, by the Galois correspondence. |
| `M23/DuadHeptadFields.lean` | Corollary 6.2 without Perlis's theorem: degrees, non-isomorphism and Gassmann equivalence of the duad and heptad fields. |
| `M23/PerlisGroup.lean` | Perlis's theorem, the group theory: orbits of a decomposition group on the orbits of an inertia group, the twisted Burnside lemma, Möbius inversion over divisors. |
| `M23/PerlisPrimes.lean` | Perlis's theorem, the primes: the cosets of H and the primes of the fixed field over p, inertia degrees as orbit sizes, equal counts for equal permutation characters. |
| `M23/PerlisZeta.lean` | Perlis's theorem, the ideals: ideals counted by their prime factors, equal numbers of ideals of each norm, equal Dedekind zeta functions. |
| `M23/DuadHeptadZeta.lean` | Corollary 6.2, the zeta functions: the duad and heptad fields have the same Dedekind zeta function. |
| `M23/DuadHeptadF2.lean` | The duad and heptad permutation modules are not isomorphic over 𝔽₂ (`notes/M23_Artin_shadows.tex`, Theorem 2.3). |
| `M23/Labelling.lean` | Proposition 5.1 for an automorphism of order 23: the preserved cyclic Steiner system and the integer T₅. |
| `M23/Frobenius.lean` | Proposition 5.1 with Frobenius elements: at a prime where f is irreducible, a Frobenius element acts on the roots by an element of order 23. |
| `M23/Sylow.lean` | One class of involutions: a Sylow 2-subgroup, the class 2A, the centralizer of g₁. |
| `M23/RealRoots.lean` | Result E (i): involutions fix a heptad; real roots of a polynomial with group in M23. |
| `M23/Ovals.lean` | The oval graph of the three real classes and its number of components. |
| `M23/RealStructure.lean` | Conjugation on the parabolic cohomology of a triple with a real structure. |
| `M23/ConjCohomology.lean` | Conjugation on H¹par(P0) and on W_G for the three real rows: fixed spaces, the transvection. |
| `M23/Centralizer.lean` | The centralizer of g₁: generators, orbits on heptads and duads; stabilizers of a heptad and of a duad. |
| `M23Native/Census.lean` | The functions run as compiled code: sums over the products of the tables of a chain, cycle profiles, sets mapped to themselves. No imports; its library is compiled to native code. |
| `M23/Kit/Enum.lean` | What the compiled sum computes (`sumProds_chain`): the sum of a weight over the elements of the group of a chain, each once; reading the counters of a census. |
| `M23/CensusCount.lean` | Table 1 as data and the compiled count `census_eq`, one of the five census evaluations (the others are in `M23/ClassCount.lean`, `M23/ClassVecCount.lean` and `M23/ClassVecCountR.lean`). |
| `M23/Census.lean` | The census: cycle types (Table 1) and Proposition 6.1. |
| `M23/OrderEight.lean` | Proposition 7.4 for the class 8A: no involution inverts an element of order 8. |
| `M23/TransitiveCheck.lean` | Labels of the subgroups of order 23 and the kernel computation of the 163 orbits of the normalizer of ⟨g₂⟩ on them. |
| `M23/Transitive.lean` | The normalizer of ⟨g₂⟩ has order 253; transitive subgroups of M23. |
| `M23/Even.lean` | Cycle types of the generators; M23 lies in the alternating group. |
| `M23/FourTransitive.lean` | M23 is 4-transitive; the table entries of the first six levels of the chain. |
| `M23/Classes23.lean` | The two classes of elements of order 23 and the parity criterion. |
| `M23/AutSteiner.lean` | The automorphism group of the Steiner system is M23. |
| `M23/Bases.lean` | Explicit bases of H¹par(P0) and of W for the triple of Huang et al. |
| `M23Native/Classes.lean` | The functions run as compiled code for Nielsen classes and centralizers: inverse of a permutation, the count by the cycle type of x h y h⁻¹ with a test for real structures, the count of commuting elements. |
| `M23/Kit/Count.lean` | What these compiled functions compute; a set mapped to a set with fibers of equal size; reading a sum of flags. |
| `M23/ClassCount.lean` | The two compiled counts `ncensus_eq` (elements h by the cycle type of g₂ h g₃ h⁻¹) and `cen_eq` (centralizer orders of eleven elements). |
| `M23/ClassReps.lean` | Representatives of nine classes, their centralizer orders, and conjugacy by cycle type for 3A, 4A, 5A, 6A, 8A. |
| `M23/ClassVectors.lean` | Theorem E (iv) and Proposition 7.4: sizes and real classes of Ni^in(C, 23A, 23B) for C = 3A, 4A, 5A, 6A, 8A. |
| `M23Native/ClassVec.lean` | The functions run as compiled code for Result F: the orbit closure that tests transitivity, and the count by cycle type, transitivity and real structure, with a count of fixed points first. |
| `M23/Kit/Orbit.lean` | What the compiled orbit closure computes: `trans2` holds exactly when two permutations generate a transitive group. |
| `M23/ClassVecTheory.lean` | For any two entries y, z: every class of Ni(C₁, [y], [z]) is the class of ((y c)⁻¹, y, c), c = h z h⁻¹, for exactly \|C(y)\| \|C(z)\| elements h; membership by cycle type and transitivity. |
| `M23/ClassVecSearch.lean` | The fourteen searches of Result F: entries, centralizers, the class 2A by cycle type, complex conjugation for three real branch points, the real tests, the buckets of the compiled count. |
| `M23/ClassVecCount.lean`, `M23/ClassVecCountR.lean` | The compiled counts `vcensus_eq` (the five conjugate-pair searches) and `vcensus_eq_r` (the nine rational searches); the two files build in parallel. |
| `M23/ClassVectorsAll.lean` | Result F: sizes and real classes of the 57 rational three-point class vectors. |
| `M23/GL4.lean` | GL₄(𝔽₂) as a group of permutations of the 16 vectors, of order 20160, and the lemma of Theorem 4.8 (ii): orders 15 and 7 generate it. |
| `M23/Symplectic.lean` | The stabilizer P of a Lagrangian in Sp₈(𝔽₂), its order, and the group step of Theorem 2 of the four-qubit note. |
| `M23/Audit.lean` | Axiom audit, in two parts: kernel-checked theorems, and theorems that use a compiled evaluation. |
| `gen/` | Certificate search (Python 3, no dependencies). |
| `blueprint/` | The plan: `BLUEPRINT.md` and the script that generates it. |

## Conventions

The papers multiply permutations from left to right; Mathlib composes functions from right
to left. Passing to inverses identifies the two groups, so a cycle `(a b c …)` printed in
the papers is entered as the function sending `b` to `a`, `c` to `b`, and so on. Points are
numbered 0 to 22. With this dictionary every formula of the papers reads the same in Lean,
for example `g₁ * g₂ * g₃ = 1`. The theorems `generators_as_printed` and `table_as_printed`
state that the permutations used are the printed ones.

## How the count of seven is proved

A triple in the Nielsen class is conjugate to one of the form (x, g2, (x g2)⁻¹).

1. x is conjugate to g1. The 3795 conjugates of g1 are listed; the kernel checks that the
   list contains g1 and is closed under conjugation by g1 and g2.
2. x g2 is conjugate to g3⁻¹. For 23-cycles this is one membership test: a 23-cycle w is
   conjugate to d in M23 exactly when the unique conjugating permutation that fixes the
   point 0 lies in M23. The kernel runs it on the 3795 candidates; 161 = 7 · 23 pass.
3. The 161 are the conjugates, by the 23 powers of g2, of seven involutions a_i, and
   (a_i, g2, ·) is conjugate in M23 to row i of Table 1.
4. No two rows are conjugate, because the centralizer of g2 is ⟨g2⟩ and the seven lists of
   23 are disjoint.
5. Each row generates M23: g2 is written as a word in g1 and the second entry of the row.

## How the Golay code is handled

The seven fixed points of g1 form a heptad. The Golay code is defined as the span of the
images of its indicator vector under M23, so it is stable by definition. The images of the
heptad under the first twelve powers of g2 are a basis: the kernel checks that their span
is stable under g1 and g2, and evaluates all 4096 combinations once, which gives the
dimension 12 and the minimum weight 7. The equality G^⊥ = G ∩ P0 follows from
u · v = (u · 𝟙)(v · 𝟙) on the basis and a count of dimensions, and perfectness from the
count 2¹² (1 + 23 + 253 + 1771) = 2²³, as in the paper.

The theorem on Lagrangians is proved once, for any representation with an invariant
symmetric nondegenerate form and an invariant subspace equal to its orthogonal
(`M23/Lagrangian.lean`), then for any perfect code (`M23/PerfectCode.lean`), and only then
applied to M23. The dimensions 8 and 4 are obtained from the cycle numbers 15, 1, 1 of a
triple of the Nielsen class, with no matrix computation.

## How conjugation on cohomology is handled

For a real row the operator Φ is defined on tuples and descends to H¹par(P0). The dimension
of its fixed space is read from a certificate with two lists. The first gives cocycles z
with Φz - z a coboundary, so their classes are fixed; the second gives cocycles y for which
the classes Φy - y are independent. Independence is certified by linear forms on tuples
that vanish on coboundaries and are dual to the classes, so no basis of the cohomology and
no cup product is needed. Since the two lists have 5 + 3 = 8 (or 4 + 4) entries and
dim ker + dim range = 8, both dimensions follow. The same is done inside W_G, with
primitives in the Golay code and 3 + 1 = 4 (or 2 + 2) entries. The kernel checks the
certificates on bit masks; vectors of odd weight are moved to P0 by the equivariant
projection v ↦ v + (𝟙 · v)𝟙.

## How the census is handled

The elements of M23 are the products u₁ u₂ ⋯ u₆ of table entries of the stabilizer chain,
one from each level, and each element is such a product in one way (`M23/Kit/Chain.lean`).
The compiled function `sumProds` runs through these products with permutations stored as
arrays, and adds up a weight. `sumProds_chain` proves, for any chain that passes the tests
and any weight, that the result is the sum of the weight over the group.

The weight of an element is 2^(32 b), where b is its bucket: the position of its cycle
type in Table 1, or 12 for any other cycle type, or 13 if the element does not map as many
duads to themselves as heptads. The total is therefore a number whose digits in base 2³²
are the fourteen counters, and the compiled evaluation says that these are the twelve
numbers of Table 1 followed by 0 and 0.

The cycle type is computed as a profile: for each length j, the number of points on cycles
of length j. `card_per` proves that this number is j times the number of cycles of length
j in the cycle type of Mathlib, so the profile determines the cycle type
(`cycleType_eq_iff`). The sets mapped to themselves are counted over the lists of the 253
duads and the 253 heptads (`ncard_fixed`).

The statement on elements of order 8 needs no compiled code: by Sylow's theorem such an
element is conjugate to one of 16 elements of the subgroup of order 128 of `M23/Sylow.lean`,
and the kernel checks these against the 3795 involutions.

## How the class vectors (C, 23A, 23B) are counted

Every class of triples in Ni^in(C, 23A, 23B) has a representative ((g₂ c)⁻¹, g₂, c) with
c = h g₃ h⁻¹, h ∈ M23. Two elements h, h' give the same class exactly when h' = z h w with
z ∈ ⟨g₂⟩ and w ∈ ⟨g₃⟩ (these are the centralizers), and the 529 products are distinct
(`tri_fiber`). A triple of this shape generates M23 as soon as g₂ c has the cycle type of
C: the group is transitive and contains an element whose order does not divide 253
(`eq_M23_of_transitive`). Therefore 529 · |Ni^in(C, 23A, 23B)| is the number of h ∈ M23
for which g₂ h g₃ h⁻¹ has the cycle type of C, and the compiled count `ncensus_eq`
delivers this number for the five classes in one pass.

That the cycle type determines the class is proved by counting: the compiled count
`cen_eq` gives the order of the centralizer of a representative, so its class has
|M23| / |C(x)| elements, which is the number of elements of that cycle type in Table 1.

The class of the triple of h is fixed by complex conjugation exactly when some τ ∈ M23
satisfies τ p τ⁻¹ = p⁻¹ and τ g₂⁻¹ τ⁻¹ = c, where p = g₂ c. The second condition leaves 23
candidates τ = h u g₂ⁱ, where u is a fixed element with u g₂⁻¹ u⁻¹ = g₃
(`kappa_tri_iff`); the compiled count tests them for every h.

## How the 57 class vectors are counted

The method of the previous section works for any two entries. For each of fourteen pairs
(y, z), with y a representative of X and z = y⁻¹ for the five pairs of irrational classes,
and y, z representatives of C₂, C₃ for nine pairs of rational classes, every class of
Ni^in(C₁, [y], [z]) is the class of ((y c)⁻¹, y, c) with c = h z h⁻¹ for exactly
|C(y)| |C(z)| elements h (`ncard_search`; the products a h w with a ∈ C(y), w ∈ C(z) are
distinct because the centralizer of M23 is trivial). The triple of h lies in the Nielsen
class of C₁ exactly when y c has the cycle type of C₁ and ⟨y, c⟩ is transitive
(`triV_mem_Ni_iff`); the class 2A is determined by its cycle type because all involutions
are conjugate. The compiled count tests transitivity by closing the orbit of the point 0
under y and c, as a 23-bit mask (`trans2_iff`).

Complex conjugation acts by `kappa` for the conjugate pairs and, for three real branch
points with the base point between the first two, by (a, b, c) ↦ (a⁻¹, b⁻¹, b c⁻¹ b⁻¹); a
class with product one is fixed by the second exactly when some element inverts a and b
(`rhoCls_cls_iff`). In both cases the conjugating elements lie in a coset of C(y): h w for
the conjugate pairs, u w with u y u⁻¹ = y⁻¹ for the rational vectors, w ∈ C(y)
(`kappa_triV_iff`, `rho_triV_iff`). The search script lists C(y); the kernel checks that the
listed elements lie in M23 and commute with y, and `cen_eq` gives their number, so the list
is complete (`mem_cen_iff`). The compiled counts sort the elements h by the class of y c,
by transitivity and by the real test; they first count the fixed points of y c (the points
h j with y (h (z j)) = h j, without inverting h) and skip h when no class C₁ has that many.

The names 7A and 7B (and 11A, …, 15B) are fixed by representatives: 7A is the class of the
listed element `rep 5` of order 7, 7B the class of its inverse. The sizes and real counts
do not depend on this choice.

## How the lifts to 2¹¹:M23 are handled

The group 2¹¹:M23 is the semidirect product of G₀ and M23, built directly as pairs
(`Parabolic.Semi`). That lifts of a tuple are parabolic cocycles, and conjugation by G₀ is
the addition of a coboundary, is proved for any group and representation. The statement
that the nonzero classes generate follows the proof of Corollary 4.4 in the paper. The
subgroup generated by a lift maps onto M23, so it meets G₀ in a submodule. G₀ is
irreducible: for each of its 2047 nonzero vectors v the data give exponents j with
∑ g₂ʲ v = r₀, where r₀ and its ten shifts span G₀. If the intersection is zero, the
subgroup is the graph of a crossed homomorphism M23 → G₀. Such a map is γ ↦ N − γN for a
vector N of 𝔽₂²³ (Shapiro's lemma: the stabilizer M22 is generated by elements of odd
order, which is read off the stabilizer chain), the coset of N modulo G is then invariant,
so N lies in G because the leader of an invariant coset is zero, and the lift is a
coboundary. No character table and no cohomology of M22 from the literature is used.

## Differences from the paper

* **Proposition 4.1 holds for every group.** For three branch points the squares of the
  braid moves are simultaneous conjugations (`Nielsen.Triple.Q₁_Q₁`, `Q₂_Q₂`), so when the
  three conjugacy classes are distinct every braid orbit has six elements, one of each
  ordering (`Nielsen.ncard_braidOrbit`, `Nielsen.braidOrbit_inter_all`). The remark in the
  proof of Proposition 4.1 that this is a special feature of the passport does not hold;
  the proposition does.
* **Lemma 7.1 without the ATLAS.** The paper quotes Out(M23) = 1. The formal proof uses
  Sylow's theorem for the prime 23 and a check of 22 permutations.
* **Section 7.3.** The cycles printed by Huang et al. satisfy g1 g2 g3 = 1 when read in the
  right-action convention of the paper, with no inversion (`generators_as_printed`,
  `g₁_mul_g₂_mul_g₃`). The sentence saying that they follow a left-action convention should
  be checked against this.
* **Result B (iv) for all seven classes.** The count of sixteen classes of lifts, fifteen of
  them generating 2¹¹:M23, holds for every triple of Ni(2A, 23A, 23B), not only for the
  triple of Huang et al. (`card_lifts_Ni`, `lifts_generate_Ni`). The irreducibility of G₀
  that it uses holds already for the cyclic group generated by a 23-cycle.
* **Theorem 4.8 (ii) without the ATLAS.** The paper quotes the maximal subgroups of A₈ for
  the fact that elements of orders 15 and 7 generate GL₄(𝔽₂). The formal proof
  (`GL4.eq_top_of_orders`) conjugates the element of order 15 to a generator of a fixed
  Singer group (Sylow's theorem for the prime 5, and a check that the centralizer of an
  element of order 5 of the Singer group is the Singer group). By Sylow's theorem for the
  prime 7 it is then enough to treat the 384 elements y of order 7 that fix the first
  basis vector, and for each of them a listed word in the Singer cycle and y is a
  transvection. The kernel checks all of it; no compiled code is used.
* **Result A needs transitivity only.** The formal statement asks that the tuple generate
  a transitive subgroup of M23, which is the connectedness of the cover; no element of
  order 23 is used, in contrast with the proof of Theorem 4.1 (b) in the paper.
* **Parity.** Corollary 3.2 is proved for any ℚ-algebra with finitely many complex points,
  in terms of the number of those points. For a finite étale algebra this number is the
  degree, a fact not needed here because `HurwitzData` supplies the count directly.
