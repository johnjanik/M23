/-
Axiom audit.

**Kernel-checked theorems.**  Each `#guard_msgs` block of the first part fails the build if
the theorem below it starts to depend on anything other than the three standard axioms of
Lean with Mathlib (`propext`, `Classical.choice`, `Quot.sound`).  In particular no theorem
there uses `sorry`, a custom axiom, or compiled evaluation.

**Theorems that use compiled evaluations.**  The last part lists the theorems that depend
on the six compiled evaluations covered in this file (`native_decide`).
The separate audit in `M23.Monodromy.Audit` covers the seventh evaluation
`Mathieu.LocalTails.Tail.checked_moments` and its applications.
The evaluations covered here are
`Mathieu.census_eq` in `M23.CensusCount`, `Mathieu.cen_eq`, `Mathieu.ncensus_eq` in
`M23.ClassCount`, and `Mathieu.vcensus_eq`, `Mathieu.vcensus_eq_r` in `M23.ClassVecCount`
and `M23.ClassVecCountR`, plus `Mathieu.LocalTails.tensor_check` in `M23.TailCertificate`.  Lean records such an evaluation as an axiom named after the
theorem, for example `Mathieu.census_eq._native.native_decide.ax_1_1`; it stands for trust
in the Lean compiler and in the compiled functions of `M23Native.Census`,
`M23Native.Classes`, `M23Native.ClassVec` and `M23Native.TailTensor`.
The guards pin the dependency: each theorem uses the evaluations listed with it and the
three standard axioms, and nothing else.

The theorems `theorem_1_1` and `theorem_1_2` are conditional: they take an argument of type
`Nielsen.HurwitzData`, the hypothesis from geometry described in `M23.RealPoints`.  A
hypothesis is an argument of the theorem, not an axiom, so it does not appear below; it
appears in the statement.
-/
import M23.Achiral
import M23.FixedPoint
import M23.LocalTails
import M23.FramedLifts
import M23.AffinePatch
import M23.CentralDatum
import M23.MomentRecurrence
import M23.TensorDescent
import M23.TailRecurrence
import M23.TailArithmetic
import M23.TailCertificate
import M23.Normalizer
import M23.Lagrangian
import M23.ResultB
import M23.Conjugation
import M23.Steiner
import M23.RealRoots
import M23.Ovals
import M23.ConjCohomology
import M23.AchiralTate
import M23.Centralizer
import M23.Census
import M23.OrderEight
import M23.Transitive
import M23.Even
import M23.FourTransitive
import M23.Classes23
import M23.AutSteiner
import M23.Bases
import M23.ClassVectors
import M23.GL4
import M23.Symplectic
import M23.HeptadSums
import M23.Molien
import M23.Tschirnhaus
import M23.DuadHeptadFields
import M23.Labelling
import M23.ClassVectorsAll
import M23.PerlisZeta
import M23.DuadHeptadZeta
import M23.DuadHeptadF2
import M23.Frobenius
import M23.CyclicCodes
import M23.CyclicSteiner
import M23.Invariants
import M23.InvariantsLow

/-- info: 'Mathieu.card_M23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_M23

/-- info: 'Mathieu.ncard_NiIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.ncard_NiIn

/-- info: 'Mathieu.NiIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.NiIn_eq

/-- info: 'Mathieu.C23A_ne_C23B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.C23A_ne_C23B

/-- info: 'Mathieu.proposition_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.proposition_4_1

/-- info: 'Mathieu.theorem_4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theorem_4_4

/-- info: 'Mathieu.proposition_5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.proposition_5_1

/-- info: 'Mathieu.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theorem_1_1

/-- info: 'Mathieu.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theorem_1_2

/-- info: 'Mathieu.theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theorem_1_3

/-- info: 'Mathieu.centralizer_M23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.centralizer_M23

/-- info: 'Mathieu.normalizer_M23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.normalizer_M23

/-- info: 'Nielsen.ncard_braidOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nielsen.ncard_braidOrbit

/-- info: 'Nielsen.card_realPt_modEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nielsen.card_realPt_modEq

/-! ### Parabolic cohomology (abstract part of Results A and B) -/

/-- info: 'Parabolic.finrank_H1par' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.finrank_H1par

/-- info: 'Parabolic.H1par.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.H1par.exact

/-- info: 'Parabolic.cup_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.cup_nondegenerate

/-- info: 'Parabolic.IsLagrangian.finrank_H1par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.IsLagrangian.finrank_H1par_eq

/-- info: 'Parabolic.IsLagrangian.orthogonal_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.IsLagrangian.orthogonal_W

/-! ### Perfect codes, the Golay code, Result A and the dimensions of Result B -/

/-- info: 'PerfectCode.isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.isLagrangian

/-- info: 'PerfectCode.exists_fixed_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.exists_fixed_lift

/-- info: 'PerfectCode.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.admissible

/-- info: 'PerfectCode.finrank_fixed_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.finrank_fixed_even

/-- info: 'PerfectCode.finrank_H1par_P0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.finrank_H1par_P0

/-- info: 'Mathieu.golay_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.golay_stable

/-- info: 'Mathieu.finrank_golay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_golay

/-- info: 'Mathieu.min_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.min_weight

/-- info: 'Mathieu.golay_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.golay_orth

/-- info: 'Mathieu.golay_perfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.golay_perfect

/-- info: 'Mathieu.golay_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.golay_lagrangian

/-- info: 'Mathieu.resultA_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.resultA_exact

/-- info: 'Mathieu.resultA_genus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.resultA_genus

/-- info: 'Mathieu.resultA_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.resultA_half

/-- info: 'Mathieu.resultA_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.resultA_lagrangian

/-- info: 'Mathieu.cupP0_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cupP0_nondegenerate

/-- info: 'Mathieu.finrank_H1par_Ni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_H1par_Ni

/-- info: 'Mathieu.finrank_WG_Ni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_WG_Ni

/-- info: 'Mathieu.orthogonal_WG_Ni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.orthogonal_WG_Ni

/-- info: 'Mathieu.resultB_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.resultB_dimensions

/-- info: 'Parabolic.cup_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.cup_self

/-- info: 'PerfectCode.cup_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.cup_self

/-- info: 'PerfectCode.eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.eq_sup

/-- info: 'Mathieu.cupP0_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cupP0_self

/-- info: 'Mathieu.golay_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.golay_eq_sup

/-! ### Theta characteristics (GM Proposition 4.5) -/

/-- info: 'Theta.exists_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.exists_refines

/-- info: 'Theta.Refines.existsUnique_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.Refines.existsUnique_shift

/-- info: 'Theta.Refines.shift_vanishes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.Refines.shift_vanishes_iff

/-- info: 'Theta.Refines.signSum_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.Refines.signSum_shift

/-- info: 'Theta.Refines.sum_coset_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.Refines.sum_coset_eq_zero

/-- info: 'Theta.Refines.ker_domRestrict₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.Refines.ker_domRestrict₂

/-- info: 'Mathieu.exists_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.exists_theta

/-- info: 'Mathieu.theta_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theta_vanishing

/-- info: 'Mathieu.theta_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theta_parity

/-- info: 'Mathieu.theta_coset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theta_coset

/-- info: 'Mathieu.theta_linear_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theta_linear_forms

/-- info: 'Mathieu.theta_count_Ni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.theta_count_Ni

/-! ### Lifts to `2¹¹ : M₂₃` (GM Corollary 4.4, Theorem B(3)) -/

/-- info: 'Parabolic.mem_Zpar_iff_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.mem_Zpar_iff_lift

/-- info: 'Parabolic.lift_conj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.lift_conj_iff

/-- info: 'Parabolic.liftEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.liftEquiv

/-- info: 'Parabolic.closure_lift_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.closure_lift_eq_top

/-- info: 'Parabolic.closure_lift_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.closure_lift_ne_top

/-- info: 'Parabolic.generates_iff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.generates_iff_ne_zero

/-- info: 'PermModule.crossed_eq_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PermModule.crossed_eq_coboundary

/-- info: 'PerfectCode.mem_of_forall_sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.mem_of_forall_sub_mem

/-- info: 'PerfectCode.h1Vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PerfectCode.h1Vanishes

/-- info: 'M23.Kit.chain_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.chain_stab

/-- info: 'Mathieu.golay_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.golay_irreducible

/-- info: 'Mathieu.stabilizer_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.stabilizer_odd

/-- info: 'Mathieu.repG_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.repG_irreducible

/-- info: 'Mathieu.repG_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.repG_h1

/-- info: 'Mathieu.card_twoM23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_twoM23

/-- info: 'Mathieu.liftsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.liftsEquiv

/-- info: 'Mathieu.wgEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.wgEquiv

/-- info: 'Mathieu.corollary_lifting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.corollary_lifting

/-- info: 'Mathieu.lift_generates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.lift_generates_iff

/-- info: 'Mathieu.card_lifts_Ni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_lifts_Ni

/-- info: 'Mathieu.lifts_generate_Ni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.lifts_generate_Ni

/-- info: 'Mathieu.resultB_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.resultB_lifts

/-! ### The real structure `c₀` and the Steiner system -/

/-- info: 'Mathieu.c₀_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.c₀_unique

/-- info: 'Mathieu.card_fix_c₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_fix_c₀

/-- info: 'Mathieu.card_fix_c₀_g₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_fix_c₀_g₁

/-- info: 'Mathieu.card_fix_c₀_mul_g₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_fix_c₀_mul_g₁

/-- info: 'Mathieu.real_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.real_structure

/-- info: 'Mathieu.weight7_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.weight7_orbit

/-- info: 'Mathieu.isHeptad_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isHeptad_iff

/-- info: 'Mathieu.heptad_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.heptad_inter

/-- info: 'Mathieu.steiner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.steiner

/-- info: 'Mathieu.ncard_heptads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.ncard_heptads

/-! ### One class of involutions; Result E (i) -/

/-- info: 'Mathieu.exists_conj_mem_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.exists_conj_mem_of_card

/-- info: 'Mathieu.card_Syl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_Syl

/-- info: 'Mathieu.involution_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.involution_conj

/-- info: 'Mathieu.involution_mem_C2A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.involution_mem_C2A

/-- info: 'Mathieu.mem_classTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.mem_classTree_iff

/-- info: 'Mathieu.ncard_C2A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.ncard_C2A

/-- info: 'Mathieu.card_centralizer_G₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_centralizer_G₁

/-- info: 'Mathieu.involution_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.involution_fix

/-- info: 'Mathieu.involution_fix_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.involution_fix_card

/-- info: 'Mathieu.real_roots_heptad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.real_roots_heptad

/-- info: 'Mathieu.card_real_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_real_roots

/-! ### Result E (iii): the oval graph -/

/-- info: 'Mathieu.card_connectedComponent_induce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_connectedComponent_induce

/-- info: 'Mathieu.oval_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.oval_infinity

/-- info: 'Mathieu.card_ovals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_ovals

/-- info: 'Mathieu.card_ovals'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_ovals'

/-! ### Complex conjugation on parabolic cohomology -/

/-- info: 'Parabolic.conjT_dif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.conjT_dif

/-- info: 'Parabolic.conjT_cob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.conjT_cob

/-- info: 'Parabolic.rel_conjT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.rel_conjT

/-- info: 'Parabolic.conjH_conjH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.conjH_conjH

/-- info: 'Parabolic.conjH_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.conjH_map

/-- info: 'Parabolic.conjH_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.conjH_mem_range

/-- info: 'Parabolic.linearIndependent_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.linearIndependent_mk

/-- info: 'Parabolic.finrank_ker_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.finrank_ker_range

/-- info: 'Parabolic.finrank_fixed_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Parabolic.finrank_fixed_restrict

/-- info: 'Mathieu.isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isReal

/-- info: 'Mathieu.conjP_conjP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.conjP_conjP

/-- info: 'Mathieu.conjP_mem_WG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.conjP_mem_WG

/-- info: 'Mathieu.finrank_fixed_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_fixed_of_cert

/-- info: 'Mathieu.finrank_fixed_W_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_fixed_W_of_cert

/-- info: 'Mathieu.finrank_fixed_conjP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_fixed_conjP

/-- info: 'Mathieu.finrank_fixed_conjQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_fixed_conjQ

/-- info: 'Mathieu.conjQ_transvection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.conjQ_transvection

/-- info: 'Mathieu.finrank_range_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_range_conj

/-! ### Local tail arithmetic and counting under PatchData -/

/-- info: 'Mathieu.LocalTails.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.preserves

/-- info: 'Mathieu.LocalTails.monodromy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.monodromy

/-- info: 'Mathieu.LocalTails.tail7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.tail7

/-- info: 'Mathieu.LocalTails.tail8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.tail8

/-- info: 'Mathieu.LocalTails.new_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.new_tails

/-- info: 'Mathieu.LocalTails.opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.opposite

/-- info: 'Mathieu.LocalTails.positions7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.positions7

/-- info: 'Mathieu.LocalTails.positions8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.positions8

/-- info: 'Mathieu.LocalTails.frobenius_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.frobenius_inverse

/-- info: 'Mathieu.LocalTails.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.lower

/-- info: 'Mathieu.LocalTails.exhaust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.exhaust

/-- info: 'Mathieu.LocalTails.inertia_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.inertia_fibre

/-- info: 'Mathieu.LocalTails.local_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.local_orbit

/-- info: 'Mathieu.LocalTails.local_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.local_degrees

/-- info: 'Mathieu.LocalTails.harmonic_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.harmonic_unique

/-! ### Galois descent with explicit geometric hypotheses -/

/-- info: 'Mathieu.FixedPoint.descends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.FixedPoint.descends

/-- info: 'Mathieu.FixedPoint.unique_rational_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.FixedPoint.unique_rational_witness

/-! ### Real Tate quotients (row 1 intersection supplied as a hypothesis) -/

/-- info: 'Mathieu.AchiralTate.dimensions_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.AchiralTate.dimensions_rows

/-- info: 'Mathieu.AchiralTate.norm_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.AchiralTate.norm_chain

/-- info: 'Mathieu.AchiralTate.dim_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.AchiralTate.dim_image

/-- info: 'Mathieu.AchiralTate.image_rows_of_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.AchiralTate.image_rows_of_intersection

/-! ### The centralizer of `g₁` on heptads and duads -/

/-- info: 'Mathieu.orbit_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.orbit_of_cert

/-- info: 'Mathieu.card_Cen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_Cen

/-- info: 'Mathieu.card_centralizer_g₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_centralizer_g₁

/-- info: 'Mathieu.Cen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Cen_eq

/-- info: 'Mathieu.mem_Cen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.mem_Cen_iff

/-- info: 'Mathieu.cen_orbits_heptads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cen_orbits_heptads

/-- info: 'Mathieu.cen_orbits_duads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cen_orbits_duads

/-- info: 'Mathieu.cen_moves_duad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cen_moves_duad

/-- info: 'Mathieu.heptad_stabilizer_moves_duad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.heptad_stabilizer_moves_duad

/-- info: 'Mathieu.stabilizers_not_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.stabilizers_not_conj

/-- info: 'M23.Kit.sumProds_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.sumProds_chain

/-- info: 'M23.Kit.card_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.card_bucket

/-- info: 'Mathieu.card_per' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_per

/-- info: 'Mathieu.cycleType_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cycleType_eq_iff

/-- info: 'Mathieu.ncard_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.ncard_fixed

/-- info: 'Mathieu.not_inverted_of_pow_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.not_inverted_of_pow_eight

/-- info: 'Mathieu.not_inverted_of_orderOf_eq_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.not_inverted_of_orderOf_eq_eight

/-- info: 'Mathieu.card_Nrm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_Nrm

/-- info: 'Mathieu.closure_eq_M23_of_pow_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.closure_eq_M23_of_pow_23

/-- info: 'Mathieu.eq_M23_of_conj_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.eq_M23_of_conj_not_mem

/-- info: 'Mathieu.eq_M23_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.eq_M23_of_transitive

/-- info: 'Mathieu.cycleType_g₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cycleType_g₁

/-- info: 'Mathieu.cycleType_g₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cycleType_g₂

/-- info: 'Mathieu.cycleType_g₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cycleType_g₃

/-- info: 'Mathieu.M23_le_alternatingGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.M23_le_alternatingGroup

/-- info: 'Mathieu.fourTransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.fourTransitive

/-- info: 'Mathieu.exists_mem_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.exists_mem_apply

/-- info: 'Mathieu.level_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.level_entry

/-- info: 'Mathieu.centralizer_g₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.centralizer_g₂

/-- info: 'Mathieu.conj_of_order_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.conj_of_order_23

/-- info: 'Mathieu.mk_eq_C23A_or_C23B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.mk_eq_C23A_or_C23B

/-- info: 'Mathieu.C23B_eq_mk_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.C23B_eq_mk_inv

/-- info: 'Mathieu.conj_g₂_iff_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.conj_g₂_iff_even

/-- info: 'Mathieu.conj_g₃_iff_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.conj_g₃_iff_odd

/-- info: 'Mathieu.mem_M23_of_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.mem_M23_of_pres

/-- info: 'Mathieu.AutS_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.AutS_eq

/-- info: 'Mathieu.eq_one_of_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.eq_one_of_pres

/-- info: 'Mathieu.cls_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cls_linearIndependent

/-- info: 'Mathieu.basisH1par' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.basisH1par

/-- info: 'Mathieu.basisH1par_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.basisH1par_apply

/-- info: 'Mathieu.basisWG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.basisWG

/-- info: 'Mathieu.basisWG_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.basisWG_coe

/-- info: 'Mathieu.WG_eq_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.WG_eq_span

/-- info: 'M23.Kit.ncard_eq_mul_of_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.ncard_eq_mul_of_fibers

/-- info: 'M23.Kit.card_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.card_flag

/-- info: 'M23.Kit.invA_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.invA_arr

/-- info: 'M23.Kit.realTest_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.realTest_arr

/-- info: 'M23.Kit.commutes_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.commutes_arr

/-- info: 'Mathieu.cycleType_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.cycleType_rep

/-- info: 'Mathieu.rep_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.rep_mem

/-- info: 'Mathieu.kappa_tri_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.kappa_tri_iff

/-- info: 'Mathieu.real_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.real_iff

/-- info: 'Mathieu.realB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.realB_iff

/-- info: 'Mathieu.GL4.card_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.GL4.card_L

/-- info: 'Mathieu.GL4.eq_L_of_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.GL4.eq_L_of_orders

/-- info: 'Mathieu.GL4.range_toPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.GL4.range_toPerm

/-- info: 'Mathieu.GL4.eq_top_of_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.GL4.eq_top_of_orders

/-! ### The two cyclic Golay codes and their Steiner systems (GM Section 2.1) -/

/-- info: 'Mathieu.X_pow_23_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.X_pow_23_sub_one

/-- info: 'Mathieu.Gplus_perfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Gplus_perfect

/-- info: 'Mathieu.Gminus_perfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Gminus_perfect

/-- info: 'Mathieu.weights_Gplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.weights_Gplus

/-- info: 'Mathieu.weights_Gminus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.weights_Gminus

/-- info: 'Mathieu.steiner_Gplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.steiner_Gplus

/-- info: 'Mathieu.steiner_Gminus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.steiner_Gminus

/-- info: 'Mathieu.ncard_blocks_Gplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.ncard_blocks_Gplus

/-- info: 'Mathieu.ncard_blocks_Gminus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.ncard_blocks_Gminus

/-- info: 'Mathieu.isBlock_shift_Gplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isBlock_shift_Gplus

/-- info: 'Mathieu.isBlock_shift_Gminus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isBlock_shift_Gminus

/-- info: 'Mathieu.isBlock_mul_Gplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isBlock_mul_Gplus

/-- info: 'Mathieu.isBlock_mul_Gminus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isBlock_mul_Gminus

/-- info: 'Mathieu.isBlock_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isBlock_neg_iff

/-- info: 'Mathieu.map_neg_Gplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.map_neg_Gplus

/-- info: 'Mathieu.Gplus_ne_Gminus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Gplus_ne_Gminus

/-! ### Two cyclic Steiner systems and the sign of an element of order 23 (GM Lemma 2.1, Definition 2.2) -/

/-- info: 'Mathieu.map_golay_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.map_golay_of_shift

/-- info: 'Mathieu.steiner_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.steiner_of_shift

/-- info: 'Mathieu.steiner_of_shift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.steiner_of_shift_mem

/-- info: 'Mathieu.map_alphaP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.map_alphaP

/-- info: 'Mathieu.map_alphaM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.map_alphaM

/-- info: 'Mathieu.isPlus_or_isMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isPlus_or_isMinus

/-- info: 'Mathieu.not_isPlus_and_isMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.not_isPlus_and_isMinus

/-- info: 'Mathieu.map_labelling_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.map_labelling_eq

/-- info: 'Mathieu.isMinus_g₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isMinus_g₂

/-- info: 'Mathieu.isPlus_g₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isPlus_g₃

/-- info: 'Mathieu.sign_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.sign_pow

/-- info: 'Mathieu.isPlus_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isPlus_pow_iff

/-! ### The invariants J5 and J7 (GM Proposition 8.1 (i)) -/

/-- info: 'Mathieu.isHeptad_of_fives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isHeptad_of_fives

/-- info: 'Mathieu.mem_M23_of_fives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.mem_M23_of_fives

/-- info: 'Mathieu.rename_J5_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.rename_J5_iff

/-- info: 'Mathieu.rename_J7_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.rename_J7_iff

/-! ### Invariants of degree at most five (GM Proposition 8.1 (ii)) -/

/-- info: 'Mathieu.isSymmetric_of_totalDegree_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.isSymmetric_of_totalDegree_le_four

/-- info: 'Mathieu.exists_isSymmetric_sub_J5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.exists_isSymmetric_sub_J5

/-- info: 'Mathieu.orbit_five_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.orbit_five_iff

/-- info: 'Mathieu.card_fiveSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_fiveSet

/-- info: 'Mathieu.card_not_fiveSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_not_fiveSet

/-! ### The stabilizer of W in Sp8(F2) and two Frobenius generators (four-qubit note, Theorem 2) -/

/-- info: 'Mathieu.Sp.eq_D_mul_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Sp.eq_D_mul_R

/-- info: 'Mathieu.Sp.D_R_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Sp.D_R_D

/-- info: 'Mathieu.Sp.card_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Sp.card_P

/-- info: 'Mathieu.Sp.closure_eq_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Sp.closure_eq_P

/-- info: 'Mathieu.Sp.closure_g_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.Sp.closure_g_h

/-- info: 'Mathieu.sum_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.sum_smul_eq

/-- info: 'Mathieu.relation_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.relation_eq_zero

/-- info: 'Mathieu.heptad_sums_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.heptad_sums_ne

/-- info: 'Mathieu.duad_sums_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.duad_sums_ne

/-- info: 'Mathieu.heptad_sums_ne_of_gal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.heptad_sums_ne_of_gal

/-- info: 'Mathieu.duad_sums_ne_of_gal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.duad_sums_ne_of_gal

/-- info: 'Mathieu.fixCnt_eq_of_cycleType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.fixCnt_eq_of_cycleType

/-- info: 'Mathieu.fixCnt_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.fixCnt_blocks

/-- info: 'Mathieu.dp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.dp_spec

/-- info: 'Mathieu.fixCnt_blockRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.fixCnt_blockRep

/-- info: 'Mathieu.card_orbits_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.card_orbits_mul

/-- info: 'Mathieu.finrank_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_invariants

/-- info: 'Mathieu.natDegree_minpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.natDegree_minpoly

/-- info: 'Mathieu.exists_unique_tschirnhaus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.exists_unique_tschirnhaus

/-- info: 'Mathieu.finrank_duadField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_duadField

/-- info: 'Mathieu.finrank_heptadField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.finrank_heptadField

/-- info: 'Mathieu.duadField_not_equiv_heptadField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.duadField_not_equiv_heptadField

/-- info: 'Mathieu.exists_shift_labelling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.exists_shift_labelling

/-- info: 'Mathieu.labelling_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.labelling_criterion

/-- info: 'Mathieu.labelling_criterion_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.labelling_criterion_int

/-- info: 'Mathieu.labelling_of_order_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.labelling_of_order_23

/-- info: 'Mathieu.frobenius_order_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.frobenius_order_23

/-- info: 'Mathieu.exists_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.exists_frobenius

/-- info: 'Mathieu.labelling_of_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.labelling_of_frobenius

/-! ### Perlis's theorem (Gassmann's criterion, used for GM Corollary 6.2) -/

/-- info: 'Perlis.card_mul_card_fixedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Perlis.card_mul_card_fixedBy

/-- info: 'Perlis.card_orbitSize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Perlis.card_orbitSize_eq

/-- info: 'Perlis.inertiaDeg_psi_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Perlis.inertiaDeg_psi_mul

/-- info: 'Perlis.card_primes_inertiaDeg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Perlis.card_primes_inertiaDeg_eq

/-- info: 'Perlis.card_absNorm_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Perlis.card_absNorm_eq_of_equiv

/-- info: 'Perlis.card_absNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Perlis.card_absNorm_eq

/-- info: 'Perlis.dedekindZeta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Perlis.dedekindZeta_eq

/-! ### Result F: the 57 class vectors, the kernel-checked parts -/

/-- info: 'Nielsen.rhoCls_cls_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Nielsen.rhoCls_cls_iff

/-- info: 'M23.Kit.trans2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23.Kit.trans2_iff

/-- info: 'Mathieu.ncard_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.ncard_search

/-- info: 'Mathieu.triV_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.triV_fiber

/-- info: 'Mathieu.triV_mem_Ni_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.triV_mem_Ni_iff

/-- info: 'Mathieu.kappa_triV_iff_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.kappa_triV_iff_comm

/-- info: 'Mathieu.rho_triV_iff_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.rho_triV_iff_comm

/-- info: 'Mathieu.mk_eq_C2A_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.mk_eq_C2A_iff

/-- info: 'Mathieu.vb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.vb_eq

/-- info: 'Mathieu.passports_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.passports_census

/-- info: 'Mathieu.LocalTails.adic_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.adic_ext

/-- info: 'Mathieu.LocalTails.boundary_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.boundary_lift

/-- info: 'Mathieu.LocalTails.boundary_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.boundary_commutes

/-- info: 'Mathieu.LocalTails.Descent.etale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Descent.etale

/-- info: 'Mathieu.LocalTails.Descent.lifting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Descent.lifting

/-- info: 'Mathieu.LocalTails.Descent.equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Descent.equivariant

/-- info: 'Mathieu.LocalTails.Descent.natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Descent.natural

/-- info: 'Mathieu.LocalTails.TwoTail.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.TwoTail.independent

/-- info: 'Mathieu.LocalTails.TwoTail.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.TwoTail.step

/-- info: 'Mathieu.LocalTails.TwoTail.tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.TwoTail.tags

/-- info: 'Mathieu.LocalTails.locations_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.locations_injective

/-- info: 'Mathieu.LocalTails.location_signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.location_signature

/-- info: 'Mathieu.LocalTails.location_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.location_harmonic

/-- info: 'Mathieu.LocalTails.Reduction.patchData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Reduction.patchData

/-- info: 'Mathieu.LocalTails.Reduction.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Reduction.unique

/-- info: 'Mathieu.LocalTails.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.singleton

/-- info: 'Mathieu.LocalTails.projector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.projector

/-- info: 'Mathieu.LocalTails.Interpolation.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Interpolation.evaluation

/-- info: 'Mathieu.LocalTails.split_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.split_eval

/-- info: 'Mathieu.LocalTails.decode_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.decode_add

/-- info: 'Mathieu.LocalTails.decode_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.decode_mul

/-- info: 'Mathieu.LocalTails.euler_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.euler_slot

/-- info: 'Mathieu.LocalTails.taylor_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.taylor_row

/-- info: 'Mathieu.LocalTails.jet_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.jet_zero

/-- info: 'Mathieu.LocalTails.Interpolation.vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Interpolation.vanishes

/-- info: 'Mathieu.LocalTails.Interpolation.detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Interpolation.detects

/-- info: 'Mathieu.LocalTails.Interpolation.preservesFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Interpolation.preservesFive

/-- info: 'Mathieu.LocalTails.Interpolation.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Interpolation.group

/-- info: 'Mathieu.LocalTails.Affine.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.regular

/-- info: 'Mathieu.LocalTails.Affine.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.descend

/-- info: 'Mathieu.LocalTails.Affine.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.glue

/-- info: 'Mathieu.LocalTails.Affine.glueHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.glueHom

/-- info: 'Mathieu.LocalTails.Affine.commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.commute

/-- info: 'Mathieu.LocalTails.Central.fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.fourier

/-- info: 'Mathieu.LocalTails.Central.orbit_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.orbit_log

/-- info: 'Mathieu.LocalTails.Central.logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.logarithmic

/-- info: 'Mathieu.LocalTails.Central.central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.central

/-- info: 'Mathieu.LocalTails.Relation.reduceTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Relation.reduceTerm

/-- info: 'Mathieu.LocalTails.Bound.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Bound.reduce

/-- info: 'Mathieu.LocalTails.Bound.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Bound.action

/-- info: 'Mathieu.LocalTails.vand_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.vand_bound

/-- info: 'Mathieu.LocalTails.vand_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.vand_ne

/-- info: 'Mathieu.LocalTails.MomentJets.numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.MomentJets.numerator

/-- info: 'Mathieu.LocalTails.MomentJets.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.MomentJets.tensor

/-- info: 'Mathieu.LocalTails.MomentJets.remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.MomentJets.remainder

/-- info: 'Mathieu.LocalTails.MomentJets.interpolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.MomentJets.interpolation

/-- info: 'Mathieu.LocalTails.MomentJets.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.MomentJets.group

/-- info: 'Mathieu.LocalTails.divided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.divided

/-- info: 'Mathieu.LocalTails.rootRelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.rootRelation

/-- info: 'Mathieu.LocalTails.Series.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.kernel

/-- info: 'Mathieu.LocalTails.Series.truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.truncate

/-- info: 'Mathieu.LocalTails.Series.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.cost

/-- info: 'Mathieu.LocalTails.Series.jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.jets

/-- info: 'Mathieu.LocalTails.Series.hensel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.hensel

/-- info: 'Mathieu.LocalTails.Series.Centre.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.Centre.spec

/-- info: 'Mathieu.LocalTails.Series.Centre.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.Centre.group

/-- info: 'Mathieu.LocalTails.Series.Case.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.Case.factor

/-- info: 'Mathieu.LocalTails.Series.Case.simple_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.Case.simple_fibre

/-- info: 'Mathieu.LocalTails.Series.Case.exists_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.Case.exists_centre

/-- info: 'Mathieu.LocalTails.Series.sorted_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.sorted_pass

/-- info: 'Mathieu.LocalTails.Series.tensor_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.tensor_rule

/-- info: 'Mathieu.LocalTails.Series.recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.recurrence

/-- info: 'Mathieu.LocalTails.Series.slot_of_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.slot_of_division

/-- info: 'Mathieu.LocalTails.Series.verify_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.verify_rows

/-- info: 'Mathieu.LocalTails.Series.case_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.case_group

/-! ### Theorems that use compiled evaluations -/

/-- info: 'Mathieu.LocalTails.tensor_check' depends on axioms: [propext,
 Quot.sound,
 Mathieu.LocalTails.tensor_check._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.tensor_check

/--
info: 'Mathieu.census_eq' depends on axioms: [propext, Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.census_eq

/--
info: 'Mathieu.card_cycleType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.card_cycleType

/--
info: 'Mathieu.cycleType_mem_table1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.cycleType_mem_table1

/--
info: 'Mathieu.card_fixed_duads_eq_card_fixed_heptads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.card_fixed_duads_eq_card_fixed_heptads

/--
info: 'Mathieu.cen_eq' depends on axioms: [propext, Mathieu.cen_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.cen_eq

/--
info: 'Mathieu.ncensus_eq' depends on axioms: [propext, Mathieu.ncensus_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncensus_eq

/--
info: 'Mathieu.card_centralizer_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.card_centralizer_rep

/--
info: 'Mathieu.conj_rep_of_cycleType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.conj_rep_of_cycleType

/--
info: 'Mathieu.mk_eq_Cl_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.mk_eq_Cl_iff

/--
info: 'Mathieu.tri_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.tri_fiber

/--
info: 'Mathieu.ncard_classVector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.ncensus_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncard_classVector

/--
info: 'Mathieu.ncard_real_classVector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.ncensus_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncard_real_classVector

/--
info: 'Mathieu.ncard_classVectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.ncensus_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncard_classVectors

/--
info: 'Mathieu.ncard_real_classVectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.ncensus_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncard_real_classVectors

/--
info: 'Mathieu.sum_fixCnt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.sum_fixCnt

/--
info: 'Mathieu.natCard_orbits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.natCard_orbits

/--
info: 'Mathieu.finrank_invariants_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.finrank_invariants_table

/--
info: 'Mathieu.ncard_fixed_conj_duad_eq_heptad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncard_fixed_conj_duad_eq_heptad

/--
info: 'Mathieu.card_fixedBy_duad_eq_heptad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.card_fixedBy_duad_eq_heptad

/--
info: 'Mathieu.dedekindZeta_duadField_eq_heptadField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.dedekindZeta_duadField_eq_heptadField

/-- info: 'Mathieu.no_equivariant_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.no_equivariant_equiv

/-- info: 'Mathieu.duad_image_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.duad_image_le

/-- info: 'Mathieu.fixed_golay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.fixed_golay

/-- info: 'Mathieu.vcensus_eq' depends on axioms: [propext, Mathieu.vcensus_eq._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.vcensus_eq

/-- info: 'Mathieu.vcensus_eq_r' depends on axioms: [propext, Mathieu.vcensus_eq_r._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.vcensus_eq_r

/--
info: 'Mathieu.mem_cen_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.mem_cen_iff

/--
info: 'Mathieu.kappa_triV_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.kappa_triV_iff

/--
info: 'Mathieu.rho_triV_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.rho_triV_iff

/--
info: 'Mathieu.mk_eq_rcl_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.mk_eq_rcl_iff

/--
info: 'Mathieu.triV_mem_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.triV_mem_iff

/--
info: 'Mathieu.rationalPassports_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq_r._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.rationalPassports_spec

/--
info: 'Mathieu.pairPassports_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq_r._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.pairPassports_spec

/--
info: 'Mathieu.ncard_2A_7A_7B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq_r._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncard_2A_7A_7B

/--
info: 'Mathieu.ncard_2A_14A_14B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.cen_eq._native.native_decide.ax_1_1,
 Mathieu.census_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq._native.native_decide.ax_1_1,
 Mathieu.vcensus_eq_r._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Mathieu.ncard_2A_14A_14B
