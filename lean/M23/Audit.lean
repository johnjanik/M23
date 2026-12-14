/-
Axiom audit.

Each `#guard_msgs` block fails the build if the theorem below it starts to depend on
anything other than the three standard axioms of Lean with Mathlib (`propext`,
`Classical.choice`, `Quot.sound`).  In particular no theorem here uses `sorry`, a custom
axiom, or compiled evaluation (`native_decide`, which would show up as `Lean.ofReduceBool`
and `Lean.trustCompiler`).

The theorems `theorem_1_1` and `theorem_1_2` are conditional: they take an argument of type
`Nielsen.HurwitzData`, the hypothesis from geometry described in `M23.RealPoints`.  A
hypothesis is an argument of the theorem, not an axiom, so it does not appear below; it
appears in the statement.
-/
import M23.Achiral
import M23.Normalizer
import M23.Lagrangian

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
