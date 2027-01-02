import M23.Wewers.AdicExample
import M23.Wewers.Split

/-! Axiom regression tests for affine and coefficient-adic patching. -/

/- Finite affine sources and their two restriction maps -/

/-- info: 'Mathieu.LocalTails.Affine.Pairs.match_on_overlap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.match_on_overlap

/-- info: 'Mathieu.LocalTails.Affine.Pairs.left_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.left_injective

/-- info: 'Mathieu.LocalTails.Affine.Pairs.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.lift

/-- info: 'Mathieu.LocalTails.Affine.Pairs.open_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.open_equiv

/-- info: 'Mathieu.LocalTails.Affine.Pairs.reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.reflect

/-- info: 'Mathieu.LocalTails.Affine.Pairs.approximate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.approximate

/-- info: 'Mathieu.LocalTails.Affine.approximate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.approximate

/-- info: 'Mathieu.LocalTails.Affine.dense_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.dense_image

/-- info: 'Mathieu.LocalTails.Affine.dense_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.dense_overlap

/-- info: 'Mathieu.LocalTails.Affine.dense_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.dense_open

/-- info: 'Mathieu.LocalTails.Affine.torsion_detected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.torsion_detected

/-- info: 'Mathieu.LocalTails.Affine.descend_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.descend_span

/-- info: 'Mathieu.LocalTails.Affine.open_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.open_lattice

/-- info: 'Mathieu.LocalTails.Affine.finite_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.finite_pairs

/-- info: 'Mathieu.LocalTails.Affine.recover_thickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.recover_thickening

/-- info: 'Mathieu.LocalTails.Affine.recover_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.recover_completion

/-- info: 'Mathieu.LocalTails.Affine.recover_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.recover_tensor

/-- info: 'Mathieu.LocalTails.Affine.effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.effective

/-- info: 'Mathieu.LocalTails.Affine.Effective.projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Effective.projective

/-- info: 'Mathieu.LocalTails.Affine.flat_of_base_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.flat_of_base_changes

/-- info: 'Mathieu.LocalTails.Affine.flat_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.flat_of_pieces

/-- info: 'Mathieu.LocalTails.Affine.projective_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.projective_of_pieces

/-- info: 'Mathieu.LocalTails.Affine.Pairs.unique_of_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.unique_of_reflect

/-- info: 'Mathieu.LocalTails.Affine.Pairs.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.unique

/-- info: 'Mathieu.LocalTails.Affine.effective_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.effective_of_equiv

/-- info: 'Mathieu.LocalTails.Affine.patch_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.patch_boundary

/- Actions and fixed sections -/

/-- info: 'Mathieu.LocalTails.Affine.Pairs.action' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.action

/-- info: 'Mathieu.LocalTails.Affine.Pairs.action_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.action_unique

/-- info: 'Mathieu.LocalTails.Affine.Pairs.faithful_action' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.faithful_action

/-- info: 'Mathieu.LocalTails.Affine.Pairs.boundary_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.boundary_action

/-- info: 'Mathieu.LocalTails.Affine.Pairs.invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.invariants

/-- info: 'Mathieu.LocalTails.Affine.Pairs.faithfullyFlat_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.faithfullyFlat_of_open

/- Reduction and coefficient-adic patching -/

/-- info: 'Mathieu.LocalTails.Affine.Pairs.reduce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.reduce

/-- info: 'Mathieu.LocalTails.Affine.Pairs.reduce_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.reduce_surjective

/-- info: 'Mathieu.LocalTails.Affine.Pairs.ker_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.ker_reduce

/-- info: 'Mathieu.LocalTails.Affine.Pairs.reduction_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.reduction_equiv

/-- info: 'Mathieu.LocalTails.Affine.torsion_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.torsion_difference

/-- info: 'Mathieu.LocalTails.Affine.coefficient_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.coefficient_reduction

/-- info: 'Mathieu.LocalTails.Affine.Pairs.adic_regular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.adic_regular

/-- info: 'Mathieu.LocalTails.Affine.Pairs.adic_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.adic_reflect

/-- info: 'Mathieu.LocalTails.Affine.Pairs.adic_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.adic_complete

/-- info: 'Mathieu.LocalTails.Affine.Pairs.adic_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.adic_difference

/-- info: 'Mathieu.LocalTails.Affine.finite_of_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.finite_of_reduction

/-- info: 'Mathieu.LocalTails.Affine.Pairs.adic_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.adic_patch

/-- info: 'Mathieu.LocalTails.Affine.Pairs.AdicPatch.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.AdicPatch.level

/-- info: 'Mathieu.LocalTails.Affine.Pairs.AdicPatch.quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.AdicPatch.quotient

/-- info: 'Mathieu.LocalTails.Affine.Pairs.adic_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.adic_bijective

/-- info: 'Mathieu.LocalTails.Affine.Pairs.adic_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.adic_unique

/-- info: 'Mathieu.LocalTails.Affine.Pairs.finite_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Pairs.finite_restrict

/-- info: 'Mathieu.LocalTails.Affine.closed_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.closed_chart

/-- info: 'Mathieu.LocalTails.Affine.patch_adic_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.patch_adic_boundary

/- Witnesses and the marked counterexample -/

/-- info: 'Mathieu.LocalTails.Affine.IdentityChart.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.IdentityChart.identity

/-- info: 'Mathieu.LocalTails.Affine.IdentityChart.controls23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.IdentityChart.controls23

/-- info: 'Mathieu.LocalTails.Affine.Split.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Split.source

/-- info: 'Mathieu.LocalTails.Affine.Split.patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Split.patch

/-- info: 'Mathieu.LocalTails.Affine.Split.switch_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Split.switch_test

/-- info: 'Mathieu.LocalTails.Affine.Split.relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Split.relabel

/-- info: 'Mathieu.LocalTails.Affine.Split.no_preserving_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Split.no_preserving_map

/-- info: 'Mathieu.LocalTails.Affine.Split.split23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.Split.split23

/-- info: 'Mathieu.LocalTails.Affine.AdicExample.boundary23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.AdicExample.boundary23

/-- info: 'Mathieu.LocalTails.Affine.AdicExample.patch23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.AdicExample.patch23

/-- info: 'Mathieu.LocalTails.Affine.AdicExample.residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.AdicExample.residue

/-- info: 'Mathieu.LocalTails.Affine.AdicExample.level_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.AdicExample.level_card

/-- info: 'Mathieu.LocalTails.Affine.AdicExample.controls23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Affine.AdicExample.controls23
