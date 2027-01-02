import M23.Wewers.AdicExample
import M23.Wewers.Split
import M23.Wewers.TwoTails

/-! Axiom regression tests for patching and the two pairs of tail covers. -/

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

/- Central Kummer cover and both marked transforms -/

/-- info: 'Mathieu.LocalTails.Central.generic_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.generic_cover

/-- info: 'Mathieu.LocalTails.Central.affine_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.affine_line

/-- info: 'Mathieu.LocalTails.Central.affine_etale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.affine_etale

/-- info: 'Mathieu.LocalTails.Central.recover_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.recover_equation

/-- info: 'Mathieu.LocalTails.Central.ratio_eq_kummer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.ratio_eq_kummer

/-- info: 'Mathieu.LocalTails.Central.integralEquation_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.integralEquation_map

/-- info: 'Mathieu.LocalTails.Central.generic_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.generic_equation

/-- info: 'Mathieu.LocalTails.Central.purely_inseparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.purely_inseparable

/-- info: 'Mathieu.LocalTails.Central.covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.covariance

/-- info: 'Mathieu.LocalTails.Central.marked_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.marked_origin

/-- info: 'Mathieu.LocalTails.Central.marked_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.marked_infinity

/-- info: 'Mathieu.LocalTails.Central.geometric_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.geometric_witness

/-- info: 'Mathieu.LocalTails.Central.scaledPower_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.scaledPower_identity

/-- info: 'Mathieu.LocalTails.Central.scaledPower_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.scaledPower_map

/-- info: 'Mathieu.LocalTails.Central.scaled_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.scaled_rhs

/-- info: 'Mathieu.LocalTails.Tail.jet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.jet_eq

/-- info: 'Mathieu.LocalTails.Tail.below_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.below_jump

/-- info: 'Mathieu.LocalTails.Tail.at_jump_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.at_jump_iff

/-- info: 'Mathieu.LocalTails.Tail.fresh_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.fresh_obstruction

/-- info: 'Mathieu.LocalTails.Tail.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.transform

/-- info: 'Mathieu.LocalTails.Tail.Transform.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Transform.normalize

/-- info: 'Mathieu.LocalTails.Tail.marked_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.marked_charts

/- Reduced auxiliary covers -/

/-- info: 'Mathieu.LocalTails.Auxiliary.etale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.etale

/-- info: 'Mathieu.LocalTails.Auxiliary.simply_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.simply_transitive

/-- info: 'Mathieu.LocalTails.Auxiliary.zero_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.zero_card

/-- info: 'Mathieu.LocalTails.Auxiliary.zero_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.zero_stabilizer

/-- info: 'Mathieu.LocalTails.Auxiliary.model_ramification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.model_ramification

/-- info: 'Mathieu.LocalTails.Auxiliary.two_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.two_pairs

/-- info: 'Mathieu.LocalTails.Auxiliary.model_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.model_prime

/-- info: 'Mathieu.LocalTails.Auxiliary.model_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.model_domain

/-- info: 'Mathieu.LocalTails.Auxiliary.model_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.model_finrank

/-- info: 'Mathieu.LocalTails.Auxiliary.model_galois' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.model_galois

/-- info: 'Mathieu.LocalTails.Auxiliary.modelGaloisEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Auxiliary.modelGaloisEquiv_apply

/- Tame quotient charts with their 23-adic structure maps -/

/-- info: 'Mathieu.LocalTails.TailBasis.rank23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.TailBasis.rank23

/-- info: 'Mathieu.LocalTails.Tail.jumps' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.jumps

/-- info: 'Mathieu.LocalTails.Tail.jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.jacobian

/-- info: 'Mathieu.LocalTails.Tail.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.basis

/-- info: 'Mathieu.LocalTails.Tail.lift_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lift_point

/-- info: 'Mathieu.LocalTails.Tail.formally_etale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.formally_etale

/-- info: 'Mathieu.LocalTails.Tail.principal_etale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.principal_etale

/-- info: 'Mathieu.LocalTails.Tail.new_etale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.new_etale

/-- info: 'Mathieu.LocalTails.Tail.tame_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.tame_at

/-- info: 'Mathieu.LocalTails.Tail.lift_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lift_parameter

/-- info: 'Mathieu.LocalTails.Tail.critical_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.critical_card

/-- info: 'Mathieu.LocalTails.Tail.simple_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.simple_card

/-- info: 'Mathieu.LocalTails.Tail.tame_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.tame_levels

/-- info: 'Mathieu.LocalTails.Tail.expanded_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.expanded_fails

/-- info: 'Mathieu.LocalTails.Tail.change_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.change_parameter

/-- info: 'Mathieu.LocalTails.Tail.level_reduction_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.level_reduction_mk

/-- info: 'Mathieu.LocalTails.Tail.completedMap_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.completedMap_target

/-- info: 'Mathieu.LocalTails.Tail.completedMap_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.completedMap_basis

/-- info: 'Mathieu.LocalTails.Tail.completed_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.completed_transition

/-- info: 'Mathieu.LocalTails.Tail.completed_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.completed_regular

/-- info: 'Mathieu.LocalTails.Tail.completed_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.completed_nontrivial

/-- info: 'Mathieu.LocalTails.Tail.complete_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.complete_source

/- Generic closures and the lifted action -/

/-- info: 'Mathieu.LocalTails.Tail.generic_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_irreducible

/-- info: 'Mathieu.LocalTails.Tail.generic_separable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_separable

/-- info: 'Mathieu.LocalTails.Tail.generic_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_parameter

/-- info: 'Mathieu.LocalTails.Tail.generic_galois' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_galois

/-- info: 'Mathieu.LocalTails.Tail.generic_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_generated

/-- info: 'Mathieu.LocalTails.Tail.generic_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_embeddings

/-- info: 'Mathieu.LocalTails.Tail.generic_preprimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_preprimitive

/-- info: 'Mathieu.LocalTails.Tail.generic_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_cycle

/-- info: 'Mathieu.LocalTails.WittBase.charZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.WittBase.charZero

/-- info: 'Mathieu.LocalTails.WittBase.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.WittBase.complete

/-- info: 'Mathieu.LocalTails.WittBase.lift_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.WittBase.lift_root

/-- info: 'Mathieu.LocalTails.WittAction.lift_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.WittAction.lift_injective

/-- info: 'Mathieu.LocalTails.WittAction.lift_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.WittAction.lift_reduction

/-- info: 'Mathieu.LocalTails.FixedLift.invariant_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.FixedLift.invariant_fraction

/-- info: 'Mathieu.LocalTails.FixedLift.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.FixedLift.cover

/-- info: 'Mathieu.LocalTails.WittFixed.base_eq_fieldRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.WittFixed.base_eq_fieldRange

/- Comparison at the generic point and the joint witness -/

/-- info: 'Mathieu.LocalTails.Tail.lift_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lift_sheet

/-- info: 'Mathieu.LocalTails.Tail.lift_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lift_splits

/-- info: 'Mathieu.LocalTails.Tail.lift_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lift_coordinates

/-- info: 'Mathieu.LocalTails.Tail.lift_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lift_equivariant

/-- info: 'Mathieu.LocalTails.Tail.lifted_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lifted_base

/-- info: 'Mathieu.LocalTails.Tail.parameter_from_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.parameter_from_base

/-- info: 'Mathieu.LocalTails.Tail.lifted_galois' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lifted_galois

/-- info: 'Mathieu.LocalTails.Tail.lifted_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lifted_closure

/-- info: 'Mathieu.LocalTails.Tail.permutation_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.permutation_transitive

/-- info: 'Mathieu.LocalTails.Tail.recognize_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.recognize_lift

/-- info: 'Mathieu.LocalTails.Tail.attachments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.attachments

/-- info: 'Mathieu.LocalTails.Tail.two_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.two_tails
