import M23.Monodromy.IntegralResult

/-!
The common DVR, local normalizations and special-map calculations use
standard axioms. Only the final identification uses the earlier moment check.
-/

/-- info: 'Mathieu.LocalTails.Central.Branch.change_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.change_parameter

/-- info: 'Mathieu.LocalTails.Central.Branch.domain_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.domain_of_coprime

/-- info: 'Mathieu.LocalTails.Central.Branch.factor_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.factor_section

/-- info: 'Mathieu.LocalTails.Central.Branch.injective_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.injective_on_chart

/-- info: 'Mathieu.LocalTails.Central.Branch.normal_of_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.normal_of_denominator

/-- info: 'Mathieu.LocalTails.Central.Branch.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.normalize

/-- info: 'Mathieu.LocalTails.Central.Branch.normalized_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.normalized_sections

/-- info: 'Mathieu.LocalTails.Central.Branch.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.separate

/-- info: 'Mathieu.LocalTails.Central.Branch.weight_coprime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.Branch.weight_coprime

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.base_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.base_injective

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.characteristic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.characteristic

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.complete

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.complete_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.complete_basis

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.complete_dvr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.complete_dvr

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.complete_of_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.complete_of_pow

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.divides_index' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.divides_index

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.domain

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.dvr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.dvr

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.finite_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.finite_degree

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.fraction_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.fraction_degree

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.prime_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.prime_poly

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.rank

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.reduction_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.reduction_ker

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.reduction_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.reduction_surjective

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.root_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.root_pow

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.tame_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.tame_root

/-- info: 'Mathieu.LocalTails.Central.RamifiedBase.witt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.RamifiedBase.witt_prime

/-- info: 'Mathieu.LocalTails.Central.actual_dlog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.actual_dlog

/-- info: 'Mathieu.LocalTails.Central.central_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.central_parameter

/-- info: 'Mathieu.LocalTails.Central.chart_hensel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.chart_hensel

/-- info: 'Mathieu.LocalTails.Central.chart_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.chart_unit

/-- info: 'Mathieu.LocalTails.Central.compatible_scales' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.compatible_scales

/-- info: 'Mathieu.LocalTails.Central.coord_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.coord_ne

/-- info: 'Mathieu.LocalTails.Central.coordinate_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.coordinate_C

/-- info: 'Mathieu.LocalTails.Central.coordinate_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.coordinate_X

/-- info: 'Mathieu.LocalTails.Central.divide_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.divide_difference

/-- info: 'Mathieu.LocalTails.Central.divide_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.divide_power

/-- info: 'Mathieu.LocalTails.Central.infinity_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.infinity_expression

/-- info: 'Mathieu.LocalTails.Central.integral_dvr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.integral_dvr

/-- info: 'Mathieu.LocalTails.Central.label_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.label_root

/-- info: 'Mathieu.LocalTails.Central.no_unbounded_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.no_unbounded_scales

/-- info: 'Mathieu.LocalTails.Central.omega_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.omega_character

/-- info: 'Mathieu.LocalTails.Central.order_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.order_witnesses

/-- info: 'Mathieu.LocalTails.Central.power_affine_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.power_affine_closure

/-- info: 'Mathieu.LocalTails.Central.primitive_wild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.primitive_wild

/-- info: 'Mathieu.LocalTails.Central.reducedY_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.reducedY_equation

/-- info: 'Mathieu.LocalTails.Central.reducedY_generates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.reducedY_generates

/-- info: 'Mathieu.LocalTails.Central.reducedY_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.reducedY_not_mem

/-- info: 'Mathieu.LocalTails.Central.reduced_affine_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.reduced_affine_closure

/-- info: 'Mathieu.LocalTails.Central.reduced_affine_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.reduced_affine_free

/-- info: 'Mathieu.LocalTails.Central.reduced_central_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.reduced_central_map

/-- info: 'Mathieu.LocalTails.Central.reduced_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.reduced_degree

/-- info: 'Mathieu.LocalTails.Central.scaledPower_monic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.scaledPower_monic

/-- info: 'Mathieu.LocalTails.Central.signed_residues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.signed_residues

/-- info: 'Mathieu.LocalTails.Central.wild_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Central.wild_lift

/-- info: 'Mathieu.LocalTails.Infinity.completionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Infinity.completionEquiv

/-- info: 'Mathieu.LocalTails.IntegralNode.Side.generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Side.generic

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.Represents.symm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.Represents.symm

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.Represents.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.Represents.trans

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.atlas

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.closed

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.closed_origin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.closed_origin

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.cover

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.different_middle' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.different_middle

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.disjoint_ends' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.disjoint_ends

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.disjoint_sections' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.disjoint_sections

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.distinct_nodes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.distinct_nodes

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.generic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.generic

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.graph_equations' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.graph_equations

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.graph_projective' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.graph_projective

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.involutive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.involutive

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.join_ends' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.join_ends

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.join_middle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.join_middle

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.join_opposite' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.join_opposite

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.join_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.join_tail

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.left_coverage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.left_coverage

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.middle_chart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.middle_chart

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.middle_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.middle_injective

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.mirror_equations' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.mirror_equations

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.mirror_mirror' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.mirror_mirror

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.mirror_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.mirror_projective

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.mirror_represents' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.mirror_represents

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.normalize_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.normalize_eq

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.normalize_projective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.normalize_projective

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.normalize_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.normalize_scale

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.normalize_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.normalize_twice

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.normalized_marks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.normalized_marks

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.of_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.of_left

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.reflect_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.reflect_twice

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.represents_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.represents_refl

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.rescale_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.rescale_iff

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.tail_chart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.tail_chart

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.tail_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.tail_injective

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.tame_point' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.tame_point

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.traces' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.traces

/-- info: 'Mathieu.LocalTails.IntegralNode.Triple.wild_point' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.Triple.wild_point

/-- info: 'Mathieu.LocalTails.IntegralNode.axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.axes

/-- info: 'Mathieu.LocalTails.IntegralNode.axes_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.axes_fibre

/-- info: 'Mathieu.LocalTails.IntegralNode.base_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.base_mem

/-- info: 'Mathieu.LocalTails.IntegralNode.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.change

/-- info: 'Mathieu.LocalTails.IntegralNode.coeff_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.coeff_injective

/-- info: 'Mathieu.LocalTails.IntegralNode.cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.cofinal

/-- info: 'Mathieu.LocalTails.IntegralNode.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.complete

/-- info: 'Mathieu.LocalTails.IntegralNode.complete_monic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.complete_monic

/-- info: 'Mathieu.LocalTails.IntegralNode.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.completed

/-- info: 'Mathieu.LocalTails.IntegralNode.completedResidue_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.completedResidue_of

/-- info: 'Mathieu.LocalTails.IntegralNode.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.cover

/-- info: 'Mathieu.LocalTails.IntegralNode.exact_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.exact_power

/-- info: 'Mathieu.LocalTails.IntegralNode.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.ext

/-- info: 'Mathieu.LocalTails.IntegralNode.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.extend

/-- info: 'Mathieu.LocalTails.IntegralNode.finite_injective_of_equal_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.finite_injective_of_equal_dim

/-- info: 'Mathieu.LocalTails.IntegralNode.finite_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.finite_local

/-- info: 'Mathieu.LocalTails.IntegralNode.finite_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.finite_map

/-- info: 'Mathieu.LocalTails.IntegralNode.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.free

/-- info: 'Mathieu.LocalTails.IntegralNode.generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.generators

/-- info: 'Mathieu.LocalTails.IntegralNode.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.glue

/-- info: 'Mathieu.LocalTails.IntegralNode.hat_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.hat_dimension

/-- info: 'Mathieu.LocalTails.IntegralNode.hat_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.hat_injective

/-- info: 'Mathieu.LocalTails.IntegralNode.hat_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.hat_normal

/-- info: 'Mathieu.LocalTails.IntegralNode.in_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.in_power

/-- info: 'Mathieu.LocalTails.IntegralNode.intermediate_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.intermediate_radical

/-- info: 'Mathieu.LocalTails.IntegralNode.kernel_completedResidue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.kernel_completedResidue

/-- info: 'Mathieu.LocalTails.IntegralNode.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.layer

/-- info: 'Mathieu.LocalTails.IntegralNode.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.line

/-- info: 'Mathieu.LocalTails.IntegralNode.local_generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.local_generation

/-- info: 'Mathieu.LocalTails.IntegralNode.monic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.monic

/-- info: 'Mathieu.LocalTails.IntegralNode.natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.natural

/-- info: 'Mathieu.LocalTails.IntegralNode.nodeIdeal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.nodeIdeal_eq

/-- info: 'Mathieu.LocalTails.IntegralNode.node_generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.node_generation

/-- info: 'Mathieu.LocalTails.IntegralNode.node_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.node_map

/-- info: 'Mathieu.LocalTails.IntegralNode.node_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.node_maximal

/-- info: 'Mathieu.LocalTails.IntegralNode.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.normalize

/-- info: 'Mathieu.LocalTails.IntegralNode.origin_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.origin_surjective

/-- info: 'Mathieu.LocalTails.IntegralNode.origin_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.origin_u

/-- info: 'Mathieu.LocalTails.IntegralNode.origin_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.origin_v

/-- info: 'Mathieu.LocalTails.IntegralNode.parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.parameters

/-- info: 'Mathieu.LocalTails.IntegralNode.point_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.point_u

/-- info: 'Mathieu.LocalTails.IntegralNode.point_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.point_v

/-- info: 'Mathieu.LocalTails.IntegralNode.poly_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.poly_power

/-- info: 'Mathieu.LocalTails.IntegralNode.power_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.power_coeff

/-- info: 'Mathieu.LocalTails.IntegralNode.power_equiv_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.power_equiv_of

/-- info: 'Mathieu.LocalTails.IntegralNode.power_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.power_normal

/-- info: 'Mathieu.LocalTails.IntegralNode.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.prod

/-- info: 'Mathieu.LocalTails.IntegralNode.prod_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.prod_ne_zero

/-- info: 'Mathieu.LocalTails.IntegralNode.quadratic_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.quadratic_normal

/-- info: 'Mathieu.LocalTails.IntegralNode.reduce_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.reduce_coeff

/-- info: 'Mathieu.LocalTails.IntegralNode.scale_relation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.scale_relation

/-- info: 'Mathieu.LocalTails.IntegralNode.section_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.section_pair

/-- info: 'Mathieu.LocalTails.IntegralNode.series_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.series_complete

/-- info: 'Mathieu.LocalTails.IntegralNode.side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.side

/-- info: 'Mathieu.LocalTails.IntegralNode.smoothing_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.smoothing_eq

/-- info: 'Mathieu.LocalTails.IntegralNode.special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.special

/-- info: 'Mathieu.LocalTails.IntegralNode.special_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.special_completion

/-- info: 'Mathieu.LocalTails.IntegralNode.sum_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.sum_mem

/-- info: 'Mathieu.LocalTails.IntegralNode.surj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.surj

/-- info: 'Mathieu.LocalTails.IntegralNode.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.target

/-- info: 'Mathieu.LocalTails.IntegralNode.thick_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.thick_le

/-- info: 'Mathieu.LocalTails.IntegralNode.thickness_values' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.thickness_values

/-- info: 'Mathieu.LocalTails.IntegralNode.uv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.IntegralNode.uv

/-- info: 'Mathieu.LocalTails.Marking.AxisData.puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.AxisData.puncture

/-- info: 'Mathieu.LocalTails.Marking.LocalPair.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.LocalPair.completed

/-- info: 'Mathieu.LocalTails.Marking.LocalPair.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.LocalPair.injective

/-- info: 'Mathieu.LocalTails.Marking.LocalPair.maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.LocalPair.maximal

/-- info: 'Mathieu.LocalTails.Marking.LocalPair.powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.LocalPair.powers

/-- info: 'Mathieu.LocalTails.Marking.LocalPair.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.LocalPair.range

/-- info: 'Mathieu.LocalTails.Marking.Node.branch_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.branch_surjective

/-- info: 'Mathieu.LocalTails.Marking.Node.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.complete

/-- info: 'Mathieu.LocalTails.Marking.Node.crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.crossing

/-- info: 'Mathieu.LocalTails.Marking.Node.end_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.end_ext

/-- info: 'Mathieu.LocalTails.Marking.Node.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.ext

/-- info: 'Mathieu.LocalTails.Marking.Node.ker_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.ker_left

/-- info: 'Mathieu.LocalTails.Marking.Node.ker_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.ker_right

/-- info: 'Mathieu.LocalTails.Marking.Node.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.lift

/-- info: 'Mathieu.LocalTails.Marking.Node.origin_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.origin_power

/-- info: 'Mathieu.LocalTails.Marking.Node.pair_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.pair_power

/-- info: 'Mathieu.LocalTails.Marking.Node.preserves_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.preserves_of

/-- info: 'Mathieu.LocalTails.Marking.Node.preserves_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.preserves_sub

/-- info: 'Mathieu.LocalTails.Marking.Node.residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.Node.residue

/-- info: 'Mathieu.LocalTails.Marking.RationalPoint.surj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.RationalPoint.surj

/-- info: 'Mathieu.LocalTails.Marking.align_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.align_groups

/-- info: 'Mathieu.LocalTails.Marking.atZero_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.atZero_C

/-- info: 'Mathieu.LocalTails.Marking.atZero_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.atZero_X

/-- info: 'Mathieu.LocalTails.Marking.atZero_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.atZero_point

/-- info: 'Mathieu.LocalTails.Marking.atZero_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.atZero_poly

/-- info: 'Mathieu.LocalTails.Marking.axis_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.axis_left

/-- info: 'Mathieu.LocalTails.Marking.axis_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.axis_right

/-- info: 'Mathieu.LocalTails.Marking.base_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.base_fixed

/-- info: 'Mathieu.LocalTails.Marking.central_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.central_data

/-- info: 'Mathieu.LocalTails.Marking.centre_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.centre_count

/-- info: 'Mathieu.LocalTails.Marking.clear_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.clear_mono

/-- info: 'Mathieu.LocalTails.Marking.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.connected

/-- info: 'Mathieu.LocalTails.Marking.cross_equiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.cross_equiv_apply

/-- info: 'Mathieu.LocalTails.Marking.cross_equiv_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.cross_equiv_u

/-- info: 'Mathieu.LocalTails.Marking.cross_equiv_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.cross_equiv_v

/-- info: 'Mathieu.LocalTails.Marking.cross_noetherian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.cross_noetherian

/-- info: 'Mathieu.LocalTails.Marking.diagonal_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.diagonal_finite

/-- info: 'Mathieu.LocalTails.Marking.diagonal_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.diagonal_mem

/-- info: 'Mathieu.LocalTails.Marking.evaluate_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.evaluate_sub

/-- info: 'Mathieu.LocalTails.Marking.evaluate_sub_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.evaluate_sub_order

/-- info: 'Mathieu.LocalTails.Marking.finite_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.finite_induced

/-- info: 'Mathieu.LocalTails.Marking.finite_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.finite_pi

/-- info: 'Mathieu.LocalTails.Marking.finite_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.finite_prod

/-- info: 'Mathieu.LocalTails.Marking.finite_subring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.finite_subring

/-- info: 'Mathieu.LocalTails.Marking.flipLaurent_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.flipLaurent_apply

/-- info: 'Mathieu.LocalTails.Marking.flipLaurent_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.flipLaurent_involutive

/-- info: 'Mathieu.LocalTails.Marking.from_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.from_axis

/-- info: 'Mathieu.LocalTails.Marking.function_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.function_ext

/-- info: 'Mathieu.LocalTails.Marking.horizontal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.horizontal_eq

/-- info: 'Mathieu.LocalTails.Marking.horizontal_generates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.horizontal_generates

/-- info: 'Mathieu.LocalTails.Marking.horizontal_inertia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.horizontal_inertia

/-- info: 'Mathieu.LocalTails.Marking.horizontal_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.horizontal_relation

/-- info: 'Mathieu.LocalTails.Marking.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.intersection

/-- info: 'Mathieu.LocalTails.Marking.invert_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.invert_X

/-- info: 'Mathieu.LocalTails.Marking.invert_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.invert_involutive

/-- info: 'Mathieu.LocalTails.Marking.invert_laurent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.invert_laurent

/-- info: 'Mathieu.LocalTails.Marking.invert_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.invert_mem

/-- info: 'Mathieu.LocalTails.Marking.invert_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.invert_power

/-- info: 'Mathieu.LocalTails.Marking.invert_stretch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.invert_stretch

/-- info: 'Mathieu.LocalTails.Marking.left_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.left_surjective

/-- info: 'Mathieu.LocalTails.Marking.line_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.line_data

/-- info: 'Mathieu.LocalTails.Marking.localPull_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.localPull_apply

/-- info: 'Mathieu.LocalTails.Marking.mark_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.mark_count

/-- info: 'Mathieu.LocalTails.Marking.mu_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.mu_conj

/-- info: 'Mathieu.LocalTails.Marking.mu_conj_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.mu_conj_pow

/-- info: 'Mathieu.LocalTails.Marking.mu_inertia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.mu_inertia

/-- info: 'Mathieu.LocalTails.Marking.mu_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.mu_nontrivial

/-- info: 'Mathieu.LocalTails.Marking.mu_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.mu_power

/-- info: 'Mathieu.LocalTails.Marking.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.ordered

/-- info: 'Mathieu.LocalTails.Marking.outer_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.outer_data

/-- info: 'Mathieu.LocalTails.Marking.overCentre_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.overCentre_equivariant

/-- info: 'Mathieu.LocalTails.Marking.polyPower_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.polyPower_apply

/-- info: 'Mathieu.LocalTails.Marking.polyPower_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.polyPower_finite

/-- info: 'Mathieu.LocalTails.Marking.polynomial_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.polynomial_mem

/-- info: 'Mathieu.LocalTails.Marking.polynomial_noetherian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.polynomial_noetherian

/-- info: 'Mathieu.LocalTails.Marking.power_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.power_X

/-- info: 'Mathieu.LocalTails.Marking.regular_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.regular_sub

/-- info: 'Mathieu.LocalTails.Marking.right_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.right_surjective

/-- info: 'Mathieu.LocalTails.Marking.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.stable

/-- info: 'Mathieu.LocalTails.Marking.stretch_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.stretch_X

/-- info: 'Mathieu.LocalTails.Marking.stretch_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.stretch_series

/-- info: 'Mathieu.LocalTails.Marking.tame_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.tame_le

/-- info: 'Mathieu.LocalTails.Marking.target_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.target_centre

/-- info: 'Mathieu.LocalTails.Marking.target_transitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.target_transitions

/-- info: 'Mathieu.LocalTails.Marking.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.transition

/-- info: 'Mathieu.LocalTails.Marking.wild_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.wild_nontrivial

/-- info: 'Mathieu.LocalTails.Marking.wild_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marking.wild_power

/-- info: 'Mathieu.LocalTails.Tail.Affine.chart_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.chart_C

/-- info: 'Mathieu.LocalTails.Tail.Affine.chart_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.chart_X

/-- info: 'Mathieu.LocalTails.Tail.Affine.disk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.disk_iff

/-- info: 'Mathieu.LocalTails.Tail.Affine.disk_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.disk_mem

/-- info: 'Mathieu.LocalTails.Tail.Affine.disk_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.disk_regular

/-- info: 'Mathieu.LocalTails.Tail.Affine.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.fraction

/-- info: 'Mathieu.LocalTails.Tail.Affine.localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.localization

/-- info: 'Mathieu.LocalTails.Tail.Affine.normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.normalization

/-- info: 'Mathieu.LocalTails.Tail.Affine.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.overlap

/-- info: 'Mathieu.LocalTails.Tail.Affine.toDisk_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.toDisk_finite

/-- info: 'Mathieu.LocalTails.Tail.Affine.toDisk_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.Affine.toDisk_val

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.atlas

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.centre_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.centre_equiv

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.centre_localization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.centre_localization

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.character_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.character_power

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.coordinate

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.determine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.determine

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.eval_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.eval_bijective

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.extend_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.extend_left

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.finite_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.finite_chart

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.fixed

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.generation

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.glued_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.glued_map

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.horizontal_generator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.horizontal_generator

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.joint_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.joint_map

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.local_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.local_coordinate

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.marked_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.marked_kernel

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.match_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.match_iff

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.matches

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_base

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_equivariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_equivariant

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_injective

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_mk

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.node_range

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.nonzero

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.product_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.product_local

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.product_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.product_nodes

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.pull_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.pull_val

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.reciprocal

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.regular_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.regular_map

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.same

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.semidirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.semidirect

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.special

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Aligned.wild_generator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Aligned.wild_generator

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Ramification.align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Ramification.align

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Ramification.mark_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Ramification.mark_fresh

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Ramification.mark_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Ramification.mark_primitive

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Ramification.pointed_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Ramification.pointed_fresh

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Ramification.pointed_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Ramification.pointed_primitive

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Special.central_scales' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Special.central_scales

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Special.inverse_characters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Special.inverse_characters

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Special.inverse_of_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Special.inverse_of_product

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Special.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Special.join

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Special.marked_horizontal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Special.marked_horizontal

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.Special.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.Special.transition

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.action_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.action_regular

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.chart_localization_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.chart_localization_right

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.chart_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.chart_right

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.equiv_of_common_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.equiv_of_common_range

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.extend_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.extend_right

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.extension_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.extension_exists

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.extension_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.extension_unique

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.glue_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.glue_right

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.inducedAction_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.inducedAction_base

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.inducedAction_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.inducedAction_eval

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.lift_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.lift_move

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.localAction_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.localAction_extends

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.localAction_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.localAction_fixed

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.localAction_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.localAction_injective

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.localAction_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.localAction_tangent

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.localPair_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.localPair_completion

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.match_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.match_add

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.match_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.match_mul

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.match_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.match_neg

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.match_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.match_one

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.match_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.match_zero

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.nodeAction_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.nodeAction_faithful

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.nodeAction_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.nodeAction_left

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.nodeAction_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.nodeAction_right

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.node_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.node_map

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.preserves_localAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.preserves_localAction

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.project_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.project_centre

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.project_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.project_tail

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.regularAction_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.regularAction_eval

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.representatives

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.shift_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.shift_one

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.shift_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.shift_power

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.tail_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.tail_point

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.translate_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.translate_matching

/-- info: 'Mathieu.LocalTails.Tail.InfinityChart.vanish_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.InfinityChart.vanish_right

/-- info: 'Mathieu.LocalTails.Tail.central_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.central_reduction

/-- info: 'Mathieu.LocalTails.Tail.denominator_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.denominator_at_origin

/-- info: 'Mathieu.LocalTails.Tail.exact_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.exact_transform

/-- info: 'Mathieu.LocalTails.Tail.integral_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.integral_models

/-- info: 'Mathieu.LocalTails.Tail.model_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.model_at

/-- info: 'Mathieu.LocalTails.Tail.same_wild_scale' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.same_wild_scale

/-- info: 'Mathieu.LocalTails.Tail.scale_power' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.scale_power

/-- info: 'Mathieu.LocalTails.Tail.solve_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.solve_node

/-- info: 'Mathieu.LocalTails.Tail.special_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.special_map

/- Global identification in the same labelling as the lifted action. -/

/-- info: 'Mathieu.LocalTails.Tail.special_models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.special_models
