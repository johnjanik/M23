import M23.Geometric.HurwitzComparison
import M23.Geometric.Acceptance
import M23.Geometric.AbsoluteCoordinate
import M23.Geometric.TraceResidual

/-! Regression guards for the main theorems, including the negative test. -/

/-- info: 'M23Audit.Branch.bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Branch.bijection

/-- info: 'M23Audit.Branch.degree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Branch.degree_one

/-- info: 'M23Audit.Branch.degree_one_braid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Branch.degree_one_braid

/-- info: 'M23Audit.Branch.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Branch.independent

/-- info: 'M23Audit.Chart.Realization.atPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.Realization.atPlace

/-- info: 'M23Audit.Chart.Realization.decomposition_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.Realization.decomposition_eq

/-- info: 'M23Audit.Chart.Realization.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.Realization.geometric

/-- info: 'M23Audit.Chart.Realization.inertia_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.Realization.inertia_eq

/-- info: 'M23Audit.Chart.Realization.orbit_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.Realization.orbit_size

/-- info: 'M23Audit.Chart.aligned_at_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.aligned_at_place

/-- info: 'M23Audit.Chart.at_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.at_prime

/-- info: 'M23Audit.Chart.catalogue_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.catalogue_descent

/-- info: 'M23Audit.Chart.compatible_for_every_labelling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.compatible_for_every_labelling

/-- info: 'M23Audit.Chart.concrete_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.concrete_orbits

/-- info: 'M23Audit.Chart.existing_patch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.existing_patch_iff

/-- info: 'M23Audit.Chart.geometric_compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.geometric_compatibility

/-- info: 'M23Audit.Chart.harmonic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.harmonic_iff

/-- info: 'M23Audit.Chart.harmonic_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.harmonic_stable

/-- info: 'M23Audit.Chart.inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.inhabited

/-- info: 'M23Audit.Chart.labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.labels

/-- info: 'M23Audit.Chart.location_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.location_pos

/-- info: 'M23Audit.Chart.marked_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.marked_compatible

/-- info: 'M23Audit.Chart.marked_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.marked_frobenius

/-- info: 'M23Audit.Chart.marked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.marked_iff

/-- info: 'M23Audit.Chart.marked_inertia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.marked_inertia

/-- info: 'M23Audit.Chart.negative_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.negative_control

/-- info: 'M23Audit.Chart.primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.primitive

/-- info: 'M23Audit.Chart.rational_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.rational_unique

/-- info: 'M23Audit.Chart.separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.separates

/-- info: 'M23Audit.Chart.transport_compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.transport_compatibility

/-- info: 'M23Audit.Chart.use_joint_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.use_joint_descent

/-- info: 'M23Audit.Hurwitz.Trace.absoluteEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.Trace.absoluteEquiv

/-- info: 'M23Audit.Hurwitz.Trace.absolute_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.Trace.absolute_action

/-- info: 'M23Audit.Hurwitz.Trace.equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.Trace.equivariant

/-- info: 'M23Audit.Hurwitz.Trace.quadratic_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.Trace.quadratic_residual

/-- info: 'M23Audit.Hurwitz.Trace.quartic_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.Trace.quartic_residual

/-- info: 'M23Audit.Hurwitz.Trace.rootEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.Trace.rootEquiv

/-- info: 'M23Audit.Hurwitz.card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.card

/-- info: 'M23Audit.Hurwitz.exists_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.exists_i

/-- info: 'M23Audit.Hurwitz.exists_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.exists_pi

/-- info: 'M23Audit.Hurwitz.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.homEquiv

/-- info: 'M23Audit.Hurwitz.poly_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.poly_splits

/-- info: 'M23Audit.Hurwitz.tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Hurwitz.tame

/-- info: 'M23Audit.Joint.at_most_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Joint.at_most_one

/-- info: 'M23Audit.Joint.rational_row_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Joint.rational_row_one

/-- info: 'M23Audit.Joint.unique_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Joint.unique_rational

/-- info: 'M23Audit.Pointed.chart_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Pointed.chart_five

/-- info: 'M23Audit.Pointed.chart_negEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Pointed.chart_negEight

/-- info: 'M23Audit.Pointed.chart_secondary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Pointed.chart_secondary

/-- info: 'M23Audit.Pointed.chart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Pointed.chart_zero

/-- info: 'M23Audit.ResidueAction.characteristic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.characteristic

/-- info: 'M23Audit.ResidueAction.decomposition_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.decomposition_image

/-- info: 'M23Audit.ResidueAction.exists_local_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.exists_local_generators

/-- info: 'M23Audit.ResidueAction.exists_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.exists_place

/-- info: 'M23Audit.ResidueAction.frob_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.frob_eval

/-- info: 'M23Audit.ResidueAction.inertia_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.inertia_eval

/-- info: 'M23Audit.ResidueAction.inertia_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.inertia_image

/-- info: 'M23Audit.ResidueAction.maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.ResidueAction.maximal

/-- info: 'M23Audit.Chart.hurwitz_compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.hurwitz_compatibility

/-- info: 'M23Audit.Chart.hurwitz_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.hurwitz_unique

/-- info: 'M23Audit.Chart.reduction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.reduction_iff

/-- info: 'M23Audit.Chart.squareTest_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.squareTest_correct

/-- info: 'M23Audit.Chart.test_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.test_lifts

/-- info: 'M23Audit.Chart.twist_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.twist_effect

/-- info: 'M23Audit.Chart.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.accepted_iff

/-- info: 'M23Audit.Chart.acceptance_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M23Audit.Chart.acceptance_regression
