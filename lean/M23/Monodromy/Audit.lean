import M23.Monodromy.Result
import M23.Monodromy.Negative

/-!
Check the proof before the finite evaluation separately from the
specialization to the four concrete tails. Any change to a dependency
list must be reviewed together with scripts/geometric/audit_inventory.py.
-/

/-- info: 'Mathieu.LocalTails.Tail.polyPermutation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polyPermutation_apply

/-- info: 'Mathieu.LocalTails.Tail.polyPermutation_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polyPermutation_injective

/-- info: 'Mathieu.LocalTails.Tail.polyIrreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polyIrreducible

/-- info: 'Mathieu.LocalTails.Tail.polyTransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polyTransitive

/-- info: 'Mathieu.LocalTails.Tail.polyRecognized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polyRecognized

/-- info: 'Mathieu.LocalTails.Tail.polySeparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polySeparable

/-- info: 'Mathieu.LocalTails.Ramified.sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Ramified.sheet

/-- info: 'Mathieu.LocalTails.Ramified.polynomial_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Ramified.polynomial_order

/-- info: 'Mathieu.LocalTails.Tail.multiple_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.multiple_point

/-- info: 'Mathieu.LocalTails.Tail.polynomial_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polynomial_order

/-- info: 'Mathieu.LocalTails.Tail.prim7_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.prim7_order

/-- info: 'Mathieu.LocalTails.Tail.pass_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.pass_preserves

/-- info: 'Mathieu.LocalTails.Tail.centre_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.centre_preserves

/-- info: 'Mathieu.LocalTails.Tail.mapDegree_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.mapDegree_comp

/-- info: 'Mathieu.LocalTails.Tail.map_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.map_transport

/-- info: 'Mathieu.LocalTails.Tail.power_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.power_map

/-- info: 'Mathieu.LocalTails.Tail.poly_group_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.poly_group_order

/-- info: 'Mathieu.LocalTails.Tail.power_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.power_order

/-- info: 'Mathieu.LocalTails.Tail.power_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.power_preserves

/-- info: 'Mathieu.LocalTails.Tail.involution_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.involution_of_range

/-- info: 'Mathieu.LocalTails.Tail.actionWitness_of_criteria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.actionWitness_of_criteria

/-- info: 'Mathieu.LocalTails.Marked.root_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.root_exists

/-- info: 'Mathieu.LocalTails.Marked.value_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.value_scalar

/-- info: 'Mathieu.LocalTails.Marked.cast_mod23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.cast_mod23

/-- info: 'Mathieu.LocalTails.Marked.value_plus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.value_plus

/-- info: 'Mathieu.LocalTails.Marked.value_times' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.value_times

/-- info: 'Mathieu.LocalTails.Marked.value_power' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.value_power

/-- info: 'Mathieu.LocalTails.Tail.centre_equations' does not depend on any axioms -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.centre_equations

/-- info: 'Mathieu.LocalTails.Tail.discriminant_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.discriminant_unit

/-- info: 'Mathieu.LocalTails.Tail.centre_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.centre_root

/-- info: 'Mathieu.LocalTails.Tail.centre_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.centre_separate

/-- info: 'Mathieu.LocalTails.Tail.euler_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.euler_factor

/-- info: 'Mathieu.LocalTails.Tail.factor_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.factor_poly

/-- info: 'Mathieu.LocalTails.Tail.euler_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.euler_division

/-- info: 'Mathieu.LocalTails.Tail.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.slot

/-- info: 'Mathieu.LocalTails.Marked.masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.masks

/-- info: 'Mathieu.LocalTails.Marked.seed_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.seed_value

/-- info: 'Mathieu.LocalTails.Series.mem_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.mem_ordered

/-- info: 'Mathieu.LocalTails.Series.key_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.key_sort

/-- info: 'Mathieu.LocalTails.Series.moment_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Series.moment_sort

/-- info: 'Mathieu.LocalTails.Marked.pass_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Marked.pass_of_check

/-- info: 'Mathieu.LocalTails.Tail.swapped_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.swapped_roots

/-- info: 'Mathieu.LocalTails.Tail.swapped_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.swapped_seed

/-- info: 'Mathieu.LocalTails.Tail.swapped_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.swapped_fails

/-- info: 'Mathieu.LocalTails.Tail.centre_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.centre_unit

/-- info: 'Mathieu.LocalTails.Tail.marked_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.marked_centre

/-- info: 'Mathieu.LocalTails.Tail.polynomial_preserves_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polynomial_preserves_of_check

/-- info: 'Mathieu.LocalTails.Tail.polynomial_recognized_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.polynomial_recognized_of_check

/-- info: 'Mathieu.LocalTails.Tail.lift_involution_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lift_involution_of_witness

/-- info: 'Mathieu.LocalTails.Tail.order_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.order_of_check

/-- info: 'Mathieu.LocalTails.Tail.action_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.action_of_check

/- The single compiled moment test and its applications. -/

/-- info: 'Mathieu.LocalTails.Tail.checked_moments' depends on axioms: [propext,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.checked_moments

/-- info: 'Mathieu.LocalTails.Tail.checked' depends on axioms: [propext,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.checked

/-- info: 'Mathieu.LocalTails.Tail.five_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.five_preserved

/-- info: 'Mathieu.LocalTails.Tail.generic_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.generic_order

/-- info: 'Mathieu.LocalTails.Tail.lifted_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lifted_action

/-- info: 'Mathieu.LocalTails.Tail.lifted_involution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.lifted_involution

/-- info: 'Mathieu.LocalTails.Tail.two_tail_actions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Mathieu.LocalTails.Tail.checked_moments._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms Mathieu.LocalTails.Tail.two_tail_actions
