import M23.Wewers.IntegralBlowup
import M23.Wewers.IntegralHensel

/-! Local solution on the completed annulus. The auxiliary parameters
are u and v with uv = λ. The unit correction is chosen by a simple
root, keeping the branch on the two sides of the node consistent. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Central
variable {A k : Type} [CommRing A] [Field k] [CharP k 23] [IsAlgClosed k]
  (i : Tail) (φ : A →+* k) (sur : Function.Surjective φ)
  [IsAdicComplete (RingHom.ker φ) A]

omit [CharP k 23] [IsAlgClosed k] [IsAdicComplete (RingHom.ker φ) A] in
theorem denominator_at_origin (η c u : A) (hu : φ u = 0) :
    ((i.denominator η c).comp (C (u^23)*X)).map φ = 1 := by
  simp [denominator,numerator,localProduct,Polynomial.map_comp,Polynomial.map_prod,eval_prod,hu]

include sur in
private theorem lift_unit (P : A[X]) {L : k} (hn : L ≠ 0)
    (hr : P.map φ = 1 - C L * X^i.conductor) :
    ∃ a : k, a ≠ 0 ∧ L*a^i.conductor = 1 ∧ ∃! z : A, φ z = a ∧ P.eval z = 0 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq L⁻¹
    (show 0 < i.conductor by cases i <;> decide)
  have nz : a ≠ 0 := by
    intro he
    rw [he,zero_pow (by cases i <;> decide : i.conductor ≠ 0)] at ha
    exact inv_ne_zero hn ha.symm
  have hc : (i.conductor:k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 23]
    cases i <;> decide
  have e : L*a^i.conductor = 1 := ha ▸ mul_inv_cancel₀ hn
  refine ⟨a,nz,e,chart_hensel φ sur P a ?_ ?_⟩
  · rw [hr,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,e,sub_self]
  · simp [hr,derivative_X_pow,hn,hc,nz]

/-- A two-sided integral chart lying over the target node. The same
unit corrects both coordinates, so their product is exactly λ^253. -/
structure NodeSolution (η c u v : A) (Z : A) : Prop where
  unit : IsUnit Z
  denominator : IsUnit ((i.denominator η c).eval (u^23*Z))
  branch : φ ((i.difference η c).coeff i.conductor) * (φ Z)^i.conductor = 1
  kummer : (1+u^i.conductor)^23 * (i.denominator η c).eval (u^23*Z) =
    (i.numerator η).eval (u^23*Z)
  target : ∃ W : A, Z*W = 1 ∧ (u^23*Z)^11 * (v^23*W)^11 = (u*v)^253

include sur in
theorem solve_node {η c u v : A} (hη : 23 ∣ η - 2) (hc : c^i.delta = 1)
    (hn : φ c ≠ 1) (hu : φ u = 0) (hv : φ v = 0)
    (e : (u*v)^(22*i.conductor) = -23) :
    ∃ Z, i.NodeSolution φ η c u v Z := by
  have hh : 0 < i.conductor := by cases i <;> decide
  obtain ⟨w,hw,hw0⟩ := divide_power φ u v i.conductor hh e hv
  obtain ⟨D,hd,hd0⟩ := divide_difference φ u v i.conductor hh e hu
    (by cases i <;> decide) (i.difference η c) (by simp [difference_coeff])
    (i.below_jump hη hc)
  let Q := (i.denominator η c).comp (C (u^23)*X)
  have hq := i.denominator_at_origin φ η c u hu
  let P := C w * Q - D
  have hp : P.map φ = 1 - C (φ ((i.difference η c).coeff i.conductor))*X^i.conductor := by
    rw [show P = _ from rfl,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
      hw0,map_one,one_mul,show Q = _ from rfl,hq,hd0]
  obtain ⟨a,ha,he,Z,⟨hz,hzP⟩,_⟩ := i.lift_unit φ sur P (i.at_jump hη hc φ hn) hp
  have hZ := chart_unit φ sur (show φ Z ≠ 0 by rwa [hz])
  have eq : Q.eval Z = (i.denominator η c).eval (u^23*Z) := by
    rw [show Q = _ from rfl,eval_comp,eval_mul,eval_C,eval_X]
  refine ⟨Z,hZ,?_,by rwa [hz],?_,?_⟩
  · apply chart_unit φ sur
    rw [← eq,← eval_map_apply,show Q = _ from rfl,hq,eval_one]
    exact one_ne_zero
  · rw [show P = _ from rfl,eval_sub,eval_mul,eval_C,eq,sub_eq_zero] at hzP
    have t := congrArg (eval Z) hd
    rw [eval_comp,eval_mul,eval_C,eval_X,difference,eval_sub,eval_mul,eval_C,← hzP] at t
    rw [sub_eq_iff_eq_add.mp hw,sub_eq_iff_eq_add.mp t]
    ring
  · obtain ⟨W,hW,_⟩ := isUnit_iff_exists.mp hZ
    refine ⟨W,hW,?_⟩
    rw [← mul_pow,mul_mul_mul_comm,hW,mul_one,← mul_pow,← pow_mul]
end Mathieu.LocalTails.Tail
