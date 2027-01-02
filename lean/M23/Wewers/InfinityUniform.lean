import M23.Wewers.InfinityChart
import M23.Wewers.InfinityTangent

/-!
Produce an element of the global splitting field of order one, using
two reciprocal roots and the target coordinate. This normalizes the
series valuation on the global field and records the pole order of T.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open PowerSeries Infinity
variable {i : Tail} {k : Type} [Field k] (p : i.InfinityChart k)

private theorem exponents (i : Tail) :
    ∃ a b c : ℕ, i.depth*a + i.conductor*b = 253*c+1 := by
  cases i
  · exact ⟨4,30,1,by decide⟩
  · exact ⟨1,29,1,by decide⟩
  · exact ⟨2,15,1,by decide⟩
  · exact ⟨4,25,2,by decide⟩

theorem base_order :
    ∃ f : PowerSeries k, p.base (RatFunc.X⁻¹) = inc k (X^253 * f) ∧ constantCoeff f = 1 := by
  refine ⟨p.U⁻¹,?_,by rw [constantCoeff_inv,p.hU,inv_one]⟩
  have hc : constantCoeff p.U ≠ 0 := ne_zero_of_eq_one p.hU
  have h := PowerSeries.mul_inv_cancel _ hc
  rw [map_inv₀,p.target,inv_div,map_mul,div_eq_mul_inv]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul,h,map_one]

theorem uniform : Uniform p.v := by
  let w := (p.label.symm 0).val⁻¹
  let h := (p.label.symm 1).val⁻¹ / w - 1
  have hw : p.v w = inc k (X^i.depth) := by
    simp only [w,p.value,branch,p.zero,mul_zero,add_zero,mul_one]
  have hh : p.v h = inc k (X^i.conductor * p.c 1) := by
    rw [show h = _ from rfl,map_sub,map_div₀,p.value,hw,branch,map_mul,
      mul_div_cancel_left₀ _ (inc_ne (pow_ne_zero i.depth X_ne_zero)),
      map_add,map_one,map_one,add_sub_cancel_left]
  have hc : constantCoeff (p.c 1) ≠ 0 := by
    intro e
    have he : (1 : Fin 23) = 0 := by
      apply p.distinct
      dsimp only
      rw [e,p.zero,map_zero]
    exact one_ne_zero he
  obtain ⟨a,b,c,he⟩ := exponents i
  refine ⟨w^a * h^b * (algebraMap (RatFunc k) (i.Closure k) RatFunc.X)^c,
    (p.c 1)^b * p.U^c,?_,?_⟩
  · rw [map_mul,map_mul,map_pow,map_pow,map_pow,hw,hh,p.extendsBase,p.target,div_pow,
      ← map_pow,← map_pow,← map_pow,← map_pow,← map_mul,mul_div_assoc',
      div_eq_iff (inc_ne (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))),← map_mul,← map_mul]
    congr 1
    rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add,he,← pow_mul,pow_succ]
    ring
  · rw [map_mul,map_pow,map_pow,p.hU,one_pow,mul_one]
    exact pow_ne_zero _ hc

end Mathieu.LocalTails.Tail.InfinityChart
