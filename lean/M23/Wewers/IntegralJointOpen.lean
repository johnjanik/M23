import M23.Wewers.IntegralJointMap

/-! Clearing the attaching point on the tail side. Multiplication by
1/T makes every regular function vanish at all translates of infinity.
It can then be extended by zero on all central components. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity PowerSeries
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

theorem vanish_right (t : i.Closure k)
    (h : ∀ b : M23, ∃ y : PowerSeries k, p.v (F.symm b⁻¹ t) = inc k y ∧ constantCoeff y = 0) :
    p.Matching F (fun _ => 0) t := by
  choose y hy hz using h
  let z : M23 → Node k := fun b => ⟨(0,y b),show constantCoeff (0 : PowerSeries k) = _ from (map_zero _).trans (hz b).symm⟩
  have hi : z ∈ p.inducedNodes F := by
    intro b g
    apply Node.ext
    · rw [p.nodeAction_left]
      exact (map_zero _).symm
    · rw [p.nodeAction_right]
      apply inc_inj k
      change inc k (y (b*F g.val)) = inc k (p.localAction g⁻¹ (y b))
      rw [← hy,← (p.localAction_extends g⁻¹).2 _ _ (hy b),mul_inv_rev,
        map_mul,AlgEquiv.mul_apply,map_inv,F.symm_apply_apply]
      rfl
  have hr : (⟨z,hi⟩ : p.inducedNodes F) ∈ p.regularNodes F := by
    intro b
    exact (LocalPair.range _ _ _).mpr ⟨⟨0,(map_zero _).trans (map_zero _).symm⟩,⟨_,hy b⟩⟩
  exact ⟨⟨⟨z,hi⟩,hr⟩,fun b => ⟨(map_zero _).trans (map_zero _).symm,hy b⟩⟩

theorem extend_right (t : i.Closure k)
    (h : ∀ b : M23, integral p.v (F.symm b⁻¹ t)) :
    p.Matching F (fun _ => 0) (algebraMap (RatFunc k) _ RatFunc.X⁻¹ * t) := by
  obtain ⟨f,hf,_⟩ := p.base_order
  apply p.vanish_right F
  intro b
  obtain ⟨y,hy⟩ := h b
  exact ⟨X^253 * f * y,by rw [map_mul,(F.symm b⁻¹).commutes,map_mul,p.extendsBase,hf,hy,
    map_mul _ _ y],by simp⟩

end Mathieu.LocalTails.Tail.InfinityChart
