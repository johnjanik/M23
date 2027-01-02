import M23.Wewers.IntegralJoint

/-! Clear the attaching point on the central components. Arbitrary
polynomials on the chosen representatives, multiplied by the base
coordinate, extend equivariantly by zero on the tail. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity PowerSeries
variable {i : Tail} {k : Type} [Field k]
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

private theorem rescale_polynomial (u : k) (f : Polynomial k) :
    ∃ a : A, atZero k a.val = inc k (rescale u (↑f : PowerSeries k)) := by
  let e := Polynomial.eval₂RingHom (Polynomial.C (R := k)) (Polynomial.C u * Polynomial.X)
  have eq : (rescale u).comp (Polynomial.coeToPowerSeries.ringHom (R := k)) =
      (Polynomial.coeToPowerSeries.ringHom (R := k)).comp e := by
    apply Polynomial.ringHom_ext
    · intro b
      change rescale u (↑(Polynomial.C b : Polynomial k)) = ↑(e (Polynomial.C b))
      rw [show e (Polynomial.C b) = Polynomial.C b from Polynomial.eval₂_C _ _,
        Polynomial.coe_C]
      apply PowerSeries.ext
      intro n
      rw [coeff_rescale,coeff_C]
      split
      · subst n
        rw [pow_zero,one_mul]
      · rw [mul_zero]
    · change rescale u (↑(Polynomial.X : Polynomial k)) = ↑(e Polynomial.X)
      rw [show e Polynomial.X = Polynomial.C u * Polynomial.X from Polynomial.eval₂_X _ _,
        Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,rescale_X]
  have he : rescale u (↑f : PowerSeries k) = ↑(e f) := DFunLike.congr_fun eq f
  have hm : algebraMap (Polynomial k) (RatFunc k) (e f) ∈ A := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  rw [he]
  exact ⟨⟨_,hm⟩,atZero_poly _⟩

variable [CharP k 23] {p : i.InfinityChart k}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

theorem Aligned.extend_left (h : p.Aligned P H F) (r : Centre → M23)
    (hr : ∀ c, QuotientGroup.mk (r c) = c) (t : Centre → A) :
    ∃ a : M23 → A, (∀ c, (a (r c)).val = RatFunc.X^253 * (t c).val) ∧
      p.Matching F (fun b => (a b).val) 0 := by
  have et (c : Centre) : ∃ f : Polynomial k,
      atZero k (t c).val = inc k ↑f := by
    let b := (t c).val
    have hb : b ∈ A := (t c).property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨f,hf⟩ := hb
    change Polynomial.aeval RatFunc.X f = b at hf
    rw [RatFunc.aeval_X_left_eq_algebraMap] at hf
    refine ⟨f,?_⟩
    change atZero k b = _
    rw [← hf,atZero_poly]
  choose f hf using et
  let z : Centre → Node k := fun c =>
    ⟨(X^253 * (↑(f c) : PowerSeries k),0),
      show constantCoeff (X^253 * (↑(f c) : PowerSeries k)) =
        constantCoeff (0 : PowerSeries k) by simp⟩
  obtain ⟨y,hy⟩ := (h.eval_bijective r hr).2 z
  have yr (c : Centre) : y.val (r c) = z c := congrFun hy c
  have reg (b : M23) : (∃ a : A, atZero k a.val = inc k (Node.left (y.val b))) ∧
      Node.right (y.val b) = 0 := by
    let c : Centre := QuotientGroup.mk b
    have hd : F.symm ((r c)⁻¹*b) ∈ p.D := by
      rw [← Subgroup.mem_map_equiv,h.inertia_image]
      exact QuotientGroup.eq.mp (hr c)
    let d : p.D := ⟨_,hd⟩
    have de : r c * F d.val = b := by
      change _ * F (F.symm _) = _
      rw [F.apply_symm_apply,mul_inv_cancel_left]
    have e := y.property (r c) d
    rw [de,yr] at e
    rw [e,p.nodeAction_left,p.nodeAction_right]
    refine ⟨?_,map_zero (p.localAction d⁻¹)⟩
    have hs := rescale_polynomial (p.character d⁻¹)⁻¹ (Polynomial.X^253 * f c)
    rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X] at hs
    exact hs
  choose a ha using fun b => (reg b).1
  have ry : y ∈ p.regularNodes F := by
    intro b
    exact (LocalPair.range _ _ _).mpr ⟨⟨_,ha b⟩,⟨0,by rw [(reg b).2,map_zero,map_zero]⟩⟩
  refine ⟨a,fun c => ?_,⟨y,ry⟩,fun b => ⟨ha b,?_⟩⟩
  · apply (atZero k).injective
    rw [ha,yr,map_mul,map_pow,atZero_X,hf]
    exact (by rw [← map_pow,← map_mul]; rfl)
  · change p.v (F.symm b⁻¹ 0) = inc k (Node.right (y.val b))
    rw [(reg b).2,map_zero,map_zero,map_zero]

end Mathieu.LocalTails.Tail.InfinityChart
