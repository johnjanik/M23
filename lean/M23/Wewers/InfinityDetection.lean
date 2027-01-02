import M23.Wewers.InfinityRestrict
import M23.Wewers.InfinityTangent

/-! The contact order of a change of parameter can be detected
by a single order-one element of the global field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra F E]
  (v : E →+* Fr k)

theorem sub_iff (hv : Uniform v) (g : E ≃ₐ[F] E)
    {R : PowerSeries k} (h : (X*R).order = ↑(1:ℕ))
    (he : ∀ x a, v x = inc k a → v (g x) = inc k (sub (Nat.zero_lt_succ 0) h a))
    (r : ℕ) : lower v r g ↔ X^(r+1) ∣ X*R-X := by
  constructor
  · intro lo
    obtain ⟨x,a,ha,h0⟩ := hv
    have hu : IsUnit a := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    obtain ⟨b,hb,hd⟩ := lo x _ ha
    rw [inc_inj k (hb.symm.trans (he _ _ ha)),map_mul,sub_X] at hd
    have le (n : ℕ) (hn : n ≤ r+1) : X^n ∣ X*R-X := by
      induction n with
      | zero => rw [pow_zero]; exact one_dvd _
      | succ n ih =>
        have hu' := sub_depth h n (ih (Nat.le_of_succ_le hn)) a
        have aux : X^(n+1) ∣ X*R*(sub (Nat.zero_lt_succ 0) h a - a) := by
          rw [pow_succ']
          exact mul_dvd_mul (dvd_mul_right X R) hu'
        apply hu.dvd_mul_right.mp
        have hh := dvd_sub ((pow_dvd_pow X hn).trans hd) aux
        rw [mul_sub,sub_sub_sub_cancel_left,← sub_mul] at hh
        exact hh
    exact le _ le_rfl
  · intro hd x a ha
    exact ⟨_,he _ _ ha,sub_depth h _ hd a⟩

theorem sub_tangent (g : E ≃ₐ[F] E)
    {R : PowerSeries k} (h : (X*R).order = ↑(1:ℕ))
    (he : ∀ x a, v x = inc k a → v (g x) = inc k (sub (Nat.zero_lt_succ 0) h a)) :
    Tangent v g (constantCoeff R) := by
  intro x m a ha
  have hd : X ^ 1 ∣ X*R-X := by rw [pow_one]; exact dvd_sub (dvd_mul_right _ _) (dvd_refl _)
  have hs := sub_depth h _ hd a
  rw [pow_one,X_dvd_iff,map_sub,sub_eq_zero] at hs
  refine ⟨R^m * sub (Nat.zero_lt_succ 0) h a,?_,?_⟩
  · rw [he _ _ ha,map_mul,map_pow,sub_X,mul_pow,mul_assoc]
  · rw [map_mul,map_pow,hs]

end Mathieu.LocalTails.Infinity
