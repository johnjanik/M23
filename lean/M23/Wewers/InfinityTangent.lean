import M23.Wewers.InfinityPlace

/-! The action on a uniformizer determines the leading coefficient
of every element. This bounds the size of the decomposition subgroup. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra F E]
  (v : E →+* Fr k)

def Uniform : Prop := ∃ (x : E) (a : PowerSeries k), v x = inc k (X*a) ∧ constantCoeff a ≠ 0

def Tangent (g : E ≃ₐ[F] E) (u : k) : Prop :=
  ∀ (x : E) (m : ℕ) (a : PowerSeries k), v x = inc k (X^m*a) →
    ∃ b : PowerSeries k, v (g x) = inc k (X^m*b) ∧ constantCoeff b = u^m*constantCoeff a

theorem Tangent.read {v : E →+* Fr k} {g : E ≃ₐ[F] E} {u : k} (h : Tangent v g u)
    (x : E) (m : ℕ) (a b : PowerSeries k) (ha : v x = inc k (X^m*a))
    (hb : v (g x) = inc k (X^m*b)) : constantCoeff b = u^m*constantCoeff a := by
  obtain ⟨c,hc,he⟩ := h x m a ha
  rw [mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (inc_inj k (hb.symm.trans hc)),he]

theorem Tangent.mul {v : E →+* Fr k} {g h : E ≃ₐ[F] E} {u w : k}
    (hg : Tangent v g u) (hh : Tangent v h w) : Tangent v (g*h) (u*w) := by
  intro x m a ha
  obtain ⟨b,hb,eb⟩ := hh x m a ha
  obtain ⟨c,hc,ec⟩ := hg _ m b hb
  exact ⟨_,hc,by rw [ec,eb,mul_pow,mul_assoc]⟩

theorem Tangent.pow {v : E →+* Fr k} {g : E ≃ₐ[F] E} {u : k}
    (hg : Tangent v g u) (n : ℕ) : Tangent v (g^n) (u^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    intro x m a ha
    exact ⟨a,ha,by simp⟩
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul hg

theorem Tangent.unique {v : E →+* Fr k} {g : E ≃ₐ[F] E} {u w : k}
    (h : Tangent v g u) (h' : Tangent v g w) (hu : Uniform v) : u = w := by
  obtain ⟨x,a,ha,hn⟩ := hu
  rw [← pow_one (X : PowerSeries k)] at ha
  obtain ⟨b,hb,eb⟩ := h x 1 a ha
  have he := eb.symm.trans (h'.read x 1 a b ha hb)
  rw [pow_one,pow_one] at he
  exact mul_right_cancel₀ hn he

theorem has_tangent (hu : Uniform v)
    (constants : ∀ a : k, ∃ b : F, v (algebraMap F E b) = inc k (C a))
    {g : E ≃ₐ[F] E} (hg : g ∈ decomposition F v) : ∃ u, Tangent v g u := by
  obtain ⟨x,a,hx,ha⟩ := hu
  obtain ⟨b,hb⟩ := (hg x).mpr ⟨_,hx⟩
  have hb0 := residue_of_decomp v constants hg x _ _ hx hb
  rw [map_mul,constantCoeff_X,zero_mul] at hb0
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr hb0
  rw [hB] at hb
  refine ⟨constantCoeff B * (constantCoeff a)⁻¹,?_⟩
  intro y m f hy
  let z := y / x^m
  have xa : a ≠ 0 := fun h => ha (by rw [h,map_zero])
  have xn : x ≠ 0 := fun h => inc_ne (mul_ne_zero X_ne_zero xa) (hx.symm.trans (by rw [h,map_zero]))
  have hz : v z = inc k (a⁻¹ ^ m * f) := by
    rw [show z = _ from rfl,map_div₀,map_pow,hy,hx,div_eq_iff (pow_ne_zero _ (inc_ne
      (mul_ne_zero X_ne_zero xa))),← map_pow,← map_mul,mul_pow]
    have he : a⁻¹ ^ m * a ^ m = 1 := by rw [← mul_pow,PowerSeries.inv_mul_cancel _ ha,one_pow]
    rw [show a⁻¹ ^ m * f * (X^m * a^m) = X^m * f * (a⁻¹ ^ m * a^m) by ring,he,mul_one]
  obtain ⟨c,hc⟩ := (hg z).mpr ⟨_,hz⟩
  have ec := residue_of_decomp v constants hg z _ _ hz hc
  refine ⟨B^m*c,?_,?_⟩
  · have h : y = x^m * z := (mul_div_cancel₀ _ (pow_ne_zero m xn)).symm
    rw [h,map_mul,map_pow,map_mul,map_pow,hb,hc,← map_pow,← map_mul,mul_pow,mul_assoc]
  · rw [map_mul,map_pow,ec,map_mul,map_pow,constantCoeff_inv,mul_pow,mul_assoc]

end Mathieu.LocalTails.Infinity
