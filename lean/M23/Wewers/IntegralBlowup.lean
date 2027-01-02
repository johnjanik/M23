import M23.Wewers.IntegralScales

/-! Strict transform of the Kummer equation on the proposed source node.
For u v = λ, write x = u^23 Z and Y = 1+u^h. Both terms of the
equation admit division by u^(23h) before reducing at u = v = 0. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {A k : Type} [CommRing A] [Field k] (φ : A →+* k)
  (u v : A) (h : ℕ) (hh : 0 < h) (e : (u*v)^(22*h) = -23) (hu : φ u = 0) (hv : φ v = 0)

include e hh hv in
theorem divide_power :
    ∃ w : A, (1+u^h)^23 - 1 = u^(23*h)*w ∧ φ w = 1 := by
  let F (i : ℕ) := (Nat.choose 23 (i+1) / 23 : ℕ)
  let a (i : ℕ) := v^(22*h) * u^(h*i) * (F i : A)
  have term (i : ℕ) (hi : i ∈ Finset.range 22) :
      (u^h)^(i+1) * (Nat.choose 23 (i+1) : A) = -(u^(23*h) * a i) := by
    have hd := (show Nat.Prime 23 by decide).dvd_choose_self (Nat.succ_ne_zero i)
      (show i+1 < 23 from Nat.succ_lt_succ (Finset.mem_range.mp hi))
    have eq : (23:A) * (F i : A) = (Nat.choose 23 (i+1) : A) := by
      have e' := congrArg (fun n : ℕ => (n : A)) (Nat.mul_div_cancel' hd)
      simp only [Nat.cast_mul,Nat.cast_ofNat] at e'
      exact e'
    have ep : (23:A) = -(u^(22*h)*v^(22*h)) := by rw [← mul_pow,e,neg_neg]
    rw [← eq,ep,← pow_mul, Nat.mul_succ, pow_add,
      show 23*h = h+22*h by omega,pow_add]
    unfold a
    ring
  refine ⟨1 - ∑ i ∈ Finset.range 22, a i,?_,?_⟩
  · rw [add_comm,add_pow,Finset.sum_range_succ _ 23,Finset.sum_range_succ' _ 22]
    simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one]
    rw [Finset.sum_congr rfl term,Finset.sum_neg_distrib,← Finset.mul_sum,← pow_mul,
      Nat.mul_comm h 23]
    ring
  · simp [a,hv,zero_pow (by omega : 22*h ≠ 0)]

include hh e hu in
theorem divide_difference (hlt : h < 23) (P : A[X]) (h0 : P.coeff 0 = 0)
    (div : ∀ r : ℕ, r < h → (23 : A) ∣ P.coeff r) :
    ∃ D : A[X], P.comp (C (u^23) * X) = C (u^(23*h)) * D ∧
      D.map φ = C (φ (P.coeff h)) * X^h := by
  have step (r : ℕ) : ∃ b : A, P.coeff r * u^(23*r) = u^(23*h) * b ∧
      φ b = if r = h then φ (P.coeff h) else 0 := by
    rcases lt_trichotomy r h with hr | rfl | hr
    · rw [ite_eq_right hr.ne]
      by_cases hz : r = 0
      · subst r
        exact ⟨0,by rw [h0,zero_mul,mul_zero],map_zero _⟩
      obtain ⟨c,hc⟩ := div r hr
      refine ⟨-(v^(22*h)*c) * u^(23*r-h),?_,?_⟩
      · calc
          _ = u^(22*h) * u^(23*r) * -(v^(22*h)*c) := by
            rw [hc,show (23:A) = -(u^(22*h)*v^(22*h)) by rw [← mul_pow,e,neg_neg]]
            ring
          _ = _ := by
            rw [← pow_add, show 22*h+23*r = 23*h+(23*r-h) by omega,pow_add]
            ring
      · rw [map_mul,map_pow,hu,zero_pow (by omega : 23*r-h ≠ 0),mul_zero]
    · exact ⟨P.coeff _,mul_comm _ _,by rw [ite_eq_left rfl]⟩
    · rw [ite_eq_right hr.ne']
      refine ⟨P.coeff r * u^(23*r-23*h),?_,?_⟩
      · rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega : 23*h ≤ 23*r)]
      · rw [map_mul,map_pow,hu,zero_pow (by omega : 23*r-23*h ≠ 0),mul_zero]
  choose b hb eb using step
  let N := P.natDegree + h + 1
  refine ⟨∑ r ∈ Finset.range N, C (b r) * X^r,?_,?_⟩
  · rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < N by unfold N; omega),
      sum_comp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,← pow_mul,
      ← mul_assoc,← map_mul,hb,map_mul,mul_assoc]
  · rw [Polynomial.map_sum,Finset.sum_eq_single_of_mem h
      (Finset.mem_range.mpr (show h < N by unfold N; omega))]
    · rw [Polynomial.map_mul,Polynomial.map_C,eb,ite_eq_left rfl,Polynomial.map_pow,
        Polynomial.map_X]
    · intro r _ hr
      rw [Polynomial.map_mul,Polynomial.map_C,eb,ite_eq_right hr,map_zero,zero_mul]

end Mathieu.LocalTails.Central
