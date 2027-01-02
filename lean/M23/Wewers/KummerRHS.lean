import M23.Wewers.CentralProduct

/-!
After substituting x = ϖ^23 X and dividing by ϖ^(23h), the first
coefficient surviving reduction determines the residual tail equation.
Construct the quotient coefficient by coefficient, without dividing in R.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Central
open Polynomial

theorem scaled_rhs {R S : Type*} [CommRing R] [CommRing S]
    (P : R[X]) (h : ℕ) (hh : 0 < h) (hlt : h < 23) (ϖ : R) (φ : R →+* S)
    (hϖ : ϖ^(22*h) = -23) (hφ : φ ϖ = 0) (h0 : P.coeff 0 = 0)
    (hdiv : ∀ k : ℕ, 0 < k → k < h → (23 : R) ∣ P.coeff k) :
    ∃ D : R[X], P.comp (C (ϖ^23) * X) = C (ϖ^(23*h)) * D ∧
      D.map φ = C (φ (P.coeff h)) * X^h := by
  have step (k : ℕ) : ∃ b : R, P.coeff k * ϖ^(23*k) = ϖ^(23*h) * b ∧
      φ b = if k = h then φ (P.coeff h) else 0 := by
    rcases lt_trichotomy k h with hk | rfl | hk
    · rw [ite_eq_right hk.ne]
      by_cases hz : k = 0
      · subst k
        exact ⟨0,by rw [h0,zero_mul,mul_zero],map_zero _⟩
      obtain ⟨c,hc⟩ := hdiv k (by omega) hk
      refine ⟨-c * ϖ^(23*k-h),?_,?_⟩
      · calc
          _ = ϖ^(22*h) * ϖ^(23*k) * -c := by rw [hϖ,hc]; ring
          _ = _ := by
            rw [← pow_add, show 22*h+23*k = 23*h+(23*k-h) by omega, pow_add]
            ring
      · rw [map_mul,map_pow,hφ,zero_pow (by omega : 23*k-h ≠ 0),mul_zero]
    · exact ⟨P.coeff _,mul_comm _ _,by rw [ite_eq_left rfl]⟩
    · rw [ite_eq_right hk.ne']
      refine ⟨P.coeff k * ϖ^(23*k-23*h),?_,?_⟩
      · rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega : 23*h ≤ 23*k)]
      · rw [map_mul,map_pow,hφ,zero_pow (by omega : 23*k-23*h ≠ 0),mul_zero]
  choose b hb eb using step
  let N := P.natDegree + h + 1
  refine ⟨∑ k ∈ Finset.range N, C (b k) * X^k, ?_, ?_⟩
  · rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < N by unfold N; omega),
      sum_comp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, ← pow_mul,
      ← mul_assoc, ← map_mul, hb, map_mul, mul_assoc]
  · rw [Polynomial.map_sum, Finset.sum_eq_single_of_mem h
      (Finset.mem_range.mpr (show h < N by unfold N; omega))]
    · rw [Polynomial.map_mul, Polynomial.map_C, eb, ite_eq_left rfl,
        Polynomial.map_pow, Polynomial.map_X]
    · intro k _ hk
      rw [Polynomial.map_mul, Polynomial.map_C, eb, ite_eq_right hk, map_zero, zero_mul]

end Mathieu.LocalTails.Central
