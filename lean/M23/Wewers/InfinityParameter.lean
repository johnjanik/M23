import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order

/-!
The quotient parameter at infinity has the form q = X^23 / U,
where U^n = 1 + X^d V and n,d and V(0) are units. In characteristic
23 only the variation of U contributes to dq.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Ramified

variable {k : Type} [Field k]

open Polynomial in
theorem root_one (A : PowerSeries k) (hA : PowerSeries.constantCoeff A = 1)
    (n : ℕ) (hn : (n : k) ≠ 0) :
    ∃ U : PowerSeries k, PowerSeries.constantCoeff U = 1 ∧ U ^ n = A := by
  let J : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  let P := X^n - C A
  have hm : P.Monic := monic_X_pow_sub_C A (by rintro rfl; simp at hn)
  have mem (x : PowerSeries k) : x ∈ J ↔ PowerSeries.constantCoeff x = 0 := by
    unfold J
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
  have zero : P.eval 1 ∈ J := by
    rw [mem]
    simp [P,hA]
  have unit : IsUnit (P.derivative.eval 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    simpa [P,derivative_X_pow] using hn
  obtain ⟨U,hU,hc⟩ := HenselianRing.is_henselian (I := J) P hm _ zero (unit.map _)
  rw [mem,map_sub,map_one,sub_eq_zero] at hc
  rw [IsRoot.def] at hU
  exact ⟨U,hc,by simpa [P,sub_eq_zero] using hU⟩

open PowerSeries

private theorem order_zero_of_const {u : PowerSeries k} (h : constantCoeff u ≠ 0) :
    u.order = 0 :=
  not_ne_iff.mp (mt order_ne_zero_iff_constCoeff_eq_zero.mp h)

theorem derivative_leading (V : PowerSeries k) (hV : constantCoeff V ≠ 0)
    (d : ℕ) (hd : (d : k) ≠ 0) :
    (derivative (1 + X^d * V)).order = ↑(d-1 : ℕ) := by
  have hd' : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have he : derivative (1 + X^d * V) = X^(d-1) * (X * derivative V + V * C (d : k)) := by
    rw [map_add,derivative_one,zero_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      derivative_X_pow,mul_add,← mul_assoc (X^(d-1)) X,← pow_succ,Nat.sub_add_cancel hd']
    ring
  rw [he,order_mul,order_X_pow,order_zero_of_const,add_zero]
  simp [hV,hd]

theorem parameter_order [CharP k 23] (U V q : PowerSeries k)
    (hU : constantCoeff U = 1) (hV : constantCoeff V ≠ 0)
    (n d : ℕ) (hn : (n : k) ≠ 0) (hd : (d : k) ≠ 0)
    (hu : U^n = 1 + X^d * V) (hq : q * U = X^23) :
    q.order = 23 ∧ (derivative q).order = ↑(22+d : ℕ) := by
  have h₀ := order_zero_of_const (ne_zero_of_eq_one hU)
  have h₁ : q.order = 23 := by
    have h := congrArg PowerSeries.order hq
    rw [order_mul,h₀,add_zero,order_X_pow] at h
    exact h
  have h₂ : (derivative U).order = ↑(d-1 : ℕ) := by
    have h := derivative_leading V hV d hd
    have hu' : ((n : PowerSeries k) * U^(n-1)).order = 0 :=
      order_zero_of_const (by simp [hU,hn])
    rwa [← hu,derivative_pow,order_mul,hu',zero_add] at h
  have h := congrArg derivative hq
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X_pow,CharP.cast_eq_zero k 23,
    map_zero,zero_mul,add_eq_zero_iff_eq_neg] at h
  have hd' : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have eq := congrArg PowerSeries.order h
  rw [order_mul,h₁,h₂,order_neg,order_mul,h₀,zero_add] at eq
  refine ⟨h₁,eq.symm.trans ?_⟩
  rw [show 22+d = 23+(d-1) by omega,Nat.cast_add,Nat.cast_ofNat]

end Mathieu.LocalTails.Ramified
