import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Lift a simple zero of a possibly nonmonic equation on a completed chart.
Newton correction uses the inverse derivative at the initial point. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial

variable {A k : Type} [CommRing A] [Field k] (φ : A →+* k)
  (sur : Function.Surjective φ) [IsAdicComplete (RingHom.ker φ) A]
include sur

theorem chart_unit {d : A} (hd' : φ d ≠ 0) : IsUnit d := by
    let I := RingHom.ker φ
    obtain ⟨b',hb'⟩ := sur (φ d)⁻¹
    have hu' : d*b'-1 ∈ I := by
      change φ _ = 0
      rw [map_sub,map_one,map_mul,hb',mul_inv_cancel₀ hd',sub_self]
    have := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    refine isUnit_iff_exists.mpr ⟨Ideal.Quotient.mk I b',?_⟩
    rw [mul_comm (Ideal.Quotient.mk I b'),and_self,← map_mul,← sub_eq_zero,← map_one (Ideal.Quotient.mk I),← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hu'

theorem chart_hensel (f : A[X]) (a : k)
    (ha : (f.map φ).eval a = 0) (hd : (f.map φ).derivative.eval a ≠ 0) :
    ∃! z : A, φ z = a ∧ f.eval z = 0 := by
  let I := RingHom.ker φ
  obtain ⟨x,hx⟩ := sur a
  obtain ⟨b,hb⟩ := sur ((f.map φ).derivative.eval a)⁻¹
  let v (r : A) := -(b * f.eval r)
  let z (n : ℕ) : A := Nat.rec (motive := fun _ => A) x (fun _ r => r + v r) n
  have step (n : ℕ) : z (n+1) = z n + v (z n) := rfl
  have approx (n : ℕ) : φ (z n) = a ∧ f.eval (z n) ∈ I^(n+1) := by
    induction n with
    | zero =>
      refine ⟨hx,?_⟩
      rw [zero_add,pow_one]
      change φ (f.eval x) = 0
      rwa [← eval_map_apply,hx]
    | succ n ih =>
      have hv : v (z n) ∈ I^(n+1) :=
        (I^(n+1)).neg_mem ((I^(n+1)).mul_mem_left _ ih.2)
      have hi : v (z n) ∈ I := Ideal.pow_le_self (Nat.succ_ne_zero n) hv
      rw [step]
      refine ⟨by rw [map_add,ih.1,show φ (v (z n)) = 0 from hi,add_zero],?_⟩
      have hu : 1 - f.derivative.eval (z n) * b ∈ I := by
        change φ _ = 0
        rw [map_sub,map_one,map_mul,← eval_map_apply,← derivative_map,ih.1,hb,
          mul_inv_cancel₀ hd,sub_self]
      obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add (z n) (v (z n))
      rw [← hc,pow_succ I (n+1),add_assoc]
      apply Ideal.add_mem
      · rw [sq]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hv hi)
      · convert Ideal.mul_mem_mul ih.2 hu using 1
        unfold v
        ring
  have seq : ∀ {m n : ℕ}, m ≤ n → z m ≡ z n [SMOD (I^m • ⊤ : Ideal A)] := by
    intro m n h
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      rw [step,← add_zero (z m)]
      refine ih.add (SModEq.zero.mpr ?_).symm
      exact (I^m).neg_mem ((I^m).mul_mem_left _
        (Ideal.pow_le_pow_right (Nat.le_succ_of_le h) (approx n).2))
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I := I) z seq
  have hy' (n : ℕ) : z n ≡ y [SMOD I^n] := by
    simpa only [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one] using hy n
  have hy0 : φ y = a := by
    have t := hy' 1
    rw [pow_one,SModEq.sub_mem] at t
    change φ _ = 0 at t
    rwa [map_sub,(approx 1).1,sub_eq_zero,eq_comm] at t
  have hfy : f.eval y = 0 := by
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
    exact ((hy' n).symm.eval f).trans (SModEq.zero.mpr
      (Ideal.pow_le_pow_right (Nat.le_succ n) (approx n).2))
  refine ⟨y,⟨hy0,hfy⟩,?_⟩
  rintro u ⟨hu,hfu⟩
  obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add y (u-y)
  have hd' : φ (c * (u-y) + f.derivative.eval y) ≠ 0 := by
    rwa [map_add,map_mul,map_sub,hu,hy0,sub_self,mul_zero,zero_add,
      ← eval_map_apply,← derivative_map,hy0]
  let d := c * (u-y) + f.derivative.eval y
  have hunit : IsUnit d := by
    exact chart_unit φ sur hd'
  rw [add_sub_cancel,hfu,hfy,add_zero] at hc
  apply sub_eq_zero.mp
  apply hunit.mul_left_cancel
  rw [mul_zero,show d = _ from rfl,add_mul, mul_assoc,← sq]
  exact hc
end Mathieu.LocalTails.Central
