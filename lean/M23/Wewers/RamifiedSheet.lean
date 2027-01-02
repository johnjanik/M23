import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
A formal branch at a multiple zero. Write f(X)=(X-c)^e Q(X).
To lift a root of f(x)=s^e write x=c+sY. The polynomial
1 - Y^e Q(c+sY) has constant coefficient one, so its reciprocal
is monic. Its simple nonzero root in the residue field lifts to
a unit by Hensel. Inverting this unit supplies the first jet.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Ramified
open Polynomial
variable {k : Type} [Field k]

private theorem series_hensel (P : (PowerSeries k)[X]) (hP : P.Monic) (a : k)
    (h : (P.map PowerSeries.constantCoeff).IsRoot a)
    (hd : (P.map PowerSeries.constantCoeff).derivative.eval a ≠ 0) :
    ∃ b : PowerSeries k, P.IsRoot b ∧ PowerSeries.constantCoeff b = a := by
  let J : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have mem (x : PowerSeries k) : x ∈ J ↔ PowerSeries.constantCoeff x = 0 := by
    rw [show J = _ from rfl, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have zero : P.eval (PowerSeries.C a) ∈ J := by
    rw [mem,← eval_map_apply,PowerSeries.constantCoeff_C]
    exact h
  have unit : IsUnit (P.derivative.eval (PowerSeries.C a)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,← eval_map_apply,← derivative_map,
      PowerSeries.constantCoeff_C,isUnit_iff_ne_zero]
    exact hd
  obtain ⟨b,hb,hc⟩ := HenselianRing.is_henselian (I := J) P hP _ zero (unit.map _)
  rw [mem,map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] at hc
  exact ⟨b,hb,hc⟩

private theorem solve_unit [IsAlgClosed k] (P : (PowerSeries k)[X])
    (e : ℕ) (he : 0 < e) (he' : (e : k) ≠ 0) (a : k) (ha : a ≠ 0)
    (hP : P.eval 0 = 1)
    (hred : P.map PowerSeries.constantCoeff = 1 - C a * X^e) :
    ∃ y : PowerSeries k, P.IsRoot y ∧ IsUnit y := by
  let N := P.natDegree + e
  have leN : P.natDegree ≤ N := Nat.le_add_right _ _
  have heN : e ≤ N := Nat.le_add_left _ _
  have hm : (reflect N P).Monic :=
    monic_of_natDegree_le_of_coeff_eq_one N
      (natDegree_reflect_le.trans (max_le le_rfl leN))
      (by rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,hP])
  have hmap : (reflect N P).map PowerSeries.constantCoeff =
      X^P.natDegree * (X^e-C a) := by
    rw [← reflect_map,hred,reflect_sub,reflect_one,reflect_C_mul_X_pow,revAt_le heN]
    unfold N
    rw [Nat.add_sub_cancel,pow_add,mul_sub,mul_comm (C a)]
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a he
  have hn : b ≠ 0 := by rintro rfl; rw [zero_pow he.ne'] at hb; exact ha hb.symm
  have hroot : ((reflect N P).map PowerSeries.constantCoeff).IsRoot b := by
    rw [hmap,IsRoot.def,eval_mul,eval_sub,eval_C,eval_pow,eval_X,eval_pow,eval_X,hb,sub_self,mul_zero]
  have hder : ((reflect N P).map PowerSeries.constantCoeff).derivative.eval b ≠ 0 := by
    rw [hmap,derivative_mul,derivative_sub,derivative_C,derivative_X_pow e,
      eval_add,eval_mul,eval_sub,eval_C,eval_pow,eval_X,hb,sub_self,mul_zero,
      zero_add,sub_zero,eval_mul,eval_mul,eval_C,eval_pow,eval_X,eval_pow,eval_X]
    exact mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero he' (pow_ne_zero _ hn))
  obtain ⟨z,hz,hz'⟩ := series_hensel _ hm _ hroot hder
  have hu : IsUnit z := by
    rw [PowerSeries.isUnit_iff_constantCoeff,hz',isUnit_iff_ne_zero]
    exact hn
  let := hu.invertible
  have hv := (eval₂_reflect_eq_zero_iff (RingHom.id (PowerSeries k)) z N
    (reflect N P) (natDegree_reflect_le.trans (max_le le_rfl leN)))
  rw [reflect_reflect,eval₂_id,eval₂_id] at hv
  exact ⟨⅟ z, hv.mpr hz, ⟨⟨⅟ z,z,invOf_mul_self _,mul_invOf_self _⟩,rfl⟩⟩

theorem sheet [IsAlgClosed k] (f Q : k[X]) (c : k) (e : ℕ)
    (he : 0 < e) (he' : (e : k) ≠ 0)
    (hf : f = (X-C c)^e * Q) (hc : Q.eval c ≠ 0) :
    ∃ x : PowerSeries k, f.eval₂ PowerSeries.C x = PowerSeries.X ^ e ∧
      PowerSeries.coeff 1 x ≠ 0 := by
  let s := PowerSeries.X (R := k)
  let u := PowerSeries.C (R := k)
  let P := 1 - (Q.map u).comp (C (u c) + C s * X) * X ^ e
  have hred : P.map PowerSeries.constantCoeff = 1 - C (Q.eval c) * X^e := by
    have h : PowerSeries.constantCoeff.comp u = RingHom.id k :=
      RingHom.ext fun x => PowerSeries.constantCoeff_C x
    unfold P
    rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_comp,Polynomial.map_map,h,Polynomial.map_id,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
      Polynomial.map_C, PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_C,
      map_zero,zero_mul,add_zero,comp_C]
  obtain ⟨y,hp,hy⟩ := solve_unit P e he he' (Q.eval c) hc
    (by simp [P,zero_pow he.ne']) hred
  refine ⟨u c + s*y,?_,?_⟩
  · rw [IsRoot.def,show P = _ from rfl,eval_sub,eval_one,eval_mul,eval_pow,eval_X,
      eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,eval_map,sub_eq_zero] at hp
    rw [hf,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C]
    change ((u c + s*y) - u c)^e * eval₂ u (u c+s*y) Q = s^e
    rw [add_sub_cancel_left,mul_pow,mul_assoc,mul_comm (y^e),← hp,mul_one]
  · rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero] at hy
    rw [map_add,PowerSeries.coeff_C,ite_eq_right (by decide : (1:ℕ) ≠ 0),zero_add,
      PowerSeries.coeff_succ_X_mul 0,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hy

end Mathieu.LocalTails.Ramified
