import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

/-! Substitution at a series of strictly positive finite order gives an embedding
of power series rings, and hence of their fraction fields. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries

variable {k : Type} [Field k] {d : ℕ} {t : PowerSeries k}
  (hd : 0 < d) (ht : t.order = d)

include hd ht in
theorem sub_has : HasSubst t :=
  HasSubst.of_constantCoeff_zero (order_ne_zero_iff_constCoeff_eq_zero.mp
    (by rw [ht]; exact_mod_cast hd.ne'))

def sub : PowerSeries k →+* PowerSeries k :=
  (PowerSeries.substAlgHom (R := k) (sub_has hd ht)).toRingHom

theorem sub_X : sub hd ht X = t :=
  PowerSeries.substAlgHom_X (sub_has hd ht)

theorem sub_C (a : k) : sub hd ht (C a) = C a :=
  (PowerSeries.substAlgHom (R := k) (sub_has hd ht)).commutes a

theorem sub_order (f : PowerSeries k) : (sub hd ht f).order = d*f.order := by
  by_cases h : f = 0
  · rw [h,map_zero,order_zero,ENat.mul_top (by exact_mod_cast hd.ne')]
  have hm := (isUnit_divided_by_X_pow_order h).map (sub hd ht)
  calc
    _ = (sub hd ht (X ^ f.order.toNat * f.divXPowOrder)).order := by
      rw [X_pow_order_mul_divXPowOrder]
    _ = _ := by
      rw [map_mul,map_pow,sub_X,order_mul,order_pow,ht,order_zero_of_isUnit hm,
        add_zero,nsmul_eq_mul,coe_toNat_order h,mul_comm]

theorem sub_injective : Function.Injective (sub hd ht) := by
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  by_contra h
  have hm := sub_order hd ht f
  rw [hf,order_zero,← coe_toNat_order h,← Nat.cast_mul] at hm
  exact ENat.natCast_ne_top _ hm.symm

def fracSub : FractionRing (PowerSeries k) →+* FractionRing (PowerSeries k) :=
  IsFractionRing.map (sub_injective hd ht)

theorem fracSub_apply (f : PowerSeries k) :
    fracSub hd ht (algebraMap _ (FractionRing (PowerSeries k)) f) =
      algebraMap _ _ (sub hd ht f) := by
  unfold fracSub IsFractionRing.map
  simp

end Mathieu.LocalTails.Infinity
