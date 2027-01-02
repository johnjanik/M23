import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Monic simple root lifting for the formal series parameter. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial
variable {k : Type} [Field k]

theorem series_hensel (P : (PowerSeries k)[X]) (hP : P.Monic) (a : k)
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

end Mathieu.LocalTails.Tail
