import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
For any perfect residue field of characteristic 23 use the complete
discrete valuation ring of Witt vectors. A simple root in the given
residue field has a unique lift, using its actual zeroth coefficient.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.WittBase
open Polynomial

scoped instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

abbrev W (k : Type) := WittVector 23 k

variable (k : Type) [Field k]

abbrev reduction : W k →+* k := WittVector.constantCoeff

theorem surjective : Function.Surjective (reduction k) :=
  WittVector.constantCoeff_surjective 23

theorem reduce_teichmuller (t : k) : reduction k (WittVector.teichmuller 23 t) = t :=
  WittVector.teichmuller_coeff_zero 23 t

variable [CharP k 23]

theorem charZero : CharZero (W k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
  intro p hp h
  have e := congrArg (reduction k) h
  rw [map_natCast, map_zero, CharP.cast_eq_zero_iff k 23,
    Nat.prime_dvd_prime_iff_eq (by decide) hp] at e
  subst p
  exact WittVector.p_ne_zero 23 k h

theorem unit_iff (a : W k) : IsUnit a ↔ reduction k a ≠ 0 :=
  ⟨fun h => (h.map (reduction k)).ne_zero, WittVector.isUnit_of_coeff_zero_ne_zero a⟩

variable [PerfectRing k 23]

theorem ker_eq_span : RingHom.ker (reduction k) = Ideal.span {(23 : W k)} := by
  simpa only [Nat.cast_ofNat] using WittVector.ker_constantCoeff (p := 23) (k := k)

theorem complete : IsAdicComplete (RingHom.ker (reduction k)) (W k) := by
  rw [ker_eq_span]
  simpa only [Nat.cast_ofNat] using WittVector.isAdicCompleteIdealSpanP (p := 23) (k := k)

theorem henselian : HenselianRing (W k) (RingHom.ker (reduction k)) := by
  have := complete k
  infer_instance

theorem ker_eq_maximal : RingHom.ker (reduction k) = IsLocalRing.maximalIdeal (W k) := by
  ext a
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, unit_iff, not_not]

variable {k}

/-- Hensel lifting with uniqueness in the specified residue class. -/
theorem lift_root (f : (W k)[X]) (hf : f.Monic) (t : k)
    (ht : (f.map (reduction k)).IsRoot t)
    (hd : (f.map (reduction k)).derivative.eval t ≠ 0) :
    ∃! a : W k, f.IsRoot a ∧ reduction k a = t := by
  have := henselian k
  have hu (b : W k) (hb : reduction k b = t) : IsUnit (f.derivative.eval b) := by
    rw [unit_iff, ← eval_map_apply, ← derivative_map, hb]
    exact hd
  obtain ⟨b,hb⟩ := surjective k t
  have he : f.eval b ∈ RingHom.ker (reduction k) := by
    rw [RingHom.mem_ker, ← eval_map_apply, hb]
    exact ht
  obtain ⟨a,ha,har⟩ := HenselianRing.is_henselian f hf b he
    ((hu b hb).map (Ideal.Quotient.mk _))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hb] at har
  refine ⟨a,⟨ha,har⟩,?_⟩
  rintro c ⟨hc,hcr⟩
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f) hc ha _ (hu c hcr)
  rw [unit_iff, map_sub, hcr, har, sub_self, not_ne_iff]

end Mathieu.LocalTails.WittBase
