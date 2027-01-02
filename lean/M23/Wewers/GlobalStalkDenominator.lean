import M23.Wewers.IntegralSpecialCentre
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! A valuation ring containing a Dedekind ring in its fraction field
is obtained by inverting functions nonvanishing at the given point. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open IsLocalRing Infinity
variable {E : Type} [Field E]

def Denominators (A : Subring E) (V : ValuationSubring E) : Prop :=
  ∀ x : V, ∃ d : V, d.val ∈ A ∧ IsUnit d ∧ (x*d).val ∈ A

theorem dedekind_denominators (A : Subring E) [IsDedekindDomain A] [IsFractionRing A E]
    (V : ValuationSubring E) (h : A ≤ V.toSubring) : Denominators A V := by
  let j : A →+* V := A.inclusion h
  let I := (maximalIdeal V).comap j
  have hp : I.IsPrime := Ideal.comap_isPrime _ _
  have unit (a : A) : a ∈ I.primeCompl ↔ IsUnit (j a) := by
    change j a ∉ maximalIdeal V ↔ _
    rw [mem_maximalIdeal,mem_nonunits_iff,not_not]
  intro x
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective A x.val
  have hbn : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have eb : j b ≠ 0 := fun e => hbn (Subtype.ext (congrArg (fun x : V => x.val) e))
  have hx : x * j b = j a := Subtype.ext ((eq_div_iff
    (map_ne_zero_iff _ (IsFractionRing.injective A E) |>.mpr hbn)).mp he.symm)
  by_cases hI : I = ⊥
  · exact ⟨j b,b.property,(unit b).mp (by change b ∉ I; rw [hI];exact hbn),
      by rw [hx];exact a.property⟩
  let L := Localization.AtPrime I
  have : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hI L
  let m := algebraMap A L
  let t : L →+* V := IsLocalization.lift (M := I.primeCompl)
    (g := j) fun u => (unit _).mp u.property
  have em (a : A) : t (m a) = j a := IsLocalization.lift_eq _ _
  have local_t (y : L) (hy : IsUnit (t y)) : IsUnit y := by
    obtain ⟨⟨u,d⟩,e⟩ := IsLocalization.surj I.primeCompl y
    change y * m d.val = m u at e
    have hu : IsUnit (m u) := by
      apply (IsLocalization.AtPrime.isUnit_to_map_iff L I u).mpr
      apply (unit u).mpr
      rw [← em,← e,map_mul,em]
      exact hy.mul ((unit _).mp d.property)
    exact isUnit_of_mul_isUnit_left (e.symm ▸ hu : IsUnit (y*m d.val))
  obtain ⟨c,hc⟩ := ValuationRing.cond (m b) (m a)
  have hr : ∃ z, t z = x := by
    rcases hc with hc|hc
    · have e := congrArg t hc
      rw [map_mul,em,em,← hx,mul_comm] at e
      exact ⟨c,mul_right_cancel₀ eb e⟩
    · have e := congrArg t hc
      rw [map_mul,em,em,← hx,mul_comm x,mul_assoc] at e
      have e' : x * t c = 1 := mul_left_cancel₀ eb (e.trans (mul_one _).symm)
      obtain ⟨z,hz⟩ := (local_t c (IsUnit.of_mul_eq_one x ((mul_comm _ _).trans e'))).exists_right_inv
      refine ⟨z,?_⟩
      have et : t c * t z = 1 := by rw [← map_mul,hz,map_one]
      exact (left_inv_eq_right_inv e' et).symm
  obtain ⟨z,rfl⟩ := hr
  obtain ⟨⟨u,d⟩,e⟩ := IsLocalization.surj I.primeCompl z
  change z * m d.val = m u at e
  refine ⟨j d.val,d.val.property,(unit _).mp d.property,?_⟩
  rw [← em,← map_mul,e,em]
  exact u.property

end Mathieu.LocalTails.Marking
