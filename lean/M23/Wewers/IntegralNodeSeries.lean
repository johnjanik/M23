import M23.Wewers.IntegralNodeCompletion
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Completeness of the one-variable power series base for the
(maximal ideal, variable) topology. The degree-i coefficient of an
element of the nth ideal power lies in the (n-i)th coefficient ideal. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing PowerSeries
section Basic
variable {R : Type} [CommRing R] [IsLocalRing R]

def seriesIdeal (R : Type) [CommRing R] [IsLocalRing R] : Ideal (PowerSeries R) :=
  (maximalIdeal R).map C ⊔ Ideal.span {X}

private theorem map_power {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
    {f : A →+* B} (h : I.map f ≤ J) (n : ℕ) {x : A} (hx : x ∈ I^n) : f x ∈ J^n := by
  have g : (I ^ n).map f ≤ J^n := by
    rw [Ideal.map_pow]
    clear hx
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ];exact Ideal.mul_mono ih h
  exact g (Ideal.mem_map_of_mem _ hx)

theorem in_power (f : PowerSeries R) (n : ℕ)
    (hf : ∀ i, PowerSeries.coeff i f ∈ maximalIdeal R ^ (n-i)) :
    f ∈ seriesIdeal R ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [eq_X_mul_shift_add_const f]
    refine Ideal.add_mem _ ?_ ?_
    · rw [pow_succ']
      apply Ideal.mul_mem_mul
      · exact Submodule.mem_sup_right (Ideal.subset_span (by simp))
      · apply ih
        intro i
        rw [coeff_mk]
        simpa only [Nat.succ_sub_succ_eq_sub] using hf (i+1)
    · apply map_power (I := maximalIdeal R) (f := C) le_sup_left
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hf 0

theorem poly_power (f : Polynomial R) (n : ℕ)
    (hf : ∀ i, f.coeff i ∈ maximalIdeal R ^ (n-i)) :
    f ∈ baseIdeal R ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [← Polynomial.X_mul_divX_add f]
    refine Ideal.add_mem _ ?_ ?_
    · rw [pow_succ']
      apply Ideal.mul_mem_mul
      · exact Submodule.mem_sup_right (Ideal.subset_span (by simp))
      · apply ih
        intro i
        rw [Polynomial.coeff_divX]
        simpa only [Nat.succ_sub_succ_eq_sub] using hf (i+1)
    · exact map_power (I := maximalIdeal R) (f := Polynomial.C) le_sup_left _ (hf 0)

end Basic

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem power_coeff {f : PowerSeries R} {n : ℕ} (hf : f ∈ seriesIdeal R ^ n)
    (i : ℕ) : PowerSeries.coeff i f ∈ maximalIdeal R ^ (n-i) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have e := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  induction n generalizing i f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show seriesIdeal R ^ n * seriesIdeal R =
        seriesIdeal R ^ n * (Ideal.span {C π} ⊔ Ideal.span {X}) by
        congr 1; unfold seriesIdeal;rw [e,Ideal.map_span,Set.image_singleton],
      Ideal.mul_sup,Submodule.mem_sup] at hf
    obtain ⟨a,ha,b,hb,rfl⟩ := hf
    obtain ⟨p,hp,rfl⟩ := Ideal.mem_mul_span_singleton.mp ha
    obtain ⟨q,hq,rfl⟩ := Ideal.mem_mul_span_singleton.mp hb
    rw [map_add,coeff_mul_C]
    refine Ideal.add_mem _ ?_ ?_
    · apply Ideal.pow_le_pow_right (show n+1-i ≤ (n-i)+1 by omega)
      rw [pow_succ]
      exact Ideal.mul_mem_mul (ih hp i) hπ.not_isUnit
    · cases i with
      | zero => simp [coeff_zero_eq_constantCoeff_apply]
      | succ i => rw [coeff_succ_mul_X,Nat.succ_sub_succ_eq_sub]; exact ih hq i

theorem series_complete [IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete (seriesIdeal R) (PowerSeries R) where
  haus' x hx := by
    ext i
    rw [map_zero]
    apply IsHausdorff.haus' (I := maximalIdeal R)
    intro n
    have h := hx (n+i)
    rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top] at h ⊢
    simpa using power_coeff h i
  prec' f hf := by
    have conv (i : ℕ) := IsPrecomplete.prec' (I := maximalIdeal R)
      (fun n => PowerSeries.coeff i (f (n+i))) (by
        intro m n h
        have hs := hf (Nat.add_le_add_right h i)
        rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] at hs ⊢
        simpa only [map_sub,Nat.add_sub_cancel] using power_coeff hs i)
    choose a ha using conv
    refine ⟨mk a,fun n => ?_⟩
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
    apply in_power
    intro i
    rw [map_sub,coeff_mk]
    by_cases hi : i ≤ n
    · have h := ha i (n-i)
      rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Nat.sub_add_cancel hi] at h
      exact h
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]

end Mathieu.LocalTails.IntegralNode
