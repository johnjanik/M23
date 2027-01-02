import M23.Geometric.Presentation
import M23.Frobenius

/-!
An explicit normal field for the rational and sextic components, with an
integral fourth root of −23 and a primitive fourth root of unity.
-/
set_option autoImplicit false
noncomputable section
open Polynomial NumberField
namespace M23Audit.Hurwitz

def auxPoly : ℚ[X] := poly * (X^4 + 23) * (X^2 + 1)

abbrev N := auxPoly.SplittingField

instance numberFieldN : NumberField N := NumberField.of_module_finite ℚ N
instance galoisN : IsGalois ℚ N := IsGalois.mk

theorem auxDegree : auxPoly.natDegree = 13 := by
  unfold auxPoly poly f
  compute_degree!

private theorem auxNe : auxPoly.map (algebraMap ℚ N) ≠ 0 := by
  intro h
  have t := natDegree_map (p := auxPoly) (algebraMap ℚ N)
  rw [h,natDegree_zero,auxDegree] at t
  contradiction

theorem poly_splits : (poly.map (algebraMap ℚ N)).Splits := by
  apply (SplittingField.splits auxPoly).of_dvd auxNe
  unfold auxPoly
  simp only [Polynomial.map_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right ..) _

theorem exists_pi : ∃ π : 𝓞 N, π^4 = -23 := by
  have s : ((X : N[X]) ^4 + C 23).Splits := by
    apply (SplittingField.splits auxPoly).of_dvd auxNe
    unfold auxPoly
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
    exact dvd_mul_of_dvd_left (dvd_mul_left (X^4 + 23) _) _
  obtain ⟨p,h⟩ := s.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide)]; norm_num)
  have pow : p^4 = -23 := by simpa only [eval_add, eval_pow, eval_X, eval_C, add_eq_zero_iff_eq_neg] using h
  have hp : IsIntegral ℤ p := IsIntegral.of_pow (n := 4) (by decide)
    (by rw [pow]; exact (isIntegral_natCast 23).neg)
  refine ⟨⟨p,hp⟩,RingOfIntegers.ext ?_⟩
  change p^4 = (algebraMap (𝓞 N) N) (-23)
  rw [_root_.map_neg, _root_.map_ofNat]
  exact pow

theorem exists_i : ∃ i : 𝓞 N, i^2 = -1 := by
  have s : ((X : N[X]) ^2 + C 1).Splits := by
    apply (SplittingField.splits auxPoly).of_dvd auxNe
    unfold auxPoly
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one]
    exact dvd_mul_left (X^2 + 1) _
  obtain ⟨p,h⟩ := s.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide)]; norm_num)
  have pow : p^2 = -1 := by simpa only [eval_add, eval_pow, eval_X, eval_C, add_eq_zero_iff_eq_neg] using h
  have hp : IsIntegral ℤ p := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [pow]; exact isIntegral_one.neg)
  refine ⟨⟨p,hp⟩,RingOfIntegers.ext ?_⟩
  change p^2 = (algebraMap (𝓞 N) N) (-1)
  rw [_root_.map_neg, _root_.map_one]
  exact pow

/-- The permutation action on the roots is faithful, and 13 < 23. -/
theorem tame : ¬ 23 ∣ Nat.card (Gal(N/ℚ)) := by
  have hs : Fact ((auxPoly.map (algebraMap ℚ N)).Splits) := ⟨SplittingField.splits auxPoly⟩
  have hd := Subgroup.card_dvd_of_injective (Gal.galActionHom auxPoly N)
    (Gal.galActionHom_injective auxPoly N)
  rw [Nat.card_perm, Nat.card_coe_set_eq] at hd
  have h := ncard_rootSet_le auxPoly N
  rw [auxDegree] at h
  intro bad
  have t := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 23)).mp (bad.trans hd)
  omega


end M23Audit.Hurwitz
