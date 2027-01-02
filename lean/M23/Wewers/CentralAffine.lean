import M23.Wewers.CentralModel
import M23.Wewers.Auxiliary

/-!
Finite free central model on the v-line. Use Z = B Y to make the
Kummer equation monic even where B vanishes. On B invertible we
recover the marked equation exactly. No normality at B = 0 is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial AdjoinRoot Auxiliary

variable {R : Type} [CommRing R] (v η ζ : R) (j : Position)

abbrev orbitValue (d : ℕ) (c : R) : Cyclic v :=
  eval₂ (of (cyclicPoly v)) (x₀ v) (factors d η c)

abbrev topFactor (v η : R) (j : Position) := orbitValue v η (11-jump j) 1
abbrev bottomFactor := orbitValue v η (11-jump j) (ζ^exponent (flip j))

abbrev monicEquation : (Cyclic v)[X] :=
  X^23 - C (topFactor v η j * bottomFactor v η ζ j ^ 22)

abbrev AffineCover := AdjoinRoot (monicEquation v η ζ j)
abbrev embedA := of (monicEquation v η ζ j)
abbrev Z := AdjoinRoot.root (monicEquation v η ζ j)

theorem monic_equation : (monicEquation v η ζ j).Monic :=
  monic_X_pow_sub_C _ (by decide)

theorem affine_equation :
    Z v η ζ j ^ 23 = embedA v η ζ j (topFactor v η j * bottomFactor v η ζ j ^ 22) := by
  have h := AdjoinRoot.eval₂_root (monicEquation v η ζ j)
  simp only [monicEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

/-- Every point off the second marked orbit has an invertible denominator. -/
theorem unit_orbit (d : ℕ) (c : R) (hη : η^11 = 1) (hc : IsUnit (v-c^11)) :
    IsUnit (orbitValue v η d c) := by
  rw [orbitValue, eval₂_eq_eval_map, factors_map, factors, eval_prod]
  apply Finset.prod_induction _ IsUnit (fun _ _ a b => a.mul b) isUnit_one
  intro l _
  rw [eval_pow,eval_sub,eval_X,eval_C]
  apply IsUnit.pow
  apply isUnit_of_dvd_unit (sub_dvd_pow_sub_pow _ _ 11)
  rw [cyclic_eq,mul_pow,← pow_mul,Nat.mul_comm (index l),pow_mul,
    ← map_pow,← map_pow _ η,hη,map_one,one_pow,mul_one,← map_sub]
  exact hc.map _

abbrev coordinate : R[X] →+* AffineCover v η ζ j :=
  (embedA v η ζ j).comp (eval₂RingHom (of (cyclicPoly v)) (x₀ v))

/-- The second coordinate divided by B recovers the original integral
equation over the open complement of the second mark. -/
theorem recover_equation (hη : η^11 = 1)
    (hr : IsUnit (v-(ζ^exponent (flip j))^11)) :
    ∃ y : AffineCover v η ζ j,
      embedA v η ζ j (bottomFactor v η ζ j) * y = Z v η ζ j ∧
      eval₂ (coordinate v η ζ j) y (integralEquation η ζ j) = 0 := by
  let f := embedA v η ζ j
  let B := bottomFactor v η ζ j
  have hu : IsUnit (f B) := (unit_orbit v η _ _ hη hr).map f
  obtain ⟨y,hy⟩ := (hu.dvd : f B ∣ Z v η ζ j)
  refine ⟨y,hy.symm,?_⟩
  rw [integralEquation,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_C,sub_eq_zero]
  change f B * y^23 = f (topFactor v η j)
  have e : Z v η ζ j ^ 23 = f (topFactor v η j * B ^ 22) := affine_equation v η ζ j
  rw [hy,mul_pow,map_mul,map_pow,pow_succ (f B) 22, mul_assoc,mul_comm _ (f B ^ 22)] at e
  exact (hu.pow 22).mul_left_cancel e

variable [Nontrivial R]

theorem affine_degree :
    Module.Finite R (AffineCover v η ζ j) ∧ Module.Free R (AffineCover v η ζ j) ∧
      Module.finrank R (AffineCover v η ζ j) = 253 := by
  have := (cyclic_monic v).finite_adjoinRoot
  have := (cyclic_monic v).free_adjoinRoot
  have := (monic_equation v η ζ j).finite_adjoinRoot
  have := (monic_equation v η ζ j).free_adjoinRoot
  refine ⟨Module.Finite.trans (Cyclic v) _,Module.Free.trans (S := Cyclic v),?_⟩
  rw [← Module.finrank_mul_finrank R (Cyclic v) (AffineCover v η ζ j),
    (powerBasis' (cyclic_monic v)).finrank,(powerBasis' (monic_equation v η ζ j)).finrank]
  change (cyclicPoly v).natDegree * (monicEquation v η ζ j).natDegree = 253
  rw [cyclic_degree,monicEquation,natDegree_X_pow_sub_C]

theorem affine_line (η ζ : R) (j : Position) :
    Module.Finite R[X] (AffineCover X (C η) (C ζ) j) ∧
    Module.Free R[X] (AffineCover X (C η) (C ζ) j) ∧
    Module.finrank R[X] (AffineCover X (C η) (C ζ) j) = 253 :=
  affine_degree _ _ _ _

omit [Nontrivial R] in
/-- The two Kummer stages are étale off the marked orbits and the
cyclic branch, when both group orders are invertible. -/
theorem affine_etale (hη : η^11 = 1) (h11 : IsUnit (11 : R)) (h23 : IsUnit (23 : R))
    (hv : IsUnit v) (ha : IsUnit (v-1)) (hb : IsUnit (v-(ζ^exponent (flip j))^11)) :
    Algebra.Etale R (AffineCover v η ζ j) := by
  have hc : Algebra.Etale R (Cyclic v) := by
    apply etale_of_derivative _ (cyclic_monic v)
    rw [cyclicPoly,derivative_sub,derivative_X_pow,derivative_C,sub_zero,
      map_mul,map_pow,aeval_C,aeval_X]
    have hu : IsUnit (x₀ v) := by
      apply isUnit_of_dvd_unit (dvd_pow_self _ (by decide : (11:ℕ) ≠ 0))
      rw [cyclic_eq]; exact hv.map _
    apply IsUnit.mul _ (hu.pow _)
    simpa using h11.map (of (cyclicPoly v))
  have hz : IsUnit (Z v η ζ j) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ (by decide : (23:ℕ) ≠ 0))
    rw [affine_equation]
    apply IsUnit.map
    exact (unit_orbit v η _ 1 hη (by simpa using ha)).mul
      ((unit_orbit v η _ _ hη hb).pow 22)
  have hk : Algebra.Etale (Cyclic v) (AffineCover v η ζ j) := by
    apply etale_of_derivative _ (monic_equation v η ζ j)
    rw [monicEquation,derivative_sub,derivative_X_pow,derivative_C,sub_zero,
      map_mul (aeval _),map_pow (aeval _),aeval_C,aeval_X]
    apply IsUnit.mul _ (hz.pow _)
    simpa only [map_ofNat,Nat.cast_ofNat] using (h23.map (of (cyclicPoly v))).map (embedA v η ζ j)
  exact Algebra.Etale.comp R (Cyclic v) _

end Mathieu.LocalTails.Central
