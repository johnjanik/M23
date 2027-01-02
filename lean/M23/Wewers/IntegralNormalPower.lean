import M23.Wewers.IntegralNode
import M23.Wewers.IntegralNormalQuadratic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Ideal

/-! Write the node as a quadratic algebra over the parameter u+v.
The discriminant has derivative twice this parameter and nonzero
constant term, hence no nonunit square factor. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode

section
open QuadraticAlgebra Polynomial

def quadratic_equiv {A : Type} [CommRing A] (c z : A) :
    QuadraticAlgebra A (-c) z ≃ₐ[A] AdjoinRoot (X^2 - (C z * X - C c)) := by
  let p := X^2 - (C z * X - C c)
  let u := AdjoinRoot.root p
  have hu : u*u = (-c) • (1 : AdjoinRoot p) + z • u := by
    have h : eval₂ (AdjoinRoot.of p) u (X^2 - (C z * X - C c)) = 0 :=
      AdjoinRoot.eval₂_root p
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_sub,eval₂_mul,eval₂_X,eval₂_C,eval₂_C] at h
    rw [Algebra.smul_def,Algebra.smul_def,map_neg,AdjoinRoot.algebraMap_eq]
    linear_combination h
  let f : QuadraticAlgebra A (-c) z →ₐ[A] AdjoinRoot p :=
    QuadraticAlgebra.lift ⟨u,hu⟩
  let g : AdjoinRoot p →ₐ[A] QuadraticAlgebra A (-c) z :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ..) ω (by
      unfold p
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_sub,eval₂_mul,eval₂_X,eval₂_C,eval₂_C,
        AlgHom.coe_toRingHom,Algebra.ofId_apply,Algebra.ofId_apply,sq,omega_mul_omega_eq_algebraMap,
        map_neg]
      ring)
  have hf : f ω = u := by simp [f,QuadraticAlgebra.lift]
  have hg : g u = ω := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom f g (AdjoinRoot.algHom_ext ?_) (QuadraticAlgebra.algHom_ext ?_)
  · change f (g u) = u
    rw [hg,hf]
  · change g (f ω) = ω
    rw [hf,hg]

end

open PowerSeries

variable {R : Type} [CommRing R] [IsDomain R]

private theorem squarefree_shift {a : R} (ha : a ≠ 0) (h2 : IsUnit (2 : R)) :
    Squarefree ((X : R⟦X⟧)^2 + C a) := by
  intro f hf
  have hx : f ∣ X := by
    apply (h2.map (C : R →+* R⟦X⟧)).dvd_mul_left.mp
    obtain ⟨q,hq⟩ := hf
    have h := congrArg derivative hq
    rw [map_add,derivative_X_sq,derivative_C,add_zero,Derivation.leibniz,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
    exact ⟨f * derivative q + q * (derivative f + derivative f),by rw [h];ring⟩
  rcases irreducible_X.dvd_iff.mp hx with h|h
  · exact h
  · have he := X_dvd_iff.mp (h.dvd.trans ((dvd_mul_right f f).trans hf))
    exact (ha (by simpa using he)).elim

theorem power_normal [IsPrincipalIdealRing R] (c : R) (hc : ¬ IsUnit c) (hc0 : c ≠ 0)
    (h2 : IsUnit (2 : R)) :
    IsDomain (AdjoinRoot ((relation c).map Polynomial.coeToPowerSeries.ringHom)) ∧
    IsIntegrallyClosed (AdjoinRoot ((relation c).map Polynomial.coeToPowerSeries.ringHom)) := by
  have h4 : IsUnit (4 : R) := by convert h2.mul h2 using 1; ring
  have ha : 4 * (-c) ≠ 0 := mul_ne_zero h4.ne_zero (neg_ne_zero.mpr hc0)
  have hb : ¬ IsUnit (4 * (-c)) := fun h ↦ hc (by simpa using (isUnit_of_mul_isUnit_right h))
  have hd : Squarefree ((X : R⟦X⟧)^2 + 4*(-C c)) := by
    simpa only [map_mul,map_ofNat,map_neg] using squarefree_shift ha h2
  have h0 : (X : R⟦X⟧)^2 + 4*(-C c) ≠ 0 := by
    intro h
    exact ha (by simpa [map_ofNat] using congrArg constantCoeff h)
  have hu : ¬IsUnit ((X : R⟦X⟧)^2 + 4*(-C c)) := by
    intro h
    exact hb (by simpa [map_ofNat] using h.map constantCoeff)
  obtain ⟨hD,hN⟩ := quadratic_normal hd h0 hu
  let e := quadratic_equiv (C c) X
  have hp : (relation c).map Polynomial.coeToPowerSeries.ringHom =
      Polynomial.X^2 - (Polynomial.C X * Polynomial.X - Polynomial.C (C c)) := by
    simp only [relation,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X,Polynomial.coe_C]
  rw [hp]
  exact ⟨e.symm.injective.isDomain _,IsIntegrallyClosed.of_equiv e.toRingEquiv⟩

end Mathieu.LocalTails.IntegralNode
