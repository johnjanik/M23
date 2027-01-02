import M23.Wewers.Patch

/-!
Uniqueness of the affine algebra glued from fixed charts with a fixed overlap.
The isomorphism must commute with both restrictions. The generic proof only
needs denominator clearing on the open and divisibility reflection on the
formal chart.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine.Pairs
open IsLocalization

variable {R A C W D : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
    [CommRing D] [Algebra R A] [Algebra R C] [Algebra R W] [Algebra R D]
    (f : A →ₐ[R] W) (g : C →ₐ[R] W) (t : R)
    (hu : IsUnit (algebraMap R A t)) (hg : Function.Injective g)
    (u : D →ₐ[R] A) (v : D →ₐ[R] C) (huv : ∀ d, f (u d) = g (v d))
include hu hg huv

/-- Every compatible pair comes from D. Clear denominators on the open,
then divide in D using the formal chart. -/
theorem unique_of_reflect (inj : Function.Injective u)
    (clear : ∀ a : A, ∃ n : ℕ, ∃ d, a * algebraMap R A t ^ n = u d)
    (reflect : ∀ (n : ℕ) (d : D), algebraMap R C t ^ n ∣ v d → algebraMap R D t ^ n ∣ d) :
    ∃! e : D ≃ₐ[R] Pairs f g,
      (left f g).comp e.toAlgHom = u ∧ (right f g).comp e.toAlgHom = v := by
  obtain ⟨F,hF,hunique⟩ := lift f g u v huv
  have hl (d : D) : left f g (F d) = u d := AlgHom.congr_fun hF.1 d
  have hi : Function.Injective F := by
    intro x y h
    apply inj
    rw [← hl, ← hl, h]
  have hs : Function.Surjective F := by
    intro b
    obtain ⟨n,d,hd⟩ := clear (left f g b)
    have h : v d = algebraMap R C t ^ n * right f g b := by
      apply hg
      rw [← huv, ← hd, map_mul, map_pow, f.commutes, match_on_overlap,
        map_mul, map_pow, g.commutes, mul_comm]
    obtain ⟨a,ha⟩ := reflect n d ⟨_,h⟩
    refine ⟨a,left_injective f g hg ?_⟩
    rw [hl]
    apply (hu.pow n).mul_left_cancel
    rw [ha, map_mul, map_pow, u.commutes, mul_comm] at hd
    exact hd.symm
  refine ⟨AlgEquiv.ofBijective F ⟨hi,hs⟩,hF,?_⟩
  intro e he
  exact AlgEquiv.ext fun d => AlgHom.congr_fun (hunique e.toAlgHom he) d

/-- A second algebra with regular parameter and the same open, completion
and overlap maps is uniquely isomorphic to the ring of compatible pairs. -/
theorem unique (ht : IsLeftRegular (algebraMap R D t))
    (e : Localization.Away (algebraMap R D t) ≃ₐ[R] A)
    (he : ∀ d, e (algebraMap D _ d) = u d)
    (p : Hat (algebraMap R D t) ≃ₐ[R] C)
    (hp : ∀ d, p (algebraMap D _ d) = v d) :
    ∃! E : D ≃ₐ[R] Pairs f g,
      (left f g).comp E.toAlgHom = u ∧ (right f g).comp E.toAlgHom = v := by
  apply unique_of_reflect f g t hu hg u v huv
  · intro x y h
    apply inject (U := Localization.Away (algebraMap R D t)) _ ht
    apply e.injective
    rw [he, he, h]
  · intro a
    obtain ⟨n,d,hd⟩ := Away.surj (algebraMap R D t) (e.symm a)
    refine ⟨n,d,?_⟩
    have h := congrArg e hd
    rwa [map_mul, map_pow, e.apply_symm_apply, he, he, u.commutes] at h
  · intro n d hd
    apply descend (algebraMap R D t) n
    rw [← v.commutes, ← hp, ← hp] at hd
    simpa only [map_pow, AlgEquiv.symm_apply_apply] using map_dvd p.symm hd

end Mathieu.LocalTails.Affine.Pairs
