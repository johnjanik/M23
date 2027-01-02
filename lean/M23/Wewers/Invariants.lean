import M23.Wewers.Action
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
Descent of the invariant ring along affine patching. On a fixed pair,
clear the denominator of its open scalar. The resulting equality on the
formal chart forces divisibility of its numerator in the base ring.
This argument works even when the group order is not invertible.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine.Pairs
open IsLocalization

variable {R A C W : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
    [Algebra R A] [Algebra R C] [Algebra R W] {G : Type*} [Group G]
    (f : A →ₐ[R] W) (g : C →ₐ[R] W)
    (α : G →* (A ≃ₐ[R] A)) (γ : G →* (C ≃ₐ[R] C))
    (agree : ∀ s a c, f a = g c → f (α s a) = g (γ s c))
    (t : R) (U : Type) [CommRing U] [Algebra R U] [Away t U]
    [Algebra U A] [IsScalarTower R U A]

/-- If the local invariant rings are the two base charts, every invariant
section of the glued algebra is the image of exactly one base element. -/
theorem invariants [Algebra (Hat t) C] [IsScalarTower R (Hat t) C]
    (ht : IsLeftRegular t) (hg : Function.Injective g)
    (open_fixed : ∀ a, (∀ s, α s a = a) → ∃! x : U, algebraMap U A x = a)
    (formal_fixed : ∀ c, (∀ s, γ s c = c) → ∃! y : Hat t, algebraMap (Hat t) C y = c)
    (b : Pairs f g) :
    (∀ s, action f g α γ agree s b = b) ↔ ∃! r : R, algebraMap R (Pairs f g) r = b := by
  constructor
  · intro fixed
    obtain ⟨x,hx,ux⟩ := open_fixed (left f g b)
      (fun s => by rw [← left_action f g α γ agree, fixed])
    obtain ⟨y,hy,_⟩ := formal_fixed (right f g b)
      (fun s => by rw [← right_action f g α γ agree, fixed])
    obtain ⟨n,r,hr⟩ := Away.surj t x
    have hA : left f g b * algebraMap R A t ^ n = algebraMap R A r := by
      have h := congrArg (algebraMap U A) hr
      rwa [map_mul, map_pow, hx, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply] at h
    have hC : right f g b * algebraMap R C t ^ n = algebraMap R C r := by
      apply hg
      rw [map_mul, map_pow, g.commutes, g.commutes, ← match_on_overlap]
      simpa only [map_mul, map_pow, f.commutes] using congrArg f hA
    have hdiv : t ^ n ∣ r := by
      apply descend t n
      obtain ⟨z,_,uz⟩ := formal_fixed (algebraMap R C r) fun s => (γ s).commutes r
      refine ⟨y,(uz _ (IsScalarTower.algebraMap_apply R (Hat t) C r).symm).trans
        (uz _ ?_).symm⟩
      dsimp only [inc]
      rw [map_mul, map_pow, hy, ← IsScalarTower.algebraMap_apply, mul_comm, hC]
    obtain ⟨q,hq⟩ := hdiv
    have eq : algebraMap R U q = x := by
      apply ((Away.algebraMap_isUnit (S := U) t).pow n).mul_right_cancel
      rw [hr, hq, map_mul, map_pow, mul_comm]
    refine ⟨q,left_injective f g hg ?_,?_⟩
    · rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R U A, eq, hx]
    · intro a ha
      apply inject (U := U) t ht
      rw [eq]
      apply ux
      rw [← IsScalarTower.algebraMap_apply, ← (left f g).commutes, ha]
  · rintro ⟨r,rfl,_⟩ s
    exact (action f g α γ agree s).commutes r

/-- A finite flat patch is faithfully flat if the open cover is injective
on base scalars and the cutting parameter is regular. Nakayama rules out
a proper ideal of the base generating the whole patched algebra. -/
theorem faithfullyFlat_of_open [Module.Finite R (Pairs f g)] [Module.Flat R (Pairs f g)]
    (ht : IsLeftRegular t) (hA : Function.Injective (algebraMap U A)) :
    Module.FaithfullyFlat R (Pairs f g) := by
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R _).mpr ⟨inferInstance, ?_⟩
  intro I hI htop
  obtain ⟨r,hr,h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule R (Pairs f g)) Module.Finite.fg_top htop.ge
  have hz := congrArg (left f g) (h 1 Submodule.mem_top)
  rw [Algebra.smul_def, mul_one, AlgHom.commutes, map_zero,
    IsScalarTower.algebraMap_apply R U A] at hz
  have z : r = 0 := by
    apply inject (U := U) t ht
    apply hA
    rw [hz, map_zero, map_zero]
  apply hI
  apply (Ideal.eq_top_iff_one I).mpr
  simpa only [z, zero_sub, neg_neg] using I.neg_mem hr

end Mathieu.LocalTails.Affine.Pairs
