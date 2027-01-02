import M23.AffinePatch
import Mathlib.RingTheory.LocalRing.Pullback

/-!
The ring of compatible pairs on an affine chart. Its first projection
recovers the given open cover after localization. The second detects
divisibility by every power of the cutting parameter.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine
open IsLocalization

variable {R A C W : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing W]
  [Algebra R A] [Algebra R C] [Algebra R W]

abbrev Pairs (f : A →ₐ[R] W) (g : C →ₐ[R] W) := ↥(f.pullback g)

namespace Pairs
variable (f : A →ₐ[R] W) (g : C →ₐ[R] W)

abbrev left : Pairs f g →ₐ[R] A := f.pullbackFst g
abbrev right : Pairs f g →ₐ[R] C := f.pullbackSnd g

theorem match_on_overlap (b : Pairs f g) : f (left f g b) = g (right f g b) := b.property

theorem ext {b c : Pairs f g} (hl : left f g b = left f g c)
    (hr : right f g b = right f g c) : b = c :=
  Subtype.ext (Prod.ext hl hr)

theorem left_injective (hg : Function.Injective g) : Function.Injective (left f g) := by
  intro x y h
  apply ext f g h
  apply hg
  rw [← match_on_overlap, ← match_on_overlap, h]

/-- A compatible pair of morphisms determines exactly one map into the glued ring. -/
theorem lift {D : Type} [CommRing D] [Algebra R D] (u : D →ₐ[R] A) (v : D →ₐ[R] C)
    (huv : ∀ d, f (u d) = g (v d)) :
    ∃! F : D →ₐ[R] Pairs f g, (left f g).comp F = u ∧ (right f g).comp F = v := by
  let F := (u.prod v).codRestrict (f.pullback g) (fun d => huv d)
  refine ⟨F,⟨rfl,rfl⟩,?_⟩
  intro F' h
  exact AlgHom.ext fun d => ext f g (AlgHom.congr_fun h.1 d) (AlgHom.congr_fun h.2 d)

variable (t : R)

/-- Clearing denominators on the completed piece gives the localization
description, with the actual projection as structure map. -/
theorem away (hu : IsUnit (algebraMap R A t)) (hg : Function.Injective g)
    (clear : ∀ w : W, ∃ n : ℕ, ∃ c, w * algebraMap R W t ^ n = g c) :
    letI := (left f g).toRingHom.toAlgebra
    Away (algebraMap R (Pairs f g) t) A := by
  let := (left f g).toRingHom.toAlgebra
  have h : algebraMap (Pairs f g) A (algebraMap R (Pairs f g) t) = algebraMap R A t :=
    (left f g).commutes t
  refine Away.mk _ (h.symm ▸ hu) ?_ ?_
  · intro a
    obtain ⟨n,c,e⟩ := clear (f a)
    have eq : f (a * algebraMap R A t ^ n) = g c := by rw [map_mul,map_pow,f.commutes,e]
    refine ⟨n,⟨(a * algebraMap R A t ^ n,c),eq⟩,?_⟩
    rw [h]; rfl
  · intro b c hbc
    exact ⟨0,by rw [left_injective f g hg hbc]⟩

/-- An isomorphism of R-algebras, with the restriction on elements specified. -/
theorem open_equiv (hu : IsUnit (algebraMap R A t)) (hg : Function.Injective g)
    (clear : ∀ w : W, ∃ n : ℕ, ∃ c, w * algebraMap R W t ^ n = g c) :
    ∃ e : Localization.Away (algebraMap R (Pairs f g) t) ≃ₐ[R] A,
      ∀ b, e (algebraMap (Pairs f g) _ b) = left f g b := by
  let := (left f g).toRingHom.toAlgebra
  have := away f g t hu hg clear
  have : IsScalarTower R (Pairs f g) A :=
    IsScalarTower.of_algebraMap_eq fun r => ((left f g).commutes r).symm
  let x := algebraMap R (Pairs f g) t
  let e := IsLocalization.algEquiv (Submonoid.powers x) (Localization.Away x) A
  exact ⟨e.restrictScalars R,fun b => e.commutes b⟩

theorem reflect (hu : IsUnit (algebraMap R A t)) (n : ℕ) (b : Pairs f g)
    (h : algebraMap R C t ^ n ∣ right f g b) :
    algebraMap R (Pairs f g) t ^ n ∣ b := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨a,ha⟩ := (show algebraMap R A t ^ n ∣ left f g b from (hu.pow n).dvd)
  have eq : f a = g c := by
    have hw : IsUnit (algebraMap R W t) := by rw [← f.commutes]; exact hu.map f
    apply (hw.pow n).mul_left_cancel
    have m := match_on_overlap f g b
    rwa [ha,hc,map_mul,map_mul,map_pow,map_pow,f.commutes,g.commutes] at m
  refine ⟨⟨(a,c),eq⟩,ext f g ?_ ?_⟩
  · rw [map_mul,map_pow,AlgHom.commutes]; exact ha
  · rw [map_mul,map_pow,AlgHom.commutes]; exact hc

/-- Density on the overlap gives surjectivity on every infinitesimal fibre. -/
theorem approximate
    (dense : ∀ n : ℕ, ∀ c, ∃ a d, g c = f a + algebraMap R W t ^ n * g d)
    (n : ℕ) (c : C) :
    ∃ b : Pairs f g, algebraMap R C t ^ n ∣ c - right f g b := by
  obtain ⟨a,d,hd⟩ := dense n c
  have eq : f a = g (c - algebraMap R C t ^ n * d) := by
    rw [map_sub,map_mul,map_pow,g.commutes,hd,add_sub_cancel_right]
  refine ⟨⟨(a,c - algebraMap R C t ^ n * d),eq⟩,d,?_⟩
  exact sub_sub_cancel c _

end Pairs
end Mathieu.LocalTails.Affine
