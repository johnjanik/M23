import M23.Wewers.Effective
import Mathlib.RingTheory.Localization.BaseChange

/-!
The identity cover over a regular nonunit gives a control for the affine
patching hypotheses. The specialization to the prime 23 has nonzero rings
on both charts and the overlap.
-/

set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine.IdentityChart
open AdicCompletion IsLocalization
open scoped TensorProduct
variable {R : Type} [CommRing R] (t : R)

abbrev U := Localization.Away t
abbrev W := Hat t ⊗[R] U t
abbrev j := Algebra.ofId (Hat t) (W t)

theorem complete : IsAdicComplete (Ideal.span {inc t t}) (Hat t) := by
  have h := (IsAdicComplete.map_algebraMap_iff (S := Hat t) (Ideal.span {t}) (Hat t)).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton t))
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

theorem away : Away (algebraMap (Hat t) (Hat t) (inc t t)) (W t) := by
  change Away (inc t t) (W t)
  infer_instance

/-- Gluing the identity charts returns the original base, with both
restrictions fixed. This tests the uniqueness theorem on actual maps. -/
theorem identity [IsNoetherianRing R] (ht : IsLeftRegular t) :
    ∃! e : R ≃ₐ[R] Glued t (j t),
      (Pairs.left (openMap t (U t)) ((j t).restrictScalars R)).comp e.toAlgHom =
        Algebra.ofId R (U t) ∧
      (Pairs.right (openMap t (U t)) ((j t).restrictScalars R)).comp e.toAlgHom =
        Algebra.ofId R (Hat t) := by
  refine Pairs.unique _ _ t (Away.algebraMap_isUnit t)
    (inject (U := W t) (inc t t) (regular t ht)) _ _ ?_ ht
    AlgEquiv.refl (fun _ => rfl) AlgEquiv.refl (fun _ => rfl)
  intro r
  exact ((openMap t (U t)).commutes r).trans (((j t).restrictScalars R).commutes r).symm

local notation "B" => Glued t (j t)
local notation "IB" => Ideal.span {algebraMap R B t}
local notation "IC" => Ideal.span {inc t t}

/-- Nontriviality on the two charts, their overlap and every positive
thickening rules out empty fibres hiding a vacuous comparison. -/
structure Control : Prop where
  patch : Effective t (j t)
  projective : Module.Projective R B
  source : Nontrivial B
  opened : Nontrivial (U t)
  formal : Nontrivial (Hat t)
  overlap : Nontrivial (W t)
  fibres : ∀ n : ℕ, 0 < n → Nontrivial (B ⧸ IB ^ n) ∧ Nontrivial (Hat t ⧸ IC ^ n)

theorem controls [IsNoetherianRing R] [Nontrivial R] (ht : IsLeftRegular t) (hu : ¬ IsUnit t) :
    Control t := by
  have hc := complete t
  have ha := away t
  have h := effective t (U t) (j t) (fun _ => rfl) (regular t ht)
  have hf (n : ℕ) (hn : 0 < n) : Nontrivial (Hat t ⧸ IC ^ n) := by
    rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    intro hd
    apply hu
    rw [isUnit_iff_dvd_one]
    apply dvd_trans (dvd_pow_self _ hn.ne')
    apply descend t n
    rwa [map_one]
  have hn : Nontrivial (Hat t) := by
    have := hf 1 Nat.one_pos
    exact (Ideal.Quotient.mk_surjective (I := IC ^ 1)).nontrivial
  obtain ⟨e,_⟩ := (identity t ht).exists
  refine ⟨h, h.projective (U t), e.injective.nontrivial, (inject (U := U t) t ht).nontrivial,
    hn, (inject (U := W t) (inc t t) (regular t ht)).nontrivial, ?_⟩
  intro n hn
  have := hf n hn
  obtain ⟨d,_⟩ := h.thickening n
  exact ⟨d.symm.injective.nontrivial, hf n hn⟩

theorem controls23 : Control (23 : ℤ) :=
  controls (23 : ℤ) (fun _ _ h => mul_left_cancel₀ (by decide : (23 : ℤ) ≠ 0) h)
    (by rw [Int.isUnit_iff]; decide)

end Mathieu.LocalTails.Affine.IdentityChart
