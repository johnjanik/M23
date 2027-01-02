import M23.Wewers.Density
import M23.Wewers.Finite
import M23.Wewers.Flat
import M23.Wewers.TensorRecovery
import M23.Wewers.Unique

/-!
Effective affine patching of a finite source. We work with the ordinary
localization of a completed ring at a single divisor. The statements keep
track of the restriction maps, including those on every thickening.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine
open IsLocalization TensorProduct
variable {R : Type} [CommRing R] (t : R)
  {A C : Type} [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
  [Algebra (Hat t) C] [IsScalarTower R (Hat t) C]
  (j : C →ₐ[Hat t] (Hat t ⊗[R] A))

local notation "B" => Glued t j
local notation "p" => Pairs.left (openMap t A) (j.restrictScalars R)
local notation "q" => Pairs.right (openMap t A) (j.restrictScalars R)
local notation "IB" => Ideal.span {algebraMap R B t}
local notation "IC" => Ideal.span {algebraMap R C t}

/-- The source is constructed, and its two restrictions have specified
identifications with the input algebras. -/
structure Effective : Prop where
  finite : Module.Finite R B
  regular : IsLeftRegular (algebraMap R B t)
  opened : ∃ e : Localization.Away (algebraMap R B t) ≃ₐ[R] A,
    ∀ b, e (algebraMap B _ b) = p b
  thickening : ∀ n : ℕ, ∃ e : (B ⧸ IB ^ n) ≃ₐ[R] (C ⧸ IC ^ n),
    ∀ b, e (Ideal.Quotient.mk (IB ^ n) b) = Ideal.Quotient.mk (IC ^ n) (q b)
  completed : ∃ e : Hat (algebraMap R B t) ≃ₐ[R] C,
    ∀ b, e (algebraMap B _ b) = q b
  baseChange : ∃ e : (Hat t ⊗[R] B) ≃ₐ[Hat t] C,
    ∀ (a : Hat t) (b : B), e (a ⊗ₜ[R] b) = algebraMap (Hat t) C a * q b

set_option maxHeartbeats 600000 in
/-- The only overlap condition is that j exhibits the tensor product as
the localization of C. No density, finiteness of the result or recovery
isomorphisms are assumed. -/
theorem effective [IsNoetherianRing R] (U : Type) [CommRing U] [Algebra R U] [Away t U]
    [Algebra U A] [IsScalarTower R U A] [Module.Finite U A] [Module.Finite (Hat t) C]
    [IsAdicComplete IC C] (j : C →ₐ[Hat t] (Hat t ⊗[R] A))
    [Algebra C (Hat t ⊗[R] A)] [Away (algebraMap (Hat t) C (inc t t)) (Hat t ⊗[R] A)]
    (hj : ∀ c, algebraMap C (Hat t ⊗[R] A) c = j c)
    (hc : IsLeftRegular (algebraMap R C t)) : Effective t j := by
  have hu : IsUnit (algebraMap R A t) := by
    rw [IsScalarTower.algebraMap_apply R U A]
    exact (Away.algebraMap_isUnit (S := U) t).map (algebraMap U A)
  have hg : Function.Injective j := by
    intro x y h
    rw [IsScalarTower.algebraMap_apply R (Hat t) C] at hc
    apply inject (U := Hat t ⊗[R] A) (algebraMap (Hat t) C (inc t t)) hc
    rwa [hj, hj]
  have clear (w : Hat t ⊗[R] A) : ∃ n : ℕ, ∃ c,
      w * algebraMap R (Hat t ⊗[R] A) t ^ n = j c := by
    obtain ⟨n,c,h⟩ := Away.surj (algebraMap (Hat t) C (inc t t)) w
    refine ⟨n,c,?_⟩
    rw [hj, hj, j.commutes] at h
    rw [IsScalarTower.algebraMap_apply R (Hat t) (Hat t ⊗[R] A)]
    exact h
  have dense (n : ℕ) (c : C) : ∃ a d, j c =
      openMap t A a + algebraMap R (Hat t ⊗[R] A) t ^ n * j d := by
    obtain ⟨a,d,h⟩ := dense_open t j hj n c
    refine ⟨a,d,?_⟩
    rw [Algebra.smul_def, map_pow] at h
    rw [IsScalarTower.algebraMap_apply R (Hat t) (Hat t ⊗[R] A)]
    exact h
  have fin := finite_pairs t U j hg
  let proj := Pairs.right (openMap t A) (j.restrictScalars R)
  have surj := Pairs.approximate (openMap t A) (j.restrictScalars R) t dense
  have div := Pairs.reflect (openMap t A) (j.restrictScalars R) t hu
  refine ⟨fin, ?_, Pairs.open_equiv (openMap t A) (j.restrictScalars R) t hu hg clear,
    fun n => recover_thickening t proj n (surj n) (div n),
    recover_completion t proj surj div, recover_tensor t proj surj div⟩
  intro x y h
  apply Pairs.left_injective (openMap t A) (j.restrictScalars R) hg
  apply hu.mul_left_cancel
  simpa only [map_mul, AlgHom.commutes] using
    congrArg (Pairs.left (openMap t A) (j.restrictScalars R)) h

/-- Flat local algebras give a finite projective source. -/
theorem Effective.projective [IsNoetherianRing R] {t : R}
    {A C : Type} [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    [Algebra (Hat t) C] [IsScalarTower R (Hat t) C]
    {j : C →ₐ[Hat t] (Hat t ⊗[R] A)} (h : Effective t j)
    (U : Type) [CommRing U] [Algebra R U] [Away t U]
    [Algebra U A] [IsScalarTower R U A] [Module.Flat U A] [Module.Flat (Hat t) C] :
    Module.Projective R (Glued t j) := by
  have := h.finite
  have : Module.Flat R U := IsLocalization.flat U (Submonoid.powers t)
  have := Module.Flat.trans R U A
  obtain ⟨e,_⟩ := h.opened
  obtain ⟨d,_⟩ := h.baseChange
  exact projective_of_pieces t e d

end Mathieu.LocalTails.Affine
