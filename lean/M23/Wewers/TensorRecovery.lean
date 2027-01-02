import M23.Wewers.Recovery
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
For a finite algebra over a Noetherian base, the same divisibility tests
recover the formal chart by base change to the completed base ring.
-/

set_option autoImplicit false
namespace Mathieu.LocalTails.Affine
open AdicCompletion
open scoped TensorProduct
variable {R : Type} [CommRing R] (t : R)
variable {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
variable (f : B →ₐ[R] C)
local notation "Jt" => Ideal.span {(t : R)}
local notation "IC" => Ideal.span {algebraMap R C t}

private theorem mem_power_iff (n : ℕ) (x : B) :
    x ∈ (Jt ^ n • ⊤ : Submodule R B) ↔ (algebraMap R B t)^n ∣ x := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- A linear extension to the module completion is bijective as soon as
the original map surjects modulo the parameter and reflects all powers. -/
private theorem extension_bijective [IsNoetherianRing R] [IsAdicComplete IC C]
    (G : AdicCompletion Jt B →ₗ[R] C) (extend : ∀ b, G (of Jt B b) = f b)
    (surj : ∀ c : C, ∃ b : B, algebraMap R C t ∣ c - f b)
    (reflect : ∀ (n : ℕ) (b : B), (algebraMap R C t)^n ∣ f b → (algebraMap R B t)^n ∣ b) :
    Function.Bijective G := by
  have : IsAdicComplete Jt C := by
    apply (IsAdicComplete.map_algebraMap_iff (S := C) Jt C).mp
    rw [Ideal.map_span, Set.image_singleton]
    infer_instance
  have : IsAdicComplete Jt (AdicCompletion Jt B) :=
    AdicCompletion.isAdicComplete (Jt).fg_of_isNoetherianRing
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply AdicCompletion.ext
    intro n
    change eval Jt B n x = 0
    obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _ (eval Jt B n x)
    have h : of Jt B b - x ∈ (Jt ^ n • ⊤ : Submodule R (AdicCompletion Jt B)) := by
      rw [pow_smul_top_eq_ker_eval (Jt).fg_of_isNoetherianRing, LinearMap.mem_ker,
        map_sub, sub_eq_zero, eval_of]
      exact hb
    have h' : G (of Jt B b - x) ∈ (Jt ^ n • ⊤ : Submodule R C) := by
      have H : G (of Jt B b - x) ∈ Submodule.map G (Jt ^ n • ⊤) := Submodule.mem_map_of_mem h
      rw [Submodule.map_smul''] at H
      exact Submodule.smul_mono le_rfl le_top H
    rw [map_sub, hx, sub_zero, extend, mem_power_iff] at h'
    rw [← hb, Submodule.Quotient.mk_eq_zero, mem_power_iff]
    exact reflect n b h'
  · apply surjective_of_mkQ_comp_surjective (I := Jt)
    intro y
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b,hb⟩ := surj c
    refine ⟨of Jt B b, ?_⟩
    rw [LinearMap.comp_apply, extend, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq]
    simpa only [pow_one] using (mem_power_iff t 1 (c - f b)).mpr (by simpa only [pow_one] using hb)

/-- The canonical base-change map recovers the complete chart. -/
theorem recover_tensor [IsNoetherianRing R] [Module.Finite R B]
    [Algebra (Hat t) C] [IsScalarTower R (Hat t) C] [IsAdicComplete IC C]
    (surj : ∀ (n : ℕ) (c : C), ∃ b : B, (algebraMap R C t)^n ∣ c - f b)
    (reflect : ∀ (n : ℕ) (b : B), (algebraMap R C t)^n ∣ f b → (algebraMap R B t)^n ∣ b) :
    ∃ e : (Hat t ⊗[R] B) ≃ₐ[Hat t] C,
      ∀ (a : Hat t) (b : B), e (a ⊗ₜ[R] b) = algebraMap (Hat t) C a * f b := by
  let g := Algebra.TensorProduct.lift (Algebra.ofId (Hat t) C) f (fun _ _ => Commute.all _ _)
  let E := ofTensorProductEquivOfFiniteNoetherian Jt B
  have bij : Function.Bijective g := by
    apply (Function.Bijective.of_comp_iff g E.symm.bijective).mp
    let G := (g.toLinearMap.comp E.symm.toLinearMap).restrictScalars R
    apply extension_bijective t f G _ _ reflect
    · intro b
      have h : E.symm (of Jt B b) = (1 : Hat t) ⊗ₜ[R] b := by
        rw [LinearEquiv.symm_apply_eq]
        simp [E]
      change g (E.symm (of Jt B b)) = f b
      rw [h]
      simp [g]
    · simpa only [pow_one] using surj 1
  exact ⟨AlgEquiv.ofBijective g bij,
    fun a b => Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) a b⟩

end Mathieu.LocalTails.Affine
