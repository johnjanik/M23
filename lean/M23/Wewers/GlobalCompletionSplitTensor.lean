import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.LinearAlgebra.Vandermonde

/-! A finite split algebra via the evaluation matrix. Only a spanning
set of powers is needed, since the unit Vandermonde determinant also
proves independence after base change. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct
variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra A T]

theorem split_tensor {n : ℕ} (x : B)
    (span : ∀ y : B, ∃ c : Fin n → A, ∑ i, algebraMap A B (c i) * x^i.val = y)
    (f : Fin n → B →+* T) (hf : ∀ i a, f i (algebraMap A B a) = algebraMap A T a)
    (sep : ∀ i j, i ≠ j → IsUnit (f i x - f j x)) :
    ∃ e : B ⊗[A] T ≃+* (Fin n → T), ∀ b t i, e (b ⊗ₜ[A] t) i = f i b * t := by
  let h (i) : B →ₐ[A] T := { f i with commutes' := hf i }
  let p (i) := Algebra.TensorProduct.lift (h i) (AlgHom.id A T) (fun _ _ => .all _ _)
  let q : B ⊗[A] T →+* (Fin n → T) := RingHom.pi (fun i => (p i).toRingHom)
  have he (b t i) : q (b ⊗ₜ[A] t) i = f i b * t := by
    change p i (b ⊗ₜ[A] t) = f i b * t
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let L (c : Fin n → T) : B ⊗[A] T := ∑ i, (x^i.val) ⊗ₜ[A] c i
  have hs : Function.Surjective L := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b t =>
      obtain ⟨c,rfl⟩ := span b
      refine ⟨fun i => c i • t,?_⟩
      rw [sum_tmul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Algebra.smul_def,smul_tmul]
    | add _ _ h₁ h₂ =>
      obtain ⟨a,rfl⟩ := h₁
      obtain ⟨b,rfl⟩ := h₂
      exact ⟨a+b,by simp only [L,Pi.add_apply,tmul_add,Finset.sum_add_distrib]⟩
  let M := Matrix.vandermonde (fun i => f i x)
  have hv : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_vandermonde]
    exact IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj =>
      sep j i (Finset.mem_Ioi.mp hj).ne'
  have hq (c : Fin n → T) : q (L c) = M.mulVec c := by
    funext i
    simp only [L,map_sum,Finset.sum_apply,he,map_pow,M,Matrix.mulVec,dotProduct,
      Matrix.vandermonde_apply]
  refine ⟨RingEquiv.ofBijective q ⟨?_,?_⟩,he⟩
  · intro u v e
    obtain ⟨a,rfl⟩ := hs u
    obtain ⟨b,rfl⟩ := hs v
    change q (L a) = q (L b) at e
    rw [hq,hq] at e
    exact congrArg L (Matrix.mulVec_injective_of_isUnit hv e)
  · intro b
    obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hv b
    exact ⟨L a,(hq a).trans ha⟩

end Mathieu.LocalTails.Global
