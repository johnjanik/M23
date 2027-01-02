import M23.Wewers.Lattice
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization

/-!
Flatness descends from the two restrictions of the patched algebra.
The two scalar extensions jointly detect the kernel of tensoring any
injective linear map. Finiteness is only needed for projectivity.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine
open TensorProduct

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

private theorem tensor_kernel_vanishes (S : Type) [CommRing S] [Algebra R S]
    [Module.Flat R (S ⊗[R] M)] {N P : Type} [AddCommGroup N] [AddCommGroup P]
    [Module R N] [Module R P] (f : N →ₗ[R] P) (hf : Function.Injective f)
    (x : M ⊗[R] N) (hx : f.lTensor M x = 0) :
    (1 ⊗ₜ[R] x : S ⊗[R] (M ⊗[R] N)) = 0 := by
  apply (TensorProduct.assoc R S M N).symm.injective
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := S ⊗[R] M) f hf
  simp only [LinearMap.lTensor_tensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul, hx, tmul_zero, map_zero]

variable [IsNoetherianRing R] (t : R)

/-- Joint detection works for arbitrary modules, without completeness
or finite generation of M. -/
theorem flat_of_base_changes [Module.Flat R (Localization.Away t ⊗[R] M)]
    [Module.Flat R (Hat t ⊗[R] M)] : Module.Flat R M := by
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro N P _ _ _ _ f hf
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have ho := tensor_kernel_vanishes (Localization.Away t) f hf x hx
  have hc := tensor_kernel_vanishes (Hat t) f hf x hx
  obtain ⟨⟨_,⟨n,rfl⟩⟩,hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers t)
    (TensorProduct.mk R (Localization.Away t) (M ⊗[R] N) 1) (m := x)).mp ho
  exact torsion_detected t x n hn hc

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    [Algebra (Hat t) C] [Module.Flat R A] [Module.Flat (Hat t) C]
    (e : Localization.Away (algebraMap R B t) ≃ₐ[R] A) (d : (Hat t ⊗[R] B) ≃ₐ[Hat t] C)
include e d

/-- Apply flat descent to the open and completed algebra identifications. -/
theorem flat_of_pieces : Module.Flat R B := by
  have : Module.Flat R (Localization.Away t ⊗[R] B) := by
    let p := IsLocalization.Away.tensorEquiv B t (Localization.Away t)
    exact Module.Flat.of_linearEquiv ((TensorProduct.comm R (Localization.Away t) B).trans
      (((p.restrictScalars R).trans e).toLinearEquiv))
  have : Module.Flat (Hat t) (Hat t ⊗[R] B) := Module.Flat.of_linearEquiv d.toLinearEquiv
  have := Module.Flat.trans R (Hat t) (Hat t ⊗[R] B)
  exact flat_of_base_changes t

/-- Finite patched algebras with flat restrictions are projective over R. -/
theorem projective_of_pieces [Module.Finite R B] : Module.Projective R B := by
  have := flat_of_pieces t e d
  have := Module.finitePresentation_of_finite R B
  exact Module.Flat.projective_of_finitePresentation

end Mathieu.LocalTails.Affine
