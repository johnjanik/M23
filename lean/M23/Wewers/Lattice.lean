import M23.AffinePatch
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
A lattice membership test for affine gluing. The open piece controls the
quotient up to t-power torsion. On that torsion the completion detects zero,
even if the ambient module is neither finite nor adically separated.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine
open TensorProduct
open AdicCompletion (ofTensorProduct ofTensorProduct_tmul eval eval_of)

variable {R : Type} [CommRing R] [IsNoetherianRing R] (t : R)
    {M : Type} [AddCommGroup M] [Module R M]

/-- Restrict to the cyclic submodule before evaluating the completion. -/
theorem torsion_detected (x : M) (n : ℕ) (hn : t^n • x = 0)
    (hs : (1 ⊗ₜ[R] x : Hat t ⊗[R] M) = 0) : x = 0 := by
  let U := Submodule.span R ({x} : Set M)
  let y : U := ⟨x, Submodule.mem_span_singleton_self x⟩
  have h : (1 ⊗ₜ[R] y : Hat t ⊗[R] U) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap U.subtype U.subtype_injective
    rw [LinearMap.lTensor_tmul, map_zero]
    exact hs
  have h' := congrArg (ofTensorProduct (Ideal.span {t}) U) h
  rw [ofTensorProduct_tmul, one_smul, map_zero] at h'
  have he := congrArg (eval (Ideal.span {t}) U n) h'
  rw [eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at he
  obtain ⟨z, _, hz⟩ := he
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp z.property
  have eq : t^n • (z : M) = x := congrArg U.subtype hz
  rw [← eq, ← hr, smul_comm, hn, smul_zero]

/-- Membership in L can be checked on the punctured open and after
extension of scalars to the completion. No flatness of M is needed. -/
theorem descend_span (L : Submodule R M) (x : M) (hn : ∃ n : ℕ, t^n • x ∈ L)
    (hs : (1 ⊗ₜ[R] x : Hat t ⊗[R] M) ∈ Submodule.span (Hat t)
      ((fun y : M => (1 ⊗ₜ[R] y : Hat t ⊗[R] M)) '' (L : Set M))) : x ∈ L := by
  obtain ⟨n, hn⟩ := hn
  have bound : Submodule.span (Hat t)
      ((fun y : M => (1 ⊗ₜ[R] y : Hat t ⊗[R] M)) '' (L : Set M)) ≤
      LinearMap.ker (L.mkQ.baseChange (Hat t)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    have z : L.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.baseChange_tmul, z, tmul_zero]
  have z := LinearMap.mem_ker.mp (bound hs)
  rw [LinearMap.baseChange_tmul] at z
  have nt : t^n • L.mkQ x = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hn
  exact (Submodule.Quotient.mk_eq_zero L).mp (torsion_detected t _ n nt z)

end Mathieu.LocalTails.Affine
