import M23.Wewers.IntegralCentralFibre
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The two normalized affine rings in the reduced central field are
k[z] and k[1/z]. The proof identifies the integral closures inside the
same rational function field on both charts. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

theorem power_affine_closure {k L : Type} [Field k] [Field L] [Algebra k L]
    {x : L} (hx : Transcendental k x) (hg : k⟮x⟯ = ⊤) {n : ℕ} (hn : 0 < n) :
    (integralClosure (Algebra.adjoin k {x^n}) L).restrictScalars k = Algebra.adjoin k {x} := by
  let A := Algebra.adjoin k {x^n}
  let B := Algebra.adjoin k {x}
  have incl : A ≤ B :=
    Algebra.adjoin_singleton_le (B.pow_mem (Algebra.self_mem_adjoin_singleton k x) n)
  have : IsIntegrallyClosed B :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k x hx).toRingEquiv
  have : IsFractionRing B L := by
    apply IsFractionRing.of_field
    intro y
    have hy : y ∈ k⟮x⟯ := by rw [hg]; trivial
    obtain ⟨r,hr,s,hs,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    exact ⟨⟨r,hr⟩,⟨s,hs⟩,e⟩
  apply le_antisymm
  · intro y hy
    have hi : IsIntegral B y :=
      RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion incl).toRingHom)
        (g := algebraMap B L) ((mem_integralClosure_iff A L).mp hy)
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact hz ▸ z.property
  · apply Algebra.adjoin_singleton_le
    apply (mem_integralClosure_iff A L).mpr
    apply IsIntegral.of_pow hn
    exact isIntegral_algebraMap (x := (⟨x^n,Algebra.self_mem_adjoin_singleton k (x^n)⟩ : A))

theorem reduced_affine_closure (k : Type) [Field k] :
    (integralClosure (Algebra.adjoin k {(RatFunc.X : RatFunc k)^253})
      (RatFunc k)).restrictScalars k = Algebra.adjoin k {RatFunc.X} ∧
    (integralClosure (Algebra.adjoin k {((RatFunc.X : RatFunc k)^253)⁻¹})
      (RatFunc k)).restrictScalars k = Algebra.adjoin k {RatFunc.X⁻¹} := by
  refine ⟨power_affine_closure RatFunc.transcendental_X RatFunc.adjoin_X (by decide),?_⟩
  rw [← inv_pow]
  apply power_affine_closure _ _ (by decide)
  · intro h
    exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  · apply top_unique
    rw [← RatFunc.adjoin_X,IntermediateField.adjoin_simple_le_iff]
    simpa using (k⟮(RatFunc.X : RatFunc k)⁻¹⟯).inv_mem
      (IntermediateField.mem_adjoin_simple_self k _)

def FinitePowerChart {k L : Type} [Field k] [Field L] [Algebra k L]
    (A : Subalgebra k L) (n : ℕ) : Prop :=
  Module.Finite A (integralClosure A L) ∧ Module.Free A (integralClosure A L) ∧
    Module.finrank A (integralClosure A L) = n

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem power_chart {k L : Type} [Field k] [Field L] [Algebra k L]
    {x : L} (hx : Transcendental k x) (hg : k⟮x⟯ = ⊤) {n : ℕ} (hn : 0 < n)
    (hdeg : Module.finrank k⟮x^n⟯ L = n) :
    FinitePowerChart (Algebra.adjoin k {x^n}) n := by
  let A := Algebra.adjoin k {x^n}
  let B := integralClosure A L
  have he : B.restrictScalars k = Algebra.adjoin k {x} := power_affine_closure hx hg hn
  have hxB : x ∈ B := by
    change x ∈ B.restrictScalars k
    rw [he]
    exact Algebra.self_mem_adjoin_singleton k x
  have hB : B = Algebra.adjoin A {x} := by
    refine le_antisymm ?_ (Algebra.adjoin_singleton_le hxB)
    intro y hy
    change y ∈ (Algebra.adjoin A {x}).restrictScalars k
    apply Algebra.adjoin_singleton_le (R := k) (S := (Algebra.adjoin A {x}).restrictScalars k)
      (Algebra.self_mem_adjoin_singleton A x)
    rw [← he]
    exact hy
  have : Module.Finite A B := by
    rw [hB]
    exact Algebra.finite_adjoin_simple_of_isIntegral ((mem_integralClosure_iff A L).mp hxB)
  have : IsPrincipalIdealRing A := by
    let e := Polynomial.algEquivOfTranscendental k (x^n) (hx.pow hn)
    exact IsPrincipalIdealRing.of_surjective e e.surjective
  have : IsFractionRing B L := by
    apply IsFractionRing.of_field
    intro y
    have hy : y ∈ k⟮x⟯ := by rw [hg]; trivial
    obtain ⟨r,hr,s,hs,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    rw [← he] at hr hs
    exact ⟨⟨r,hr⟩,⟨s,hs⟩,e⟩
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := L) fun _ ↦ rfl
  have : IsScalarTower A k⟮x^n⟯ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨inferInstanceAs (Module.Finite A B),inferInstanceAs (Module.Free A B),
    (IsFractionRing.finrank_eq A k⟮x^n⟯ B L).symm.trans hdeg⟩

private theorem inverse_parameter {k L : Type} [Field k] [Field L] [Algebra k L] (x : L) :
    k⟮x⁻¹⟯ = k⟮x⟯ := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
  · exact (k⟮x⟯).inv_mem (IntermediateField.mem_adjoin_simple_self k _)
  · simpa using (k⟮x⁻¹⟯).inv_mem (IntermediateField.mem_adjoin_simple_self k _)

theorem reduced_affine_free (k : Type) [Field k] :
    FinitePowerChart (Algebra.adjoin k {(RatFunc.X : RatFunc k)^253}) 253 ∧
    FinitePowerChart (Algebra.adjoin k {((RatFunc.X : RatFunc k)^253)⁻¹}) 253 := by
  refine ⟨power_chart RatFunc.transcendental_X RatFunc.adjoin_X (by decide) (reduced_degree k 253),?_⟩
  rw [← inv_pow]
  refine power_chart ?_ ?_ (by decide) ?_
  · intro h
    exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  · rw [inverse_parameter,RatFunc.adjoin_X]
  · rw [inv_pow,inverse_parameter,reduced_degree]

end Mathieu.LocalTails.Central
