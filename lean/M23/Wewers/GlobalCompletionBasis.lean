import M23.Wewers.GlobalCompletionRank
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Base change of the generic auxiliary field to the fraction field of
a completed chart. The lower bound forces each global field basis to
stay a basis. In particular the scalar extension has just one factor. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
variable {B E K L ι : Type} [Field B] [Field E] [Field K] [Field L]
    [Algebra B E] [Algebra B K] [Algebra B L] [Algebra E L] [Algebra K L]
    [IsScalarTower B E L] [IsScalarTower B K L]
    [FiniteDimensional B E] [FiniteDimensional K L]

theorem field_basis {n : ℕ}
    (hg : ∀ M : Subfield L, (∀ x, algebraMap K L x ∈ M) → (∀ x, algebraMap E L x ∈ M) → M = ⊤)
    (he : Module.finrank B E = n) (hl : n ≤ Module.finrank K L) (b : Module.Basis ι B E) :
    ∃ b' : Module.Basis ι K L, ∀ i, b' i = algebraMap E L (b i) := by
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let f := algebraMap E L
  let S := Submodule.span K (Set.range (fun i => f (b i)))
  have hE (x : E) : f x ∈ S := by
    rw [← b.sum_repr x,map_sum]
    apply S.sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul,show f = _ from rfl,
      ← IsScalarTower.algebraMap_apply B E L,IsScalarTower.algebraMap_apply B K L,
      ← Algebra.smul_def]
    exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  let D := IntermediateField.adjoin K (Set.range f)
  have hD : D.toSubfield = ⊤ := hg _ D.algebraMap_mem
    (fun x => IntermediateField.subset_adjoin K _ ⟨x,rfl⟩)
  have ht : (⊤ : Submodule K L) ≤ S := by
    intro x _
    have hx : x ∈ D.toSubalgebra.toSubmodule :=
      (show x ∈ D.toSubfield from hD.symm ▸ Subfield.mem_top x)
    rw [show D = _ from rfl,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ => Algebra.IsAlgebraic.isAlgebraic (R := K) x),
      Algebra.adjoin_eq_span] at hx
    have h : Submonoid.closure (Set.range f) = f.range.toSubmonoid := by
      exact Submonoid.closure_eq f.range.toSubmonoid
    rw [h] at hx
    apply (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨y,rfl⟩
    exact hE y
  have hcard : Fintype.card ι ≤ Module.finrank K L := by
    rw [← Module.finrank_eq_card_basis b,he];exact hl
  have hind := linearIndependent_of_top_le_span_of_card_le_finrank ht hcard
  exact ⟨Module.Basis.mk hind ht,Module.Basis.mk_apply hind ht⟩

end Mathieu.LocalTails.IntegralNode
