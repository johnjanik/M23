import M23.Wewers.GlobalTensor

/-! Descent of integral elements, using only faithful flatness and
preservation of a field basis. The finite normal model is constructed
independently of the global integral closure. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct
variable {A S E L : Type} [CommRing A] [CommRing S] [Algebra A S]
  [Field E] [Algebra A E] [Field L] [Algebra A L] [Algebra S L] [IsScalarTower A S L]

theorem extend_le (f : E →ₐ[A] L) (D : Subalgebra A E) (U : Subalgebra S L)
    (h : ∀ x ∈ D, f x ∈ U) : (extend S (f.comp D.val)).range ≤ U := by
  rintro _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    exact U.mul_mem (U.algebraMap_mem x) (h _ y.property)
  | add x y hx hy => rw [map_add]; exact U.add_mem hx hy

theorem descend [Module.FaithfullyFlat A S] [IsNoetherianRing S]
    (f : E →ₐ[A] L) (hi : Function.Injective (extend S f))
    (U : Subalgebra S L) [Module.Finite S U] (x : E) (hx : f x ∈ U) :
    IsIntegral A x := by
  let D := (U.restrictScalars A).comap f
  let h := extend S (f.comp D.val)
  have hl : h.range ≤ U := extend_le f D U fun _ e => e
  let j := h.codRestrict U (fun z => hl ⟨z,rfl⟩)
  have hj : Function.Injective j :=
    fun a b e => sub_injective f hi D (show h a = h b from congrArg Subtype.val e)
  have : Module.Finite S (S ⊗[A] D) := Module.Finite.of_injective j.toLinearMap hj
  have : Module.Finite A D := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  exact (IsIntegral.of_finite A (⟨x,hx⟩ : D)).map D.val

theorem extend_range (f : E →ₐ[A] L) (D : Subalgebra A E) (x : E) (hx : x ∈ D) :
    f x ∈ (extend S (f.comp D.val)).range := by
  refine ⟨1 ⊗ₜ[A] (⟨x,hx⟩ : D),?_⟩
  change algebraMap S L 1 * f x = f x
  rw [map_one,one_mul]

end Mathieu.LocalTails.Global
