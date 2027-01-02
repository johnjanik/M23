import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Finiteness.Cardinality

/-! A finiteness criterion for a map between completed charts.
A finite closed fibre suffices by lifting finitely many generators.
The reduced fibre here has only the closed point. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open AdicCompletion
variable {A B k : Type} [CommRing A] [CommRing B] [Field k]

private theorem finite_precomplete (I : Ideal A) [IsPrecomplete I A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsPrecomplete I M := by
  apply of_surjective_iff.mp
  intro y
  obtain ⟨t,rfl⟩ := ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by rw [map_add,map_add,hu,hv]⟩
  | tmul a m =>
    obtain ⟨b,rfl⟩ := of_surjective I A a
    refine ⟨b • m,?_⟩
    rw [ofTensorProduct_tmul,map_smul]
    exact (IsScalarTower.algebraMap_smul (AdicCompletion I A) b (of I M m)).symm

private theorem finite_lift (I : Ideal A) [IsPrecomplete I A] [Algebra A B]
    [IsHausdorff I B] [Module.Finite A (B ⧸ (I.map (algebraMap A B)))] :
    Module.Finite A B := by
  let J := I.map (algebraMap A B)
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' A (B ⧸ J)
  let q := (Ideal.Quotient.mkₐ A J).toLinearMap
  obtain ⟨g,hg⟩ := Module.projective_lifting_property q f (Ideal.Quotient.mkₐ_surjective A J)
  have := finite_precomplete I (Fin n → A)
  apply Module.Finite.of_surjective g
  apply surjective_of_mkQ_comp_surjective (I := I)
  rw [Ideal.smul_top_eq_map]
  rw [← hg] at hf
  exact hf

theorem finite_local (g : A →+* B) (φ : B →+* k)
    [IsPrecomplete (RingHom.ker (φ.comp g)) A] [IsHausdorff (RingHom.ker φ) B]
    (sur : Function.Surjective (φ.comp g))
    (fg : (RingHom.ker φ).FG)
    (rad : RingHom.ker φ ≤ ((RingHom.ker (φ.comp g)).map g).radical) :
    g.Finite := by
  let := g.toAlgebra
  let := (φ.comp g).toAlgebra
  let I := RingHom.ker (φ.comp g)
  let J := I.map g
  have hs : J ≤ RingHom.ker φ := Ideal.map_le_iff_le_comap.mpr le_rfl
  have : Module.Finite A k := RingHom.Finite.of_surjective _ sur
  let f : B ⧸ J →ₐ[A] k := Ideal.Quotient.liftₐ J
    ({φ with commutes' := fun _ => rfl} : B →ₐ[A] k) fun a ha => hs ha
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨b,hb⟩ := sur a
    exact ⟨Ideal.Quotient.mk J (g b),hb⟩
  have hn : RingHom.ker f ≤ nilradical (B ⧸ J) := by
    intro b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    intro hx
    obtain ⟨n,he⟩ := Ideal.mem_radical_iff.mp (rad (show x ∈ RingHom.ker φ from hx))
    exact show IsNilpotent _ from ⟨n,by rw [← map_pow];exact Ideal.Quotient.eq_zero_iff_mem.mpr he⟩
  have hfg : (RingHom.ker f).FG := by
    rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      (RingHom.ker f)]
    exact fg.map _
  have := Module.finite_of_surjective_of_ker_le_nilradical f hf hn hfg
  have : IsHausdorff I B := IsHausdorff.of_map hs
  exact finite_lift I
end Mathieu.LocalTails.IntegralNode
