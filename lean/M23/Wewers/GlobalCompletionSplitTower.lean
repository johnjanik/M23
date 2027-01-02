import M23.Wewers.GlobalCompletionSplitTensor

/-! Transport a split intermediate algebra through any further
algebra. The formulas on pure tensors keep the separate embeddings
of the normalized ring visible on all factors. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct
variable {A B T D U L : Type} [CommRing A] [CommRing B] [CommRing T]
  [CommRing D] [CommRing U] [CommRing L]
  {n : ℕ} {S : Fin n → Type} [∀ i, CommRing (S i)]

set_option maxHeartbeats 500000 in
theorem split_tower (b : A →+* B) (t : A →+* T) (g : B →+* D)
    (x : B) (span : ∀ y : B, ∃ c : Fin n → A, ∑ i, b (c i) * x^i.val = y)
    (s : ∀ i, B →+* S i) (e : ∀ i, T ≃+* S i)
    (he : ∀ i a, e i (t a) = s i (b a))
    (sep : ∀ i j, i ≠ j → IsUnit ((e i).symm (s i x) - (e j).symm (s j x)))
    (j : U →+* L) (u : ∀ i, S i →+* U) (w : Fin n → D →+* L)
    (localEq : ∀ i, let := (s i).toAlgebra; let := g.toAlgebra
                    ∃ q : S i ⊗[B] D ≃+* U, ∀ a z, j (q (a ⊗ₜ[B] z)) = j (u i a) * w i z) :
    let := t.toAlgebra
    let := (g.comp b).toAlgebra
    ∃ q : T ⊗[A] D ≃+* (Fin n → U), ∀ a z i,
      j (q (a ⊗ₜ[A] z) i) = j (u i (e i a)) * w i z := by
  let := b.toAlgebra
  let := t.toAlgebra
  let := g.toAlgebra
  let := (g.comp b).toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq' rfl
  let : ∀ i, Algebra B (S i) := fun i => (s i).toAlgebra
  let f (i) := (e i).symm.toRingHom.comp (s i)
  have hf (i a) : f i (algebraMap A B a) = algebraMap A T a := by
    change (e i).symm (s i (b a)) = t a
    rw [← he,RingEquiv.symm_apply_apply]
  obtain ⟨p,hp⟩ := split_tensor x span f hf sep
  let p' := p.trans (RingEquiv.piCongrRight e)
  have hp' (c a i) : p' (c ⊗ₜ[A] a) i = s i c * e i a := by
    change e i (p (c ⊗ₜ[A] a) i) = _
    rw [hp,map_mul]
    change e i ((e i).symm (s i c)) * e i a = _
    rw [RingEquiv.apply_symm_apply]
  let p'' : B ⊗[A] T ≃ₐ[B] (∀ i, S i) := { p' with
    commutes' := fun c => funext fun i => by
      change p' (c ⊗ₜ[A] 1) i = s i c
      rw [hp',map_one,mul_one] }
  let r := Algebra.TensorProduct.cancelBaseChange A B B D T
  let v := Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := D)) p''
  let l := Algebra.TensorProduct.piRight B B D S
  have local' (i) : ∃ q : S i ⊗[B] D ≃+* U, ∀ a z, j (q (a ⊗ₜ[B] z)) = j (u i a) * w i z :=
    localEq i
  choose q hq using local'
  let w' (i) := (Algebra.TensorProduct.comm B D (S i)).toRingEquiv.trans (q i)
  let z := (((Algebra.TensorProduct.comm A T D).toRingEquiv.trans
    r.symm.toRingEquiv).trans v.toRingEquiv).trans l.toRingEquiv
  refine ⟨z.trans (RingEquiv.piCongrRight w'),?_⟩
  intro a d i
  change j (q i ((Algebra.TensorProduct.comm B D (S i))
    (l (v (r.symm (d ⊗ₜ[A] a))) i))) = _
  rw [show r.symm (d ⊗ₜ[A] a) = d ⊗ₜ[B] ((1 : B) ⊗ₜ[A] a) from
    Algebra.TensorProduct.cancelBaseChange_symm_tmul A B B D T _ _]
  change j (q i (p' (1 ⊗ₜ[A] a) i ⊗ₜ[B] d)) = _
  rw [hp',map_one,one_mul,hq]

end Mathieu.LocalTails.Global
