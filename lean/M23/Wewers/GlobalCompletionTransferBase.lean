import M23.Wewers.GlobalCompare

/-! Semilinear transport across the tensor comparison. Rescaling the
base parameter changes the scalar structures on both tensor factors.
The inverse is obtained from the inverse rescaling and inverse deck
transformation, and agrees on all pure tensors. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct

variable {A S S' D E : Type} [CommRing A] [CommRing S] [CommRing S'] [CommRing D] [CommRing E]

theorem tensor_transport [Algebra A S] [Algebra A S'] [Algebra A D]
    (a : A ≃+* A) (s : S ≃+* S') (d : D ≃+* D)
    (hs : ∀ x, s (algebraMap A S x) = algebraMap A S' (a x))
    (hd : ∀ x, d (algebraMap A D x) = algebraMap A D (a x)) :
    ∃ e : S ⊗[A] D ≃+* S' ⊗[A] D, ∀ x z, e (x ⊗ₜ[A] z) = s x ⊗ₜ[A] d z := by
  let p := Algebra.TensorProduct.mapRingHom a.toRingHom s.toRingHom d.toRingHom
    (RingHom.ext hs) (RingHom.ext hd)
  have hs' (x) : s.symm (algebraMap A S' x) = algebraMap A S (a.symm x) := by
    apply s.injective
    rw [RingEquiv.apply_symm_apply,hs,RingEquiv.apply_symm_apply]
  have hd' (x) : d.symm (algebraMap A D x) = algebraMap A D (a.symm x) := by
    apply d.injective
    rw [RingEquiv.apply_symm_apply,hd,RingEquiv.apply_symm_apply]
  let q := Algebra.TensorProduct.mapRingHom a.symm.toRingHom s.symm.toRingHom d.symm.toRingHom
    (RingHom.ext hs') (RingHom.ext hd')
  have hp (x z) : p (x ⊗ₜ[A] z) = s x ⊗ₜ[A] d z :=
    Algebra.TensorProduct.mapRingHom_tmul _ _ _ _ _ _ _
  have hq (x z) : q (x ⊗ₜ[A] z) = s.symm x ⊗ₜ[A] d.symm z :=
    Algebra.TensorProduct.mapRingHom_tmul _ _ _ _ _ _ _
  refine ⟨RingEquiv.ofRingHom p q ?_ ?_,hp⟩
  · apply RingHom.ext
    intro t
    change p (q t) = t
    induction t using TensorProduct.inductionOn with
    | tmul x z => rw [hq,hp,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    | add _ _ h k => rw [map_add,map_add,h,k]
  · apply RingHom.ext
    intro t
    change q (p t) = t
    induction t using TensorProduct.inductionOn with
    | tmul x z => rw [hp,hq,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
    | add _ _ h k => rw [map_add,map_add,h,k]

theorem closure_transport [Algebra A E] (a : A ≃+* A) (δ : E ≃+* E)
    (hδ : ∀ x, δ (algebraMap A E x) = algebraMap A E (a x)) :
    let D := integralClosure A E
    ∃ d : D ≃+* D, (∀ z, (d z).val = δ z.val) ∧
      ∀ x, d (algebraMap A D x) = algebraMap A D (a x) := by
  intro D
  have lift {e : A ≃+* A} {σ : E ≃+* E}
      (hσ : ∀ x, σ (algebraMap A E x) = algebraMap A E (e x))
      (z : E) (hz : IsIntegral A z) : IsIntegral A (σ z) := by
    have h := RingHom.IsIntegralElem.map hz σ.toRingHom
    rw [show σ.toRingHom.comp (algebraMap A E) =
      (algebraMap A E).comp e.toRingHom from RingHom.ext hσ] at h
    exact h.of_comp
  have hδ' (x) : δ.symm (algebraMap A E x) = algebraMap A E (a.symm x) := by
    apply δ.injective
    rw [RingEquiv.apply_symm_apply,hδ,RingEquiv.apply_symm_apply]
  let d : D ≃+* D :=
    { toFun := fun z => ⟨δ z.val,lift hδ _ z.property⟩
      invFun := fun z => ⟨δ.symm z.val,lift hδ' _ z.property⟩
      left_inv := fun z => Subtype.ext (δ.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (δ.apply_symm_apply z.val)
      map_mul' := fun x y => Subtype.ext (map_mul δ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add δ x.val y.val) }
  exact ⟨d,fun _ => rfl,fun x => Subtype.ext (hδ x)⟩

end Mathieu.LocalTails.Global
