import M23.Wewers.GlobalCompletionTransfer

/-! Faithful transport of the full group at a chart fixed on the
base. Uniqueness of the comparison automorphism forces both group
laws. Faithfulness is detected on the generic auxiliary field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
variable {A B S T E : Type} [CommRing A] [Field B] [CommRing S] [CommRing T] [IsDomain T]
  [Field E] [Algebra B E] [IsDomain A] [FiniteDimensional B E]
  {α : A →+* B} {f : A →+* S} {g : S →+* T}

theorem Compared.action {ι : E →+* FractionRing T} (h : Compared α f g ι)
    (hα : let := α.toAlgebra; IsFractionRing A B) :
    let := g.toAlgebra
    ∃ φ : (E ≃ₐ[B] E) →* (T ≃ₐ[S] T), Function.Injective φ ∧
      ∀ σ z, fraction (φ σ).toRingEquiv (ι z) = ι (σ z) := by
  let := g.toAlgebra
  have lift (σ : E ≃ₐ[B] E) := h.transfer h hα (RingEquiv.refl A) (RingEquiv.refl S)
    σ.toRingEquiv (fun _ => rfl) (fun x => σ.commutes (α x))
  choose e he huniq using fun (σ : E ≃ₐ[B] E) => show ∃ e : T ≃+* T,
      ((∀ x, e (g x) = g x) ∧ ∀ z, fraction e (ι z) = ι (σ z)) ∧
        ∀ r : T ≃+* T, ((∀ x, r (g x) = g x) ∧
          ∀ z, fraction r (ι z) = ι (σ z)) → r = e from lift σ
  let ψ (σ) : T ≃ₐ[S] T := { e σ with commutes' := (he σ).1 }
  have one : ψ 1 = 1 := by
    have eq := huniq 1 (RingEquiv.refl T) ⟨fun _ => rfl,fun z => fraction_refl (ι z)⟩
    exact AlgEquiv.ext fun x => DFunLike.congr_fun eq.symm x
  have mul (σ τ) : ψ (σ * τ) = ψ σ * ψ τ := by
    have eq := huniq (σ * τ) ((e τ).trans (e σ)) ⟨fun x => by
      rw [RingEquiv.trans_apply,(he τ).1,(he σ).1],fun z => by
      rw [fraction_trans,(he τ).2,(he σ).2]
      rfl⟩
    exact AlgEquiv.ext fun x => DFunLike.congr_fun eq.symm x
  let φ : (E ≃ₐ[B] E) →* (T ≃ₐ[S] T) := ⟨⟨ψ,one⟩,mul⟩
  have equiv (σ z) : fraction (φ σ).toRingEquiv (ι z) = ι (σ z) := (he σ).2 z
  refine ⟨φ,?_,equiv⟩
  intro σ τ hστ
  apply AlgEquiv.ext
  intro z
  exact ι.injective (by rw [← equiv,← equiv,hστ])

end Mathieu.LocalTails.Global
