import M23.Wewers.GlobalSpecialize
import M23.Wewers.GlobalVertical
import M23.Wewers.GlobalCompletionBranchDeck

/-! Simultaneous scaling before and after specialization in the
height-one localization over the special fibre. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central.Branch IsLocalRing Polynomial
variable {R A E F : Type} [CommRing R] [IsLocalRing R]
  [CommRing A] [Algebra R[X] A] [Field E] [Field F]
local notation "ρ" => IsLocalRing.residue R
local notation "k" => ResidueField R

omit [IsLocalRing R] in
theorem scaled (η : R) (f : R[X] →+* E) (σ : E ≃+* E)
    (hc : ∀ r, σ (f (C r)) = f (C r)) (hx : σ (f X) = f (C η) * f X) :
    ∀ t, σ (f t) = f (scalePoly η t) := by
  have he : σ.toRingHom.comp f = f.comp (scalePoly η) := by
    apply Polynomial.ringHom_ext
    · intro r; rw [RingHom.comp_apply,RingHom.comp_apply,scalePoly_C]; exact hc _
    · rw [RingHom.comp_apply,RingHom.comp_apply,scalePoly_X,map_mul]; exact hx
  exact DFunLike.congr_fun he


theorem scaling_pair [IsLocalization (verticalPrime R).primeCompl A]
    (η : R) (f : A →+* E) (p : A →+* F) (σ : E ≃+* E) (α : F ≃+* F)
    (hp0 : ∀ t, p (algebraMap R[X] A t) = 0 ↔ t.map ρ = 0)
    (hc : ∀ r, σ (f (algebraMap R[X] A (C r))) = f (algebraMap R[X] A (C r)))
    (hx : σ (f (algebraMap R[X] A X)) =
      f (algebraMap R[X] A (C η)) * f (algebraMap R[X] A X))
    (hd : ∀ r, α (p (algebraMap R[X] A (C r))) = p (algebraMap R[X] A (C r)))
    (hy : α (p (algebraMap R[X] A X)) =
      p (algebraMap R[X] A (C η)) * p (algebraMap R[X] A X)) :
    ∀ a, ∃ b, σ (f a) = f b ∧ α (p a) = p b := by
  have h₁ := scaled η (f.comp (algebraMap R[X] A)) σ hc hx
  have h₂ := scaled η (p.comp (algebraMap R[X] A)) α hd hy
  apply local_pair (verticalPrime R).primeCompl f p σ α (scalePoly η) _ h₁ h₂
  intro t ht ht'
  apply ht
  apply (hp0 t).mp
  apply α.injective
  rw [map_zero]
  exact (h₂ t).trans ((hp0 _).mpr ht')

end Mathieu.LocalTails.Global
