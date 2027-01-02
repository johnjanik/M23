import M23.Wewers.GlobalAuxiliary
import M23.Wewers.GlobalControl
import M23.Wewers.GlobalPointed
import M23.Wewers.GlobalDeck

/-! Identify the generic auxiliary action with the pointed subgroup
using the very generators and embeddings on the completed wild disks. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Global IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "Q" => (quotientBase (FractionRing R))
local notation "S" => PowerSeries R
local notation "L" => FractionRing (PowerSeries R)
local notation "ρ" => algebraMap R (FractionRing R)

def LabelledAction (η ζ ξ : R) (j : Position) : Prop :=
  let P := equation (ρ η) (ρ ζ) j
  let E := AdjoinRoot P
  let u := AdjoinRoot.of P
  let y := AdjoinRoot.root P
  let Z := u (generic R (denominator η ζ j)) * y
  ∃ h : Irreducible P,
    letI : Fact (Irreducible P) := ⟨h⟩
    ∃ (σ τ : E ≃ₐ[Q] E) (f : Bool → Fin 11 → (S →+* S)) (ι : Bool → Fin 11 → (E →+* L)),
      ∃ e : (E ≃ₐ[Q] E) ≃* Marking.inertia,
      (e σ).val = Marking.horizontal j ∧ (e τ).val = G₂ ∧
      σ (u RatFunc.X) = u (RatFunc.C (ρ η)) * u RatFunc.X ∧
      (∀ c, σ (u (RatFunc.C c)) = u (RatFunc.C c)) ∧
      σ y = y ^ multiplier (11-jump j) * u (correction (11-jump j)
        (RatFunc.C (ρ η)) (RatFunc.C (location (ρ ζ) (flip j))) RatFunc.X) ∧
      τ y = u (RatFunc.C (ρ ξ)) * y ∧ (∀ p, τ (u p) = u p) ∧
      (∀ s i, AtSection η ζ ξ j Z τ.toRingEquiv s i (f s i) (ι s i)) ∧
      (∀ s, Simultaneous η ζ j s (f s) (ι s)) ∧
      ∀ s i, ∃! r : S ≃+* S, (∀ p, r (f s (rotate i) p) = f s i (PowerSeries.rescale η p)) ∧
        ∀ z, fraction r (ι s (rotate i) z) = ι s i (σ z)

theorem labelled_action {η ζ ξ : R} {j : Position}
    (hη : IsPrimitiveRoot η 11) (hξ : IsPrimitiveRoot ξ 23)
    (hd : Nat.card Marking.inertia = 253) (h : WildAction η ζ ξ j) :
    LabelledAction η ζ ξ j := by
  obtain ⟨ir,σ,τ,f,ι,hσ,hc,hy,hτ,ht,ha,hs,hr⟩ := h
  have : Fact (Irreducible (equation (ρ η) (ρ ζ) j)) := ⟨ir⟩
  obtain ⟨e,eh,ev⟩ := deck_transport (hη.map_of_injective (IsFractionRing.injective R K))
    (hξ.map_of_injective (IsFractionRing.injective R K)) hd σ τ hσ hc hy hτ ht
  exact ⟨ir,σ,τ,f,ι,e,eh,ev,hσ,hc,hy,hτ,ht,ha,hs,hr⟩

end Mathieu.LocalTails.Central.Branch
