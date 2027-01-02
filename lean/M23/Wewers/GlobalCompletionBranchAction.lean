import M23.Wewers.GlobalCompletionBranchDeck
import M23.Wewers.GlobalCompletionSplit

/-! One pair of generic generators on all 22 wild disks. The same
chosen embeddings and comparison maps serve both transformations.
The vertical action is visible on a normalized parameter, and the
horizontal action permutes each orbit by the labelled rotation. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open PowerSeries Global IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "B" => RatFunc (FractionRing R)
local notation "Q" => (quotientBase (FractionRing R))
local notation "S" => PowerSeries R
local notation "L" => FractionRing (PowerSeries R)
local notation "j₀" => algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
local notation "ρ" => algebraMap R (FractionRing R)

def AtSection {E : Type} [Field E] [Algebra B E] (η ζ ξ : R) (j : Position)
    (Z : E) (τ : E ≃+* E) (s : Bool) (i : Fin 11) (f : S →+* S) (ι : E →+* L) : Prop :=
  let t := translation (point η ζ j s i)
  Compared (generic R) t f ι ∧
    (∀ p, ι (algebraMap B E (generic R p)) = j₀ (f (t p))) ∧
    ∃ (z : S) (a b : ℕ) (r : S ≃+* S),
      ι Z = j₀ z ∧ z^23 = f (sectionRHS η ζ j s i) ∧
      weight j s i * a = 1 + 23*b ∧ z^a = f X ^ b * X ∧
      (∀ p, r (f p) = f p) ∧ (∀ x, fraction r (ι x) = ι (τ x)) ∧
      r z = C ξ * z ∧ r X = C ξ ^ a * X

def WildAction (η ζ ξ : R) (j : Position) : Prop :=
  let P := equation (ρ η) (ρ ζ) j
  let E := AdjoinRoot P
  let u := AdjoinRoot.of P
  let y := AdjoinRoot.root P
  let Z := u (generic R (denominator η ζ j)) * y
  ∃ h : Irreducible P,
    letI : Fact (Irreducible P) := ⟨h⟩
    ∃ (σ τ : E ≃ₐ[Q] E) (f : Bool → Fin 11 → (S →+* S)) (ι : Bool → Fin 11 → (E →+* L)),
      σ (u RatFunc.X) = u (RatFunc.C (ρ η)) * u RatFunc.X ∧
      (∀ c, σ (u (RatFunc.C c)) = u (RatFunc.C c)) ∧
      σ y = y ^ multiplier (11-jump j) * u (correction (11-jump j)
        (RatFunc.C (ρ η)) (RatFunc.C (location (ρ ζ) (flip j))) RatFunc.X) ∧
      τ y = u (RatFunc.C (ρ ξ)) * y ∧ (∀ p, τ (u p) = u p) ∧
      (∀ s i, AtSection η ζ ξ j Z τ.toRingEquiv s i (f s i) (ι s i)) ∧
      (∀ s, Simultaneous η ζ j s (f s) (ι s)) ∧
      ∀ s i, ∃! r : S ≃+* S, (∀ p, r (f s (rotate i) p) = f s i (rescale η p)) ∧
        ∀ z, fraction r (ι s (rotate i) z) = ι s i (σ z)

variable [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  [CharP (ResidueField R) 23]

set_option maxHeartbeats 1000000 in
theorem wild_action {η ζ ξ : R} (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12)
    (hξ : IsPrimitiveRoot ξ 23) (j : Position) : WildAction η ζ ξ j := by
  let P := equation (ρ η) (ρ ζ) j
  let E := AdjoinRoot P
  let u := AdjoinRoot.of P
  let y := AdjoinRoot.root P
  let Z := u (generic R (denominator η ζ j)) * y
  have hη' := hη.map_of_injective (IsFractionRing.injective R K)
  have hζ' := hζ.map_of_injective (IsFractionRing.injective R K)
  have hξ' := hξ.map_of_injective (IsFractionRing.injective R K)
  have hp : Irreducible P := equation_irreducible hη' hζ' j
  have : Fact (Irreducible P) := ⟨hp⟩
  have : FiniteDimensional B E :=
    .of_finrank_pos (by rw [show Module.finrank B E = 23 from degree _ _ _]; decide)
  obtain ⟨σ,hσ,hc,_,hy⟩ := horizontal (ζ := ρ ζ) j hη'
  obtain ⟨τ,hτ,ht⟩ := vertical (η := ρ η) (ζ := ρ ζ) j (ρ ξ) hξ'
  have hZ : τ Z = u (RatFunc.C (ρ ξ)) * Z := by
    unfold Z u y P
    rw [map_mul,ht,hτ,mul_left_comm]
  have sections (s i) : ∃ f ι, AtSection η ζ ξ j Z τ.toRingEquiv s i f ι := by
    obtain ⟨_,m,a,b,U,f,g,ι,hF,hu,hm,hi,hc',_,he,_,_,hq,_,hs,hz,h⟩ :=
      compare_sections hη hζ j s i
    have hw : m = weight j s i := by
      obtain ⟨V,hv,hv'⟩ := factor_section hη hζ j s i
      have e := congrArg PowerSeries.order (hF.symm.trans hv')
      rw [order_mul,order_mul,order_X_pow,order_X_pow,order_zero_of_isUnit hu,
        order_zero_of_isUnit hv,add_zero,add_zero] at e
      exact Nat.cast_injective (R := ℕ∞) e
    obtain ⟨r,hr,hr',hrz,hrq⟩ :=
      vertical_disk (ξ := ξ) h hi hc' hs hq τ.toRingEquiv ht (Z := Z) hz hZ
    exact ⟨f,ι,h,hs,_,a,b,r,hz,cleared_equation f g he,hw ▸ hm,hq,hr,hr',hrz,hrq⟩
  choose f ι h using sections
  refine ⟨hp,σ,τ,f,ι,hσ,hc,hy,hτ,ht,h,?_,?_⟩
  · exact fun s => split_sections hη hζ j s (f s) (ι s) (fun i => (h s i).1)
  intro s i
  exact horizontal_disk hη j s i (h s (rotate i)).1 (h s i).1 σ.toRingEquiv hσ hc

end Mathieu.LocalTails.Central.Branch
