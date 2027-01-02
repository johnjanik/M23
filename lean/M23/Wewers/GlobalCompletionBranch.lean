import M23.Wewers.GlobalCompletionBranchField
import M23.Wewers.GlobalCompare

/-! Restrict the global integral closure of the a-line, in the actual
auxiliary field, to all 22 completed sections. The ring isomorphism
retains the marked base coordinate and the cleared Kummer coordinate.
The power series parameter q = Z^a / t^b itself lies in the generic
field. Its powers give the local generation needed for descent. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open PowerSeries IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "B" => RatFunc (FractionRing R)
local notation "S" => PowerSeries R
local notation "L" => FractionRing (PowerSeries R)
local notation "j₀" => algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
local notation "ρ" => algebraMap R (FractionRing R)

theorem section_generation {E : Type} [Field E] [Algebra B E] (w : R)
    (f : S →+* S) (hi : Function.Injective f)
    (basis : ∀ y, ∃! c : Fin 23 → S, ∑ i, f (c i) * X^i.val = y)
    (ι : E →+* L) (hs : ∀ p, ι (algebraMap B E (generic R p)) = j₀ (f (translation w p)))
    {z : S} (hz : j₀ z ∈ ι.fieldRange) {a b : ℕ} (he : z ^ a = f X ^ b * X) :
    Global.Generates f ι := by
  have ht : j₀ (f X) ∈ ι.fieldRange := by
    let p := Polynomial.X - Polynomial.C w
    have h : translation w p = X := by
      rw [show p = _ from rfl,map_sub]
      change Polynomial.eval₂ C (X+C w) Polynomial.X -
        Polynomial.eval₂ C (X+C w) (Polynomial.C w) = X
      rw [Polynomial.eval₂_X,Polynomial.eval₂_C,add_sub_cancel_right]
    rw [← h,← hs]
    exact ι.mem_fieldRange_self _
  have hq : j₀ X ∈ ι.fieldRange := by
    have hn : j₀ (f X) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr
        ((map_ne_zero_iff _ hi).mpr X_ne_zero)
    have e : j₀ X = j₀ z ^ a / j₀ (f X) ^ b := by
      rw [← map_pow,he,map_mul,map_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
    rw [e]
    exact ι.fieldRange.div_mem (ι.fieldRange.pow_mem hz _) (ι.fieldRange.pow_mem ht _)
  intro M hm hm'
  have hx : X ∈ M := hm' X hq
  refine top_unique ?_
  intro y _
  obtain ⟨c,rfl,_⟩ := basis y
  exact M.sum_mem fun i _ => M.mul_mem (hm _) (M.pow_mem hx _)

/-- The normalization comparison with both coordinate maps specified. -/
def Restriction (η ζ : R) (j : Position) (s : Bool) (i : Fin 11) : Prop :=
  let P := equation (ρ η) (ρ ζ) j
  let F := sectionRHS η ζ j s i
  let t := translation (point η ζ j s i)
  let E := AdjoinRoot P
  ∃ h : Irreducible P,
    letI : Fact (Irreducible P) := ⟨h⟩
    ∃ (m a b : ℕ) (U : S) (f : S →+* S) (g : AdjoinRoot (eqn F) →+* S) (ι : E →+* L),
      F = X^m * U ∧ IsUnit U ∧ m*a = 1+23*b ∧
      Function.Injective f ∧ (∀ r : R, f (C r) = C r) ∧
      (∀ y, ∃! c : Fin 23 → S, ∑ i, f (c i) * X^i.val = y) ∧
      g.comp (AdjoinRoot.of (eqn F)) = f ∧
      X^23 = f X * f U ^ a ∧
      g (AdjoinRoot.root (eqn F)) * f U ^ b = X^m ∧
      g (AdjoinRoot.root (eqn F)) ^ a = f X ^ b * X ∧ Normalization g ∧
      (∀ p, ι (algebraMap B E (generic R p)) = j₀ (f (t p))) ∧
      ι (algebraMap B E (generic R (denominator η ζ j)) * AdjoinRoot.root P) =
        j₀ (g (AdjoinRoot.root (eqn F))) ∧
      Global.Compared (generic R) t f ι

variable [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) 23]

set_option maxHeartbeats 1000000 in
theorem compare_sections {η ζ : R} (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12)
    (j : Position) (s : Bool) (i : Fin 11) : Restriction η ζ j s i := by
  let P := equation (ρ η) (ρ ζ) j
  let F := sectionRHS η ζ j s i
  let w := point η ζ j s i
  have hp : Irreducible P := equation_irreducible (hη.map_of_injective (IsFractionRing.injective R K))
    (hζ.map_of_injective (IsFractionRing.injective R K)) j
  have : Fact (Irreducible P) := ⟨hp⟩
  obtain ⟨m,a,b,U,f,g,hF,hu,hm,hi,hc,hbasis,he,hpow,hz,hq,hn⟩ :=
    normalized_sections hη hζ j s i
  obtain ⟨ι,hs,hz'⟩ := field_at_section η ζ j s i f hi g he
  refine ⟨hp,m,a,b,U,f,g,ι,hF,hu,hm,hi,hc,hbasis,he,hpow,hz,hq,hn,hs,hz',?_⟩
  have hf : f.Finite := by
    rw [← he]
    apply hn.2.1.comp
    exact RingHom.finite_algebraMap.mpr
      (Polynomial.monic_X_pow_sub_C F (by decide : 23 ≠ 0)).finite_adjoinRoot
  apply Global.compare (generic R) generic_fraction (translation w) (translation_flat w) f hf ι hs
  · exact independent_cleared (p := P) (Polynomial.monic_X_pow_sub_C _ (by decide))
      (Polynomial.natDegree_X_pow_sub_C _) (isUnit_iff_ne_zero.mpr (generic_denominator η ζ j))
      (Polynomial.monic_X_pow_sub_C _ (by decide)) (Polynomial.natDegree_X_pow_sub_C _)
      f g hn.1 he ι hz'
  · exact section_generation w f hi hbasis ι hs ⟨_,hz'⟩ hq

end Mathieu.LocalTails.Central.Branch
