import M23.Wewers.GlobalLevels
import M23.Wewers.GlobalGeneration
import M23.Wewers.GlobalIndependent
import M23.Wewers.GlobalCompletionRank
import M23.Wewers.GlobalCompletionAction

/-! Compare the global normalization with each completed node. The
tensor equivalence intertwines the entire generic group, on the
specified functions, with a faithful group of chart automorphisms. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central IntegralNode IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]
local notation "K" => FractionRing R
local notation "ρ" => algebraMap R (FractionRing R)
local notation "Q" => quotientBase (FractionRing R)

omit [IsAdicComplete (maximalIdeal R) R] in
theorem local_hat (d : R) (hd : ¬ IsUnit d) : IsLocalRing (Hat d hd) := by
  have hs : Function.Surjective (completedResidue d hd) := by
    intro y
    obtain ⟨a,rfl⟩ := residue_surjective y
    exact ⟨coeff d hd a, reduce_coeff d hd a⟩
  have := RingHom.ker_isMaximal_of_surjective _ hs
  have := complete d hd
  exact isLocalRing_of_isAdicComplete_maximal (RingHom.ker (completedResidue d hd))

def Restriction (η ζ : R) (j : Position) (rev : Bool) (c : R) : Prop :=
  let i := side rev j
  let d := c^253
  let E := Central.Cover (ρ η) (ρ ζ) j
  ∃ h : Irreducible (equation (ρ η) (ρ ζ) j),
    letI : Fact (Irreducible (equation (ρ η) (ρ ζ) j)) := ⟨h⟩
    ∃ (hc : ¬ IsUnit c) (hd : ¬ IsUnit d)
      (g : Hat d hd →+* Hat c hc) (Z W : Hat c hc) (_ : IsDomain (Hat c hc))
      (ι : E →+* FractionRing (Hat c hc)),
      let a := img c hc (u c)
      let t := img c hc (v c)
      let x := a^23*Z
      let y := 1+a^i.conductor
      i.NodeSolution (completedResidue c hc) (coeff c hc η)
        (coeff c hc (ζ^exponent (mark rev j))) a t Z ∧
      Z*W = 1 ∧ g (img d hd (u d)) = x^11 ∧ g (img d hd (v d)) = (t^23*W)^11 ∧
      (∀ r, g (coeff d hd r) = coeff c hc r) ∧ a*t = coeff c hc c ∧
      Normalization g x y ∧ ∃ h : Coordinates η ζ j rev (coeff c hc) x y ι,
      (let := (chartBase K d rev).toAlgebra
       IsFractionRing (Chart d) Q) ∧
      Compared (chartBase K d rev) (img d hd) g ι ∧
      (let := g.toAlgebra
       ∃ φ : (E ≃ₐ[Q] E) →* (Hat c hc ≃ₐ[Hat d hd] Hat c hc), Function.Injective φ ∧
          (∀ σ z, fraction (φ σ).toRingEquiv (ι z) = ι (σ z)) ∧
          Levels φ (coeff c hc) ∧
          ∀ σ, Weights h σ.toRingEquiv (φ σ).toRingEquiv)

set_option maxHeartbeats 1300000 in
theorem compare_node {η ζ : R} (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12)
    (j : Position) (rev : Bool) {c : R} (hn : c ≠ 0) (h2 : IsUnit (2 : R))
    (H : Normalized (side rev j) η (ζ^exponent (mark rev j)) c) :
    Restriction η ζ j rev c := by
  let d := c^253
  have dn : d ≠ 0 := pow_ne_zero _ hn
  obtain ⟨hc,hd,g,Z,W,hs,hw,ga,gb,hg,hp,norm⟩ := H
  have hi := norm.1
  have hf := norm.2.1
  obtain ⟨dom,closed⟩ := hat_normal c hc hn h2
  obtain ⟨dom',closed'⟩ := hat_normal d hd dn h2
  have := chart_domain d hd
  have := local_hat d hd
  have : IsNoetherianRing (Hat d hd) := by
    let p := (relation d).map Polynomial.coeToPowerSeries.ringHom
    have : Module.Finite (PowerSeries R) (AdjoinRoot p) := ((monic d).1.map _).finite_adjoinRoot
    have : IsNoetherianRing (AdjoinRoot p) := Algebra.FiniteType.isNoetherianRing (PowerSeries R) _
    exact isNoetherianRing_of_surjective (AdjoinRoot p) _ (power_equiv d hd).symm.toRingHom
      (power_equiv d hd).symm.surjective
  have ir := equation_irreducible (hη.map_of_injective (IsFractionRing.injective R K))
    (hz.map_of_injective (IsFractionRing.injective R K)) j
  have : Fact (Irreducible (equation (ρ η) (ρ ζ) j)) := ⟨ir⟩
  let E := Central.Cover (ρ η) (ρ ζ) j
  have deg : Module.finrank Q E = 253 := total_degree _ _ _
  have : FiniteDimensional Q E := FiniteDimensional.of_finrank_pos (by rw [deg]; decide)
  have prod0 := prod_ne_zero hc hn
  have hx := mul_ne_zero (pow_ne_zero 23 (left_ne_zero_of_mul prod0)) hs.unit.ne_zero
  have inj : Function.Injective (g.comp (img d hd)) := hi.comp (chart_injective d hd)
  obtain ⟨ι,coords,sq⟩ := field_at_node hη hz j rev d dn (coeff c hc) (coeff_injective c hc)
    _ inj hg hs ga hx
  let l := algebraMap (Hat c hc) (FractionRing (Hat c hc))
  have hinj : Function.Injective (chartBase K d rev) := by
    intro a b h
    apply inj
    apply IsFractionRing.injective _ (FractionRing (Hat c hc))
    rw [← sq,← sq,h]
  have hα := chart_fraction d rev hinj
  have gen : Generates g ι := by
    apply global_generation (side rev j) g hf hg hw prod0
    · exact ⟨_,coords.1 c⟩
    · have hm : oriented rev (l (img c hc (u c)^23*Z)) ∈ ι.fieldRange := ⟨_,coords.2.1⟩
      cases rev
      · exact hm
      · change (l _)⁻¹ ∈ ι.fieldRange at hm
        simpa using ι.fieldRange.inv_mem hm
    · have hm : l (coeff c hc ζ) ∈ ι.fieldRange := ⟨_,coords.1 ζ⟩
      have hz' := (map_ne_zero_iff l (IsFractionRing.injective _ _)).mpr
        ((map_ne_zero_iff _ (coeff_injective c hc)).mpr (hz.ne_zero (by decide)))
      have hF : factor rev j (l (coeff c hc ζ)) ∈ ι.fieldRange := by
        unfold factor location
        split
        · exact ι.fieldRange.one_mem
        · exact ι.fieldRange.pow_mem (ι.fieldRange.pow_mem hm _) _
      have hy := ι.fieldRange.div_mem (show _ ∈ ι.fieldRange from ⟨_,coords.2.2⟩) hF
      rwa [mul_div_cancel_left₀ _ (factor_ne rev j hz')] at hy
  have flat : (img d hd).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have cmp := independent _ hα _ flat g hf hi ι sq deg (rank_lower g hi hf hg ga gb) gen
  let := g.toAlgebra
  obtain ⟨φ,injφ,hφ⟩ := cmp.action hα
  refine ⟨ir,hc,hd,g,Z,W,dom,ι,hs,hw,ga,gb,hg,hp,norm,coords,hα,cmp,φ,injφ,hφ,
    levels φ _ (fun r => ⟨coeff d hd r,hg r⟩),fun σ => ?_⟩
  apply weights coords _ _ _ (hφ σ) hη hz
  intro r
  rw [← hg]
  exact (φ σ).commutes (coeff d hd r)

end Mathieu.LocalTails.Global
