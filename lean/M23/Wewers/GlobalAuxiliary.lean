import M23.Wewers.GlobalCompletionAtlas
import M23.Wewers.GlobalCompletionBranchAction
import M23.Wewers.GlobalCompletionSplitParameter
import M23.Wewers.GlobalNode
import M23.Wewers.GlobalResidue
import M23.Wewers.IntegralResult

/-! Simultaneous restriction, action and specialization for a single
marked generic field. No comparison or lift is supplied as an input. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central IntegralNode IsLocalRing Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]
local notation "K" => FractionRing R
local notation "k" => ResidueField R
local notation "ρ" => IsLocalRing.residue R
local notation "ι" => algebraMap R (FractionRing R)
local notation "B" => RatFunc (FractionRing R)
local notation "Q" => (quotientBase (FractionRing R))

theorem Restriction.base {η ζ c : R} {j : Position} {rev : Bool}
    (h : Restriction η ζ j rev c) (hn : c ≠ 0) (h2 : IsUnit (2 : R)) :
    IsDomain (Chart (c^253)) ∧
    (let := (chartBase K (c^253) rev).toAlgebra
     IsFractionRing (Chart (c^253)) Q) := by
  obtain ⟨_,_,hd,_,_,_,_,_,_,_,_,_,_,_,_,_,frac,_⟩ := h
  have := (hat_normal (c^253) hd (pow_ne_zero _ hn) h2).1
  exact ⟨chart_domain _ hd,frac⟩

def CommonField (π η ζ : R) (j : Position) : Prop :=
  let P := equation (ι η) (ι ζ) j
  let E := AdjoinRoot P
  ∃ h : Irreducible P,
    letI : Fact (Irreducible P) := ⟨h⟩
    IsGalois Q E ∧ Module.finrank Q E = 253 ∧
    FiniteAtlas (smoothing π (Tail.primitive j)) (smoothing π (Tail.fresh j)) E ∧
    (let := ((algebraMap Q E).comp (Branch.base R)).toAlgebra
     (integralClosure R[X] E).toSubring) =
    (let := ((algebraMap B E).comp (Branch.generic R)).toAlgebra
     (integralClosure R[X] E).toSubring)

variable [CharZero R] [CharP (ResidueField R) 23]

structure AuxiliaryModel (π η ζ ξ : R) (j : Position) : Prop where
  localModel : Tail.IntegralModel π η ζ j
  field : CommonField π η ζ j
  primitive : Restriction η ζ j false ((Tail.primitive j).scale π)
  newNode : Restriction η ζ j true ((Tail.fresh j).scale π)
  sections : ∀ s i, Branch.Restriction η ζ j s i
  parameters : ∀ s i,
    let w := Branch.point η ζ j s i
    let d := Branch.scale ζ j s ^ 11
    ∃ e : PowerSeries R ≃+* PowerSeries R, (∀ r, e (PowerSeries.C r) = PowerSeries.C r) ∧
      e PowerSeries.X = (PowerSeries.X + PowerSeries.C w)^11 - PowerSeries.C d ∧
      PowerSeries.constantCoeff (e.symm (PowerSeries.X + PowerSeries.C w)) = w ∧
      ∀ q, e (Branch.translation d q) = Branch.translation w (Polynomial.expand R 11 q)
  transport : Branch.WildAction η ζ ξ j
  order : CentralOrder π η ζ j
  reduction : Residual π η ζ j

set_option maxHeartbeats 1400000 in
theorem auxiliary_model {π η ζ ξ : R} (hπ : Irreducible π)
    (g : GeometricData ι ρ η ζ ξ) (j : Position) (m : Tail.IntegralModel π η ζ j) :
    AuxiliaryModel π η ζ ξ j := by
  have h2 : IsUnit (2 : R) := by
    rw [← residue_ne_zero_iff_isUnit,map_ofNat,← Nat.cast_ofNat (n:=2),
      Ne,CharP.cast_eq_zero_iff (ResidueField R) 23];decide
  have hn (i : Tail) : i.scale π ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have a := compare_node g.eta g.zeta j false (hn (Tail.primitive j)) h2 m.origin.node
  have b := compare_node g.eta g.zeta j true (hn (Tail.fresh j)) h2 m.infinity.node
  have c := central_order hπ g.eta g.zeta g.red_eta g.red_zeta j
  refine ⟨m,?_,a,b,Branch.compare_sections g.eta g.zeta j,
    Branch.completed_parameter g.eta g.zeta j,Branch.wild_action g.eta g.zeta g.xi j,c,residual g.red_zeta c⟩
  obtain ⟨dom,fa⟩ := a.base (hn _) h2
  obtain ⟨dom',fb⟩ := b.base (hn _) h2
  have ha := g.eta.map_of_injective g.inj
  have hb := g.zeta.map_of_injective g.inj
  have hc := g.xi.map_of_injective g.inj
  let E := Central.Cover (ι η) (ι ζ) j
  have h := equation_irreducible ha hb j
  have : Fact (Irreducible (equation (ι η) (ι ζ) j)) := ⟨h⟩
  obtain ⟨gal,deg,_⟩ := generic_cover j ha hb hc
  have : FiniteDimensional Q E := FiniteDimensional.of_finrank_pos (by rw [deg];decide)
  have : IsDomain (Chart (smoothing π (Tail.primitive j))) := dom
  have : IsDomain (Chart (smoothing π (Tail.fresh j))) := dom'
  exact ⟨h,gal,deg,finite_atlas _ _ m.target.primitive.nonzero m.target.fresh.nonzero fa fb E,
    Branch.closure_eq E⟩

end Mathieu.LocalTails.Global
