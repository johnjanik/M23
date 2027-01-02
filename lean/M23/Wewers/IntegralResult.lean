import M23.Wewers.IntegralBranch
import M23.Wewers.IntegralCentralFibre
import M23.Wewers.IntegralDVRFraction
import M23.Wewers.IntegralMatchCompletion
import M23.Wewers.IntegralMatchPointed
import M23.Wewers.IntegralNodeGlobal
import M23.Wewers.IntegralNormalization
import M23.Wewers.IntegralPoles

/-! Simultaneous construction for all five positions over one complete
DVR. Normalizations are local. The global special source curve and the
comparison on the punctured formal boundary are separate questions. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Central IsLocalRing Polynomial M23.Kit M23.Data
open scoped IntermediateField

section
variable {k : Type} [Field k] [CharP k 23]

structure CentralReduction (ζ : k) (j : Position) : Prop where
  parameter : ∃ e : Central.Cover 2 ζ j ≃ₐ[k] RatFunc k,
    e (AdjoinRoot.of (equation 2 ζ j) RatFunc.X) = RatFunc.X^23 ∧
    e (AdjoinRoot.root (equation 2 ζ j)) = reducedY ζ j ∧
    e (AdjoinRoot.of (equation 2 ζ j) (RatFunc.X^11)) = RatFunc.X^253 ∧
    Module.finrank k⟮(RatFunc.X : RatFunc k)^253⟯ (RatFunc k) = 253
  logarithmic : let f := ratio (11-jump j) 2 (location ζ (flip j))
                f ≠ 0 ∧ coordinateDerivative k f / f = omegaAt (RatFunc.C (location ζ j)) j RatFunc.X
  character : ∀ x, omegaAt (location ζ j) j (2*x) * 2 = 2^(jump j) * omegaAt (location ζ j) j x
  orders : OrderAtZero (omegaAt (location ζ j) j) (jump j-1) ∧
    OrderAtZero (fun x => omegaAt (location ζ j) j x⁻¹ * (-(x^2)⁻¹)) (22-jump j-1)
  poles : ∀ l : Fin 11, let m := Central.n (11-jump j) l
                        simpleResidue (location ζ j) j (z l) m ∧
                        simpleResidue (location ζ j) j (location ζ (flip j)*z l) (-m) ∧
                        ConjClasses.mk (G₂^m) = C23A ∧ ConjClasses.mk (G₂^m)⁻¹ = C23B ∧ C23A ≠ C23B

theorem central_reduction {ζ : k} (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    CentralReduction ζ j :=
  ⟨reduced_central_map hz j,actual_dlog hz j,fun x => omega_character _ x j,
    order_witnesses hz j,signed_residues hz j⟩
end

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) 23]
    [IsAlgClosed (ResidueField R)]
local notation "ρ" => IsLocalRing.residue R
local notation "ι" => algebraMap R (FractionRing R)

structure IntegralAttachment (i : Tail) (π η b : R) : Prop where
  attachment : i.Attachment ρ η b
  common : (i.scale π)^i.conductor = π^840
  equation : ∃ D L, i.Transform η b (i.scale π) ρ D L
  node : IntegralNode.Normalized i η b (i.scale π)

structure IntegralModel (π η ζ : R) (j : Position) : Prop where
  target : IntegralNode.Marked π (ζ^exponent j) j
  degree : Module.finrank R[X] (AffineCover X (C η) (C ζ) j) = 253
  branches : ∀ bottom l, Branch.Normalized (Branch.sectionRHS η ζ j bottom l)
  central : CentralReduction (ρ ζ) j
  origin : (primitive j).IntegralAttachment π η (ζ^exponent j)
  infinity : (fresh j).IntegralAttachment π η (ζ^exponent (flip j))
  charts : let b := location (ι ζ) j
           let r := location (ι ζ) (flip j)
           (∀ x, value (11-jump j) (ι η) r x =
             (b^4)^23 * (primitive j).normalized (ι η) b x) ∧
           ∀ x, x ≠ 0 → value (11-jump j) (ι η) r x⁻¹ = (fresh j).normalized (ι η) r x

theorem model_at {π η ζ ξ : R} (hπ : Irreducible π) (he : π^18480 = -23)
    (g : GeometricData ι ρ η ζ ξ) (j : Position) : IntegralModel π η ζ j := by
  have hn (l : Position) : ρ (ζ^exponent l) ≠ 1 := by
    rw [map_pow]; exact (location_signature g.red_zeta l).1
  have hb : IsUnit (ζ^exponent j-1) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_one,sub_ne_zero]; exact hn j
  have hu : IsUnit (ζ^exponent j) := g.zeta.isUnit (by decide) |>.pow _
  have h2 : IsUnit (2 : R) := by
    rw [← residue_ne_zero_iff_isUnit,map_ofNat,← Nat.cast_ofNat (n:=2),
      Ne,CharP.cast_eq_zero_iff (ResidueField R) 23];decide
  have side (l : Position) (i : Tail) (hi : i.delta = 11-jump l)
      (ha : i.Attachment ρ η (ζ^exponent l)) : i.IntegralAttachment π η (ζ^exponent l) := by
    have hc : (ζ^exponent l)^i.delta = 1 := by
      obtain ⟨a,ha'⟩ := (show ∀ t, 12 ∣ exponent t * (11 - jump t) by decide) l
      rw [hi,← pow_mul,ha',pow_mul,g.zeta.pow_eq_one,one_pow]
    exact ⟨ha,i.same_wild_scale π,exact_transform he g.label g.zeta g.red_zeta l i hi,
      IntegralNode.normalize (IntegralNode.cover i g.label hc (hn l) (i.scale_power he))
        (pow_ne_zero _ hπ.ne_zero) h2⟩
  obtain ⟨hp,hf⟩ := attachments g j
  exact ⟨IntegralNode.target π _ j hπ hu hb,(affine_line η ζ j).2.2,
    Branch.normalized_sections g.eta g.zeta j,central_reduction g.red_zeta j,
    side j _ ((show ∀ l, (primitive l).delta = 11-jump l by decide) j) hp,
    side (flip j) _ ((show ∀ l, (fresh l).delta = 11-jump (flip l) by decide) j) hf,
    marked_charts g j⟩

/-- All five positions share the marked roots, the residue map and
the same uniformizer. There is no supplied system of local covers. -/
theorem integral_models (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (_ : IsLocalRing A)
      (_ : IsDiscreteValuationRing A) (_ : IsAdicComplete (maximalIdeal A) A)
      (_ : CharP (ResidueField A) 23) (_ : IsAlgClosed (ResidueField A)),
      ∃ π η ζ ξ : A, maximalIdeal A = Ideal.span {π} ∧ π^18480 = -23 ∧
        Nonempty (ResidueField A ≃+* k) ∧
        GeometricData (algebraMap A (FractionRing A)) (IsLocalRing.residue A) η ζ ξ ∧
        ∀ j : Position, IntegralModel π η ζ j := by
  obtain ⟨A,cr,dom,h0,loc,dvr,compl,h23,alg,π,η,ζ,ξ,hm,he,hη,hd,hζ,hξ,hs,e⟩ := integral_dvr k
  have g := geometric_data _ (IsLocalRing.residue A) (IsFractionRing.injective A (FractionRing A))
    hη hd hζ hξ (fun h hh => ⟨_,hs h hh⟩)
  exact ⟨A,cr,dom,h0,loc,dvr,compl,h23,alg,π,η,ζ,ξ,hm,he,e,g,
    model_at ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hm) he g⟩

end Mathieu.LocalTails.Tail
