import M23.Monodromy.Infinity
import M23.Wewers.IntegralSpecial

/-! Supply both pointed Mathieu identifications in the residue field
of the constructed ring. This is the sole step here using the compiled
finite moment calculation. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open IsLocalRing Central

theorem special_models (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (_ : IsLocalRing A)
      (_ : IsDiscreteValuationRing A) (_ : IsAdicComplete (maximalIdeal A) A)
      (_ : CharP (ResidueField A) 23) (_ : IsAlgClosed (ResidueField A)),
      ∃ π η ζ ξ : A, maximalIdeal A = Ideal.span {π} ∧ π^18480 = -23 ∧
        Nonempty (ResidueField A ≃+* k) ∧
        GeometricData (algebraMap A (FractionRing A)) (IsLocalRing.residue A) η ζ ξ ∧
        ∀ j : Position, IntegralModel π η ζ j ∧ SpecialMap (ResidueField A) j := by
  obtain ⟨A,cr,dom,h0,loc,dvr,compl,h23,alg,π,η,ζ,ξ,hm,he,e,g,M⟩ := integral_models k
  refine ⟨A,cr,dom,h0,loc,dvr,compl,h23,alg,π,η,ζ,ξ,hm,he,e,g,fun j => ⟨M j,?_⟩⟩
  obtain ⟨_,_,_,_,f,_,hp,_⟩ := (primitive j).labelled_inertia (ResidueField A)
  obtain ⟨_,_,_,_,f',_,hq,_⟩ := (fresh j).labelled_inertia (ResidueField A)
  exact special_map (hp.pointed_primitive f) (hq.pointed_fresh f')

end Mathieu.LocalTails.Tail
