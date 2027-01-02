import M23.Monodromy.IntegralResult
import M23.Wewers.GlobalValuative

/-! All five positions over one DVR. Both pointings in the special
atlas come from the existing moment certificate. The normalization,
the comparisons and the verification given these pointings are
independent of compiled evaluation. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open IsLocalRing Central

theorem global_models (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (_ : IsLocalRing A)
      (_ : IsDiscreteValuationRing A) (_ : IsAdicComplete (maximalIdeal A) A)
      (_ : CharP (ResidueField A) 23) (_ : IsAlgClosed (ResidueField A)),
      ∃ π η ζ ξ : A, maximalIdeal A = Ideal.span {π} ∧ π^18480 = -23 ∧
        Nonempty (ResidueField A ≃+* k) ∧
        GeometricData (algebraMap A (FractionRing A)) (IsLocalRing.residue A) η ζ ξ ∧
        ∀ j : Position, Global.AuxiliaryModel π η ζ ξ j ∧
          GlobalPointed (ResidueField A) j ∧ Branch.LabelledAction η ζ ξ j := by
  obtain ⟨A,cr,dom,h0,loc,dvr,compl,h23,alg,π,η,ζ,ξ,hm,he,e,g,M⟩ := integral_models k
  have hπ := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hm
  refine ⟨A,cr,dom,h0,loc,dvr,compl,h23,alg,π,η,ζ,ξ,hm,he,e,g,?_⟩
  intro j
  have aux := Global.auxiliary_model hπ g j (M j)
  obtain ⟨_,_,_,_,f,_,hp,_⟩ := (primitive j).labelled_inertia (ResidueField A)
  obtain ⟨_,_,_,_,f',_,hq,_⟩ := (fresh j).labelled_inertia (ResidueField A)
  have pointed := global_pointed (hp.pointed_primitive f) (hq.pointed_fresh f')
  refine ⟨aux,pointed,Branch.labelled_action g.eta g.xi ?_ aux.transport⟩
  obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := pointed
  exact a.semidirect.2.2

end Mathieu.LocalTails.Tail
