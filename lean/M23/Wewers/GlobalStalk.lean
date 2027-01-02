import M23.Wewers.GlobalStalkRange

/-! The stalk of the finite special chart at a marked node is the
pullback of the actual valuation rings with equal residues. Both sides
of the pullback are recovered with their given maps to the function fields. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open Marking Infinity IsLocalRing
namespace Marking
variable {E k : Type} [Field E] [Field k]

theorem Denominators.normalize {A : Subring E} {v : E →+* Fr k}
    (h : Denominators A (valuationSubring v))
    (s : ∀ a : k, ∃ x : valuationSubring v, x.val ∈ A ∧ valueAt v x = a)
    (z : valuationSubring v) :
    ∃ d : valuationSubring v, d.val ∈ A ∧ valueAt v d = 1 ∧ (z*d).val ∈ A := by
  obtain ⟨u,hu,he,hz⟩ := h z
  obtain ⟨y,hy,hv⟩ := s (valueAt v u)⁻¹
  refine ⟨u*y,A.mul_mem hu hy,?_,?_⟩
  · rw [map_mul,hv,mul_inv_cancel₀ (he.map _).ne_zero]
  rw [← mul_assoc]
  exact A.mul_mem hz hy

end Marking

namespace Tail.InfinityChart
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

theorem Aligned.germ_fraction (h : p.Aligned P H F) (b : M23) (z : p.localPair) :
    ∃ y d : p.chart F, d ∈ (p.stalk F b).primeCompl ∧ z * p.germ F b d = p.germ F b y := by
  obtain ⟨u,hu,heu,hzu⟩ := (line_denominators k).normalize
    (fun a => ⟨_,scalarLine_mem a,scalarLine_val a⟩) z.val.1
  obtain ⟨v,hv,hev,hzv⟩ := (p.tail_denominators F).normalize
    (fun a => ⟨_,p.scalarTail_mem a,p.scalarTail_val a⟩) z.val.2
  let d : p.localPair := ⟨(u,v),heu.trans hev.symm⟩
  obtain ⟨a,ha⟩ := h.extend_one b d hu hv
  obtain ⟨y,hy⟩ := h.extend_one b (z*d) hzu hzv
  refine ⟨y,a,?_,by rw [ha,hy]⟩
  change p.germ F b a ∉ maximalIdeal p.localPair
  rw [ha,LocalPair.maximal]
  exact heu.trans_ne one_ne_zero

theorem Aligned.germ_localization (h : p.Aligned P H F) (b : M23) :
    let := (p.germ F b).toAlgebra
    IsLocalization.AtPrime p.localPair (p.stalk F b) := by
  let := (p.germ F b).toAlgebra
  refine ⟨⟨fun y => (p.stalk_unit F b _).mp y.property,fun z => ?_,?_⟩⟩
  · obtain ⟨y,d,hd,e⟩ := h.germ_fraction b z
    exact ⟨(y,⟨d,hd⟩),e⟩
  · intro x y e
    obtain ⟨d,hd,hxy⟩ := h.cancel_germ b e
    exact ⟨⟨d,hd⟩,hxy⟩

def Aligned.stalkEquiv (h : p.Aligned P H F) (b : M23) :
    Localization.AtPrime (p.stalk F b) ≃+* p.localPair :=
  let := (p.germ F b).toAlgebra
  let := h.germ_localization b
  (IsLocalization.algEquiv (p.stalk F b).primeCompl _ _).toRingEquiv

theorem Aligned.stalk_equiv (h : p.Aligned P H F) (b : M23) (x : p.chart F) :
    h.stalkEquiv b (algebraMap _ _ x) = p.germ F b x := by
  let := (p.germ F b).toAlgebra
  have := h.germ_localization b
  exact (IsLocalization.algEquiv (p.stalk F b).primeCompl
    (Localization.AtPrime (p.stalk F b)) p.localPair).commutes x

theorem Aligned.stalk_maximal (h : p.Aligned P H F) (b : M23) : (p.stalk F b).IsMaximal := by
  let f := (valueAt (atZero k)).comp ((LocalPair.L (atZero k) p.v).comp (p.germ F b))
  have he : p.stalk F b = RingHom.ker f := by
    ext x
    exact LocalPair.maximal _ _ _
  rw [he]
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  let z : p.localPair := ⟨(scalarLine c,p.scalarTail c),
    (scalarLine_val c).trans (p.scalarTail_val c).symm⟩
  obtain ⟨y,hy⟩ := h.extend_one b z (scalarLine_mem _) (p.scalarTail_mem _)
  exact ⟨y,by rw [show f y = _ from RingHom.comp_apply _ _ _,RingHom.comp_apply,hy]
              exact scalarLine_val _⟩

end Tail.InfinityChart
end Mathieu.LocalTails
