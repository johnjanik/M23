import M23.Wewers.IntegralSpecialCross
import M23.Wewers.IntegralNodeAxes

/-! The target functions regular on both affine lines and agreeing
in the local pullback give exactly the special fibre of the integral
node. Both parameters are retained by the identification. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Tail.InfinityChart Infinity IntegralNode Polynomial
variable (k : Type) [Field k]
local notation "ι" => algebraMap (Polynomial k) (RatFunc k)
local notation "P" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

private theorem as_polynomial (x : RatFunc k) :
    x ∈ P ↔ ∃ p, ι p = x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,(RatFunc.aeval_X_left_eq_algebraMap p).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p,RatFunc.aeval_X_left_eq_algebraMap p⟩

private theorem value_poly (p : k[X]) (x : valuationSubring (atZero k)) (hx : x.val = ι p) :
    valueAt (atZero k) x = p.coeff 0 := by
  have he : localSeries (atZero k) x = p :=
    inc_inj k ((inc_localSeries _ x).trans (by rw [hx]; exact atZero_poly p))
  rw [valueAt,RingHom.comp_apply,he,← PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe]

theorem polynomial_mem (p q : k[X]) :
    (ι p,ι q) ∈ cross k ↔ p.coeff 0 = q.coeff 0 := by
  constructor
  · rintro ⟨⟨t,e⟩,_⟩
    have hp := value_poly k p (LocalPair.L _ _ t) (congrArg Prod.fst e)
    have hq := value_poly k q (LocalPair.R _ _ t) (congrArg Prod.snd e)
    exact hp.symm.trans (t.property.trans hq)
  · intro h
    let f (p : k[X]) : valuationSubring (atZero k) :=
      ⟨ι p,show integral (atZero k) _ from ⟨_,atZero_poly p⟩⟩
    have e : valueAt (atZero k) (f p) = valueAt (atZero k) (f q) :=
      (value_poly k p _ rfl).trans (h.trans (value_poly k q _ rfl).symm)
    exact ⟨⟨⟨(f p,f q),e⟩,rfl⟩,(as_polynomial k _).mpr ⟨p,rfl⟩,
      (as_polynomial k _).mpr ⟨q,rfl⟩⟩

theorem axis_left : (RatFunc.X,0) ∈ cross k := by
  rw [← RatFunc.algebraMap_X,← map_zero (ι),polynomial_mem]
  simp

theorem axis_right : (0,RatFunc.X) ∈ cross k := by
  rw [← RatFunc.algebraMap_X,← map_zero (ι),polynomial_mem]
  simp

private theorem agree (x : Chart (0 : k)) :
    (central k x).coeff 0 = (outer k x).coeff 0 := by
  have h : (aeval (0 : k)).comp (central k) = (aeval (0 : k)).comp (outer k) := by
    apply IntegralNode.ext <;> simp [central,outer]
  rw [coeff_zero_eq_aeval_zero,coeff_zero_eq_aeval_zero]
  exact DFunLike.congr_fun h x

private def axisMap : Chart (0 : k) →+* cross k :=
  (((ι).comp (central k).toRingHom).prod ((ι).comp (outer k).toRingHom)).codRestrict _
    (fun x => (polynomial_mem k _ _).mpr (agree k x))

private theorem axisMap_bijective : Function.Bijective (axisMap k) := by
  constructor
  · intro x y e
    have hi := IsFractionRing.injective (Polynomial k) (RatFunc k)
    have hc : central k x = central k y := hi (congrArg (fun z => z.val.1) e)
    have ho : outer k x = outer k y := hi (congrArg (fun z => z.val.2) e)
    exact ((axes_fibre k _ _).mpr (agree k y)).unique ⟨hc,ho⟩ ⟨rfl,rfl⟩
  · rintro ⟨⟨x,y⟩,h⟩
    obtain ⟨p,rfl⟩ := (as_polynomial k x).mp h.2.1
    obtain ⟨q,rfl⟩ := (as_polynomial k y).mp h.2.2
    obtain ⟨a,⟨hp,hq⟩,_⟩ := (axes_fibre k p q).mpr ((polynomial_mem k p q).mp h)
    exact ⟨a,Subtype.ext (Prod.ext (congrArg (ι) hp) (congrArg (ι) hq))⟩

def cross_equiv : Chart (0 : k) ≃+* cross k :=
  RingEquiv.ofBijective _ (axisMap_bijective k)

theorem cross_equiv_apply (a : Chart (0 : k)) :
    (cross_equiv k a).val = (ι (central k a),ι (outer k a)) := rfl

theorem cross_equiv_u : (cross_equiv k (u 0)).val = (RatFunc.X,0) := by
  rw [cross_equiv_apply,central,outer,point_u,point_u,RatFunc.algebraMap_X,map_zero]

theorem cross_equiv_v : (cross_equiv k (v 0)).val = (0,RatFunc.X) := by
  rw [cross_equiv_apply,central,outer,point_v,point_v,RatFunc.algebraMap_X,map_zero]

end Mathieu.LocalTails.Marking
