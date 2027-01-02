import M23.Wewers.IntegralSpecialAxis
import M23.Wewers.IntegralSpecialReciprocal
import M23.Wewers.IntegralSpecialRight

/-! Both overlaps are localizations of the same finite, equivariant
map, at the images of the actual two target axes. The central overlap
works for any section of the coset projection. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23]
    (p : i.InfinityChart k) (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

def leftAxis (k : Type) [Field k] : cross k := ⟨_,axis_left k⟩
def rightAxis (k : Type) [Field k] : cross k := ⟨_,axis_right k⟩

theorem representatives : ∃ r : Centre → M23, ∀ c, QuotientGroup.mk (r c) = c :=
  ⟨fun c ↦ c.out,fun c ↦ Quotient.out_eq' c⟩

def TailOpen (t : p.chart F) : Prop :=
  let := (Affine.chart i (AlgEquiv.refl (R := k))).toAlgebra
  let B := integralClosure (Polynomial k) (i.Closure k)
  let r := algebraMap (Polynomial k) B Polynomial.X
  let S := Localization.Away r
  ∃ e : Localization.Away t ≃+* S, ∃ g : S →+* i.Closure k, Function.Injective g ∧
    (∀ b : B, g (algebraMap B S b) = b.val) ∧
    (∀ b : p.chart F, g (e (algebraMap (p.chart F) _ b)) = b.val.2.val) ∧
    e (algebraMap (p.chart F) _ t) = IsLocalization.Away.invSelf r

def CentralOpen (t : p.chart F) : Prop :=
  ∀ r : Centre → M23, (∀ c, QuotientGroup.mk (r c) = c) →
    ∃ e : Localization.Away t ≃+* laurent k,
      ∀ x : p.chart F, ∀ c, (e (algebraMap _ _ x)).val c = (x.val.1 (r c)).val

def Atlas : Prop :=
  ∃ l : cross k →+* p.chart F, Function.Injective l ∧ l.Finite ∧
    (∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) ∧
    (∀ g x, p.chartAction F g (l x) = l x) ∧
    p.TailOpen F (l (rightAxis k)) ∧
    (∃ r : Centre → M23, ∀ c, QuotientGroup.mk (r c) = c) ∧
    p.CentralOpen F (l (leftAxis k))

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.atlas (h : p.Aligned P H F) : p.Atlas F := by
  obtain ⟨l,hi,hf,he,ha⟩ := h.finite_chart
  refine ⟨l,hi,hf,he,ha,?_,representatives,?_⟩
  · apply p.glue_right F
    · rw [he]
      change (fun _ : M23 => polyPower k 0) = 0
      rw [map_zero]
      rfl
    · rw [he]
      change algebraMap (RatFunc k) (i.Closure k) (invert k RatFunc.X) = _
      rw [invert_X]
  · intro r hr
    apply h.centre_equiv r hr
    · rw [he]
      exact map_zero (Affine.toDisk i k)
    · intro b
      rw [he]
      exact power_X k

end Mathieu.LocalTails.Tail.InfinityChart
