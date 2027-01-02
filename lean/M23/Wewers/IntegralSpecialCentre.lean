import M23.Wewers.IntegralSpecialChart
import M23.Wewers.IntegralSpecialLeft

/-! The open over the punctured central line. Evaluating on one
representative of each component gives an embedding of the localization.
Its image consists of Laurent polynomials with a common denominator. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "K" => RatFunc k

theorem Aligned.determine (h : p.Aligned P H F) (r : Centre → M23)
    (hr : ∀ c, QuotientGroup.mk (r c) = c) {x y : p.chart F}
    (hl : ∀ c, (x.val.1 (r c)).val = (y.val.1 (r c)).val)
    (ht : x.val.2 = y.val.2) : x = y := by
  obtain ⟨u,hu⟩ := x.property
  obtain ⟨v,hv⟩ := y.property
  have eq : u.val = v.val := by
    apply (h.eval_bijective r hr).1
    funext c
    change u.val.val (r c) = v.val.val (r c)
    apply Node.ext
    · apply inc_inj k
      exact (hu _).1.symm.trans ((congrArg (atZero k) (hl c)).trans (hv _).1)
    · apply inc_inj k
      rw [← (hu _).2,← (hv _).2,ht]
  refine Subtype.ext (Prod.ext (funext fun b => Subtype.ext ?_) ht)
  apply (atZero k).injective
  rw [(hu b).1,(hv b).1,eq]

def evaluateCentre (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) (r : Centre → M23) :
    p.chart F →+* (Centre → K) where
  toFun x c := (x.val.1 (r c)).val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem Aligned.centre_localization (h : p.Aligned P H F) (r : Centre → M23)
    (hr : ∀ c, QuotientGroup.mk (r c) = c) (t : p.chart F)
    (hzero : t.val.2 = 0) (hpow : ∀ b, (t.val.1 b).val = RatFunc.X^253) :
    ∃ l : Localization.Away t →+* (Centre → K), Function.Injective l ∧
      (∀ x : p.chart F, ∀ c, l (algebraMap _ _ x) c = (x.val.1 (r c)).val) ∧
      Set.range l = {f | ∃ n : ℕ, ∀ c, RatFunc.X^n * f c ∈ A} := by
  let T := Localization.Away t
  have hu : IsUnit (p.evaluateCentre F r t) := by
    apply Pi.isUnit_iff.mpr
    intro c
    change IsUnit (t.val.1 (r c)).val
    rw [hpow]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)
  let l : T →+* (Centre → K) := IsLocalization.Away.lift t hu
  have hl (x : p.chart F) : l (algebraMap _ _ x) = p.evaluateCentre F r x :=
    IsLocalization.Away.lift_eq t hu _
  have e (x : p.chart F) (c : Centre) :
      l (algebraMap _ _ x) c = (x.val.1 (r c)).val := congrFun (hl x) c
  have et (c : Centre) : l (algebraMap _ _ t) c = RatFunc.X^253 := (e _ _).trans (hpow _)
  refine ⟨l,?_,e,?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers t) l).mpr
    intro x y
    refine ⟨congrArg l,fun he => ?_⟩
    have eq : t*x = t*y := by
      apply h.determine r hr
      · intro c
        change (t.val.1 (r c)).val * (x.val.1 (r c)).val =
          (t.val.1 (r c)).val * (y.val.1 (r c)).val
        rw [← e x,← e y,he]
      · change t.val.2 * x.val.2 = t.val.2 * y.val.2
        rw [hzero,zero_mul,zero_mul]
    exact (IsLocalization.eq_iff_exists (Submonoid.powers t) _).mpr
      ⟨⟨t,Submonoid.mem_powers _⟩,eq⟩
  ext f
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj t y
    have h' := congrArg l hx
    rw [map_mul,map_pow] at h'
    refine ⟨253*n,fun c => ?_⟩
    have hc := congrFun h' c
    rw [Pi.mul_apply,Pi.pow_apply,et,e,← pow_mul,mul_comm] at hc
    rw [hc]
    exact (x.val.1 _).property
  rintro ⟨n,hn⟩
  have hm (c : Centre) : RatFunc.X^(253*n) * f c ∈ A := by
    rw [show 253*n = 252*n+n by omega,pow_add,mul_assoc]
    exact (A).mul_mem ((A).pow_mem (Algebra.self_mem_adjoin_singleton _ _) _) (hn c)
  let z : Centre → A := fun c => ⟨_,hm c⟩
  obtain ⟨a,ha,hz⟩ := h.extend_left r hr z
  let x : p.chart F := ⟨(a,0),hz⟩
  let s : T := IsLocalization.Away.invSelf t
  have hs (c : Centre) : RatFunc.X^253 * l s c = 1 := by
    rw [← et c,← Pi.mul_apply,← map_mul,IsLocalization.Away.mul_invSelf,map_one]
    rfl
  refine ⟨algebraMap _ _ x * s^(n+1),?_⟩
  funext c
  rw [map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,e]
  change (a (r c)).val * l s c ^ (n+1) = _
  rw [ha,show (z c).val = RatFunc.X^(253*n) * f c from rfl,pow_mul,
    ← mul_assoc,← pow_succ',mul_comm _ (f c),mul_assoc,← mul_pow,hs,one_pow,mul_one]

end Mathieu.LocalTails.Tail.InfinityChart
