import M23.Wewers.GlobalQuotientPair
import M23.Wewers.IntegralSpecialAxis

/-! The marked crossing as a quotient followed by a purely inseparable
map. The fixed ring consists exactly of pairs in k[z^11] and k[1/T]
with equal residues. The given map uses z^253. Every fixed element has
its 23rd power in the pullback, whereas (z^11,0) itself is missing. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "B" => Algebra.adjoin k {(RatFunc.X : RatFunc k)^11}

structure MarkedQuotient : Prop where
  invariants : ∀ x : p.chart F, (∀ g, p.chartAction F g x = x) ↔
    ∃ a b : A, a.val ∈ B ∧ x.val = (fun _ => a,Affine.toDisk i k b)
  residues : ∀ a b : A, a.val ∈ B →
    ((fun _ => a,Affine.toDisk i k b) ∈ p.chart F ↔ axisValue k a = axisValue k b)
  comparison : ∀ (l : cross k →+* p.chart F),
    (∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) →
    (∀ x, (∀ g, p.chartAction F g x = x) → x^23 ∈ l.range) ∧
    ∃ x, (∀ g, p.chartAction F g x = x) ∧ x ∉ l.range ∧
      (∀ c, (x.val.1 c).val = RatFunc.X^11) ∧ x.val.2 = 0

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.quotient (h : p.Aligned P H F) : p.MarkedQuotient F := by
  refine ⟨p.chart_fixed F,h.invariant_pair,fun l hl => ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨a,b,ha,e⟩ := (p.chart_fixed F x).mp hx
    obtain ⟨c,hc⟩ := (polyPower_range _).mp (central_pure a.val ha)
    have hc' : polyPower k c = a^23 := Subtype.ext hc
    have hr := (h.invariant_pair a b ha).mp (show (fun _ => a,Affine.toDisk i k b) ∈ p.chart F
      from e ▸ x.property)
    have er : axisValue k c = axisValue k (b^23) := by
      rw [← origin_power c,hc',map_pow,map_pow,hr]
    let w : cross k := ⟨(c.val,(b^23).val),
      ⟨⟨(onLine k c,onLine k (b^23)),er⟩,rfl⟩,c.property,(b^23).property⟩
    refine ⟨w,Subtype.ext ?_⟩
    change (l w).val = x.val ^ 23
    rw [hl,e]
    exact Prod.ext (funext fun _ => hc') (map_pow (Affine.toDisk i k) b 23)
  · let a : A := ⟨RatFunc.X^11,(A).pow_mem (Algebra.self_mem_adjoin_singleton k _) _⟩
    have ha : a.val ∈ B := Algebra.self_mem_adjoin_singleton k _
    have ea : axisValue k a = 0 := by
      have hz : (a.val,(0 : RatFunc k)) ∈ cross k := by
        have he := (cross k).pow_mem (axis_left k) 11
        change (RatFunc.X^11,(0 : RatFunc k)^11) ∈ cross k at he
        rw [zero_pow (by decide : 11 ≠ 0)] at he
        exact he
      obtain ⟨⟨z,hz⟩,_⟩ := hz
      have el : LocalPair.L _ _ z = onLine k a := Subtype.ext (congrArg Prod.fst hz)
      have er : LocalPair.R _ _ z = 0 := Subtype.ext (congrArg Prod.snd hz)
      change valueAt (atZero k) (onLine k a) = 0
      rw [← el,show valueAt _ (LocalPair.L _ _ z) = valueAt _ (LocalPair.R _ _ z)
        from z.property,er,map_zero]
    let x : p.chart F := ⟨(fun _ => a,Affine.toDisk i k 0),
      (h.invariant_pair a 0 ha).mpr (ea.trans (map_zero _).symm)⟩
    refine ⟨x,(p.chart_fixed F x).mpr ⟨a,0,ha,rfl⟩,?_,fun _ => rfl,map_zero _⟩
    rintro ⟨z,hz⟩
    apply central_strict (k:=k)
    apply (polyPower_range _).mpr
    refine ⟨left k z,?_⟩
    have e := congrArg (fun y : p.chart F => (y.val.1 1).val) hz
    rw [hl] at e
    exact e

end Mathieu.LocalTails.Tail.InfinityChart
