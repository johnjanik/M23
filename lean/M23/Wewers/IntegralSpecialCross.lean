import M23.Wewers.IntegralJoint

/-! Polynomial functions on the two affine axes with their values
identified at the origin. Either restriction has a diagonal section. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Tail.InfinityChart Infinity
variable (k : Type) [Field k]

local notation "P" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

def cross : Subring (RatFunc k × RatFunc k) :=
  (baseFunctions k).range ⊓ (P).toSubring.prod (P).toSubring

def left : cross k →+* P where
  toFun x := ⟨x.val.1,x.property.2.1⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def right : cross k →+* P where
  toFun x := ⟨x.val.2,x.property.2.2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem diagonal_mem (x : P) : (x.val,x.val) ∈ cross k := by
  obtain ⟨x,hx⟩ := x
  refine ⟨?_,hx,hx⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p,hp⟩ := hx
  change Polynomial.aeval RatFunc.X p = x at hp
  have he : atZero k x = inc k (p : PowerSeries k) := by
    rw [← hp,RatFunc.aeval_X_left_eq_algebraMap]
    exact atZero_poly p
  let u : valuationSubring (atZero k) :=
    ⟨x,show integral (atZero k) x from ⟨_,he⟩⟩
  exact ⟨⟨(u,u),rfl⟩,rfl⟩

def diagonal : P →+* cross k where
  toFun x := ⟨(x.val,x.val),diagonal_mem k x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem left_surjective : Function.Surjective (left k) := fun x ↦ ⟨diagonal k x,rfl⟩
theorem right_surjective : Function.Surjective (right k) := fun x ↦ ⟨diagonal k x,rfl⟩

end Mathieu.LocalTails.Marking
