import M23.Monodromy.Five
import M23.Wewers.TailClosure

/-!
The four ordered fibres. Check the equations and distinctness before
using any tensor data. A product of differences is tested for invertibility
in the five-coordinate arithmetic, so no choice of root of u^5-u-2
can collapse the labelling.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Tail
open M23.Native.Marked Marked Polynomial

def evaluate (x : Five) : Tail → Five
  | prim7 => times (power (plus (power x 8) (times (scalar 17) x)) 2)
      (plus (power x 7) (scalar 12))
  | prim8 => times (plus (power x 3) x)
      (power (times (power (plus (plus (power x 4) (times (scalar 6) (power x 2))) (scalar 4)) 2)
        (plus (power x 2) (scalar 22))) 2)
  | new14 => times (plus (power x 7) (scalar 1))
      (power (plus (power x 8) (times (scalar 11) x)) 2)
  | new15 => times (plus (power x 5) (scalar 17))
      (power (plus (power x 6) (times (scalar 2) x)) 3)

variable (i : Tail)

def differences : List Five := (List.finRange 23).flatMap fun j =>
  ((List.finRange 23).filter (fun l => decide (j ≠ l))).map fun l =>
    plus (i.centrePoint j) (times (scalar 22) (i.centrePoint l))

def discriminant := i.differences.foldr times (scalar 1)

private def sq (x : Five) := times x x

private def binaryPower (x : Five) : Nat → Five
  | 0 => scalar 1
  | n+1 => times (sq (binaryPower x ((n+1)/2))) (if (n+1)%2 = 1 then x else scalar 1)
termination_by n => n

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem centre_equations : ∀ j, evaluate (i.centrePoint j) i = scalar i.centreValue := by
  cases i <;> decide +kernel

theorem discriminant_unit :
    ∃ y, times i.discriminant y = scalar 1 := by
  refine ⟨binaryPower i.discriminant 6436341, ?_⟩
  cases i <;> decide +kernel

variable {K : Type} [Field K] [CharP K 23] (u : K) (hu : u^5 = u+2)
include hu

omit hu in
private theorem negOne : value u (scalar 22) = -1 := by
  rw [value_scalar, ← add_eq_zero_iff_eq_neg]
  convert CharP.cast_eq_zero K 23 using 1
  norm_num

theorem centre_root (j : Pt) : (i.prodQ K).eval (value u (i.centrePoint j)) = i.centreValue := by
  have h := congrArg (value u) (i.centre_equations j)
  cases i <;> simp only [evaluate,value_times u hu,value_power u hu,value_plus,negOne u,
    value_scalar,Nat.cast_ofNat] at h <;>
    simpa [prodQ,Q,H,n,eval_ofNat,sub_eq_add_neg] using h

theorem centre_separate : Function.Injective (fun j => value u (i.centrePoint j)) := by
  have aux (l : List Five) (h : (0 : K) ∈ l.map (value u)) :
      value u (l.foldr times (scalar 1)) = 0 := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
      rw [List.foldr_cons,value_times u hu]
      rw [List.map_cons,List.mem_cons] at h
      exact mul_eq_zero.mpr (h.imp Eq.symm ih)
  intro j l he
  change value u (i.centrePoint j) = value u (i.centrePoint l) at he
  by_contra hne
  have h : value u i.discriminant = 0 := by
    apply aux
    refine List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr
      ⟨l,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hne⟩,rfl⟩⟩,?_⟩
    rw [value_plus,value_times u hu,negOne u,neg_one_mul,he,add_neg_cancel]
  obtain ⟨y,hy⟩ := i.discriminant_unit
  have eq := congrArg (value u) hy
  rw [value_times u hu,h,zero_mul,value_scalar,Nat.cast_one] at eq
  exact zero_ne_one eq

end Mathieu.LocalTails.Tail
