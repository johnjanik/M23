import M23.Monodromy.Sorted
import M23.Monodromy.Points

/-! Negative control. The transposition keeps all root equations and
distinctness but fails the very first positive equal-exponent seed. -/
set_option autoImplicit false
namespace Mathieu.LocalTails.Tail
open M23.Native.Marked Marked Series

def swapped (j : Pt) := prim7.centrePoint (Equiv.swap (0 : Pt) 1 j)

theorem swapped_roots (K : Type) [Field K] [CharP K 23] (u : K) (hu : u^5 = u+2) :
    Function.Injective (fun j => value u (swapped j)) ∧
    ∀ j, (prim7.prodQ K).eval (value u (swapped j)) = prim7.centreValue :=
  ⟨(prim7.centre_separate u hu).comp (Equiv.swap 0 1).injective,
    fun j => prim7.centre_root u hu (Equiv.swap 0 1 j)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem swapped_seed :
    (initial (M23.Data.heptadList.map (M23.Native.Marked.block swapped)) (fun _ => 1)).b = 20 := by
  decide +kernel

private theorem nonscalar_fails (x : Pt → Five) (t : Nat) (A B : M23.Native.Marked.Matrix)
    (bad : (initial (M23.Data.heptadList.map (M23.Native.Marked.block x)) (fun _ => 1)).b = 20) :
    check M23.Data.heptadList x t A B = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold check at h
  dsimp only at h
  have h₀ := (Bool.and_eq_true_iff.mp h).1
  rw [List.all_eq_true] at h₀
  let e : Tuple5 := fun _ => 1
  have hx := h₀ _ (List.mem_map.mpr ⟨e,mem_ordered e antitone_const,rfl⟩)
  simp only [decide_eq_true_eq] at hx
  have he := congrArg Five.b hx
  exact (by decide : (20 : Nat) ≠ 0) (bad.symm.trans he)

theorem swapped_fails :
    check M23.Data.heptadList swapped prim7.centreValue
      prim7.remainderMatrix prim7.quotientMatrix = false :=
  nonscalar_fails _ _ _ _ swapped_seed

end Mathieu.LocalTails.Tail
