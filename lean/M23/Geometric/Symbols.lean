import M23.Frobenius
import M23.FramedLifts

/-!
Seven simultaneous residual symbols. The slot numbers in this module
refer to local choices and have no relation to the row numbers in Table 1.
-/
set_option autoImplicit false
namespace M23Audit.Chart
open Mathieu.LocalTails
noncomputable section

def I : Equiv.Perm (Fin 7) := Equiv.swap 3 4 * Equiv.swap 5 6
def F : Equiv.Perm (Fin 7) := Equiv.swap 1 2 * Equiv.swap 3 5 * Equiv.swap 4 6

variable {k : Type*} [Field k]

def symbols (i : k) : Fin 7 → k × k :=
  ![(0,0), (9*i,0), (-(9*i),0), (8*i,11*(1-i)), (8*i,-(11*(1-i))),
    (-(8*i),11*(1+i)), (-(8*i),-(11*(1+i)))]

variable [CharP k 23]

theorem pzero : (23:k) = 0 := by simpa using CharP.cast_eq_zero k 23

theorem in_list {i y z : k} (hi : i^2 = -1)
    (h : (y = 0 ∧ z = 0) ∨ (y^2 = 11 ∧ z = 0) ∨ (y^2 = 5 ∧ z^2 = -13*y)) :
    ∃ j, (y,z) = symbols i j := by
  have p : (23:k) = 0 := pzero
  rcases h with ⟨rfl,rfl⟩ | ⟨hy,rfl⟩ | ⟨hy,hz⟩
  · exact ⟨0,rfl⟩
  · have eq : y^2 = (9*i)^2 := by linear_combination hy - 81 * hi + 4 * p
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with rfl | rfl
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · have eq : y^2 = (8*i)^2 := by linear_combination hy - 64 * hi + 3 * p
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with rfl | rfl
    · have a : z^2 = (11*(1-i))^2 := by linear_combination hz - 121 * hi + 6 * i * p
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ a with rfl | rfl
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    · have a : z^2 = (11*(1+i))^2 := by linear_combination hz - 121 * hi - 6 * i * p
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ a with rfl | rfl
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩

omit [CharP k 23] in
theorem inertia_list (i : k) (j : Fin 7) :
    ((symbols i j).1, -(symbols i j).2) = symbols i (I j) := by
  fin_cases j <;> simp [I, symbols, Equiv.swap_apply_def]

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem frob_list {i : k} (hi : i^2 = -1) (j : Fin 7) :
    ((symbols i j).1 ^ 23, (symbols i j).2 ^ 23) = symbols i (F j) := by
  let f := frobenius k 23
  have a : f i = -i := by
    change i^23 = -i
    rw [show 23 = 2*11+1 by decide, pow_succ, pow_mul, hi]
    norm_num
  have b : (f (symbols i j).1, f (symbols i j).2) = symbols i (F j) := by
    fin_cases j <;> simp [symbols,F,Equiv.swap_apply_def,map_ofNat,a,sub_eq_add_neg]
  exact b
end
end M23Audit.Chart
