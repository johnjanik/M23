import M23.Monodromy.Five
import M23.Centralizer
import M23.TensorDescent

/-!
The seed computation sums each actual heptad once. Surjectivity of the
mask enumeration and the cardinality of the Steiner design prove both
coverage and absence of repetitions, independently of the seed values.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Marked
open M23.Native.Marked M23.Data

theorem masks :
    (heptadList.map pts).Nodup ∧ (heptadList.map pts).toFinset = design := by
  classical
  have size : design.card = (heptadList.map pts).length := by
    have h : (design : Set (Finset (Fin 23))) = {s | IsHeptad s} := by
      ext s
      simp [design]
    rw [← Set.ncard_coe_finset,h,ncard_heptads,List.length_map]
    decide +kernel
  have cover : design ⊆ (heptadList.map pts).toFinset := by
    intro s hs
    obtain ⟨m,hm,rfl⟩ := exists_mask_of_isHeptad (Finset.mem_filter.mp hs).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
  have eq := Finset.eq_of_subset_of_card_le cover
    ((List.toFinset_card_le (l := heptadList.map pts)).trans size.ge)
  refine ⟨?_,eq.symm⟩
  rw [← Multiset.coe_nodup,← Multiset.toFinset_card_eq_card_iff_nodup]
  exact (congrArg Finset.card eq.symm).trans size

private theorem mask_points (m : ℕ) :
    (points m).Nodup ∧ (points m).toFinset = pts m := by
  refine ⟨(List.nodup_finRange 23).filter _,?_⟩
  ext j
  simp [points,mem_pts]

variable {K : Type} [Field K] [CharP K 23] (u : K)

private theorem fold_value (l : List Five) (a : Five) :
    value u (l.foldl plus a) = value u a + (l.map (value u)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,value_plus,List.map_cons,List.sum_cons,add_assoc]

variable (hu : u^5 = u+2)
include hu

private theorem block_value (x : Pt → Five) (m : ℕ) (e : Pt) :
    value u (atExp (M23.Native.Marked.block x m) e) = ∑ j ∈ pts m, value u (x j) ^ e.val := by
  obtain ⟨nd,h⟩ := mask_points m
  rw [atExp,M23.Native.Marked.block,Array.getElem?_ofFn,dite_eq_left e.isLt,Option.getD_some,
    ← h,List.sum_toFinset _ nd,fold_value,value_scalar,Nat.cast_zero,zero_add,List.map_map]
  simp only [Function.comp_def,value_power u hu]

private theorem term_value (x : Pt → Five) (m : ℕ) (e : Tuple5) :
    value u (term e (M23.Native.Marked.block x m)) =
      ∏ i, ∑ j ∈ pts m, value u (x j) ^ (e i).val := by
  rw [Fin.prod_univ_five]
  simp only [term,value_times u hu,block_value u hu,mul_assoc]

theorem seed_value (x : Pt → Five) (e : Tuple5) :
    value u (initial (heptadList.map (M23.Native.Marked.block x)) e) =
      ∑ H ∈ design, ∏ i, ∑ j ∈ H, value u (x j) ^ (e i).val := by
  obtain ⟨nd,h⟩ := masks
  rw [initial,fold_value,value_scalar,Nat.cast_zero,zero_add,← h,List.sum_toFinset _ nd]
  simp only [List.map_map,Function.comp_def,term_value u hu]

end Mathieu.LocalTails.Marked
