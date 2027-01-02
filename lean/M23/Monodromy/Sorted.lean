import M23.Monodromy.Data
import M23.MomentRecurrence

/-!
The sparse verifier visits all weakly descending exponent tuples.
Its keys and the mathematical moment are invariant under reordering,
including for tuples with repeated entries.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Series
open M23.Native.Marked

theorem mem_ordered (e : Tuple5) (he : Antitone e) : e ∈ ordered := by
  have mem {a b : Fin 5} (hab : a ≤ b) : e b ∈ below (e a) := by
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (he hab)⟩
  unfold ordered
  refine List.mem_flatMap.mpr ⟨e 0,List.mem_finRange _,?_⟩
  refine List.mem_flatMap.mpr ⟨e 1,mem (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨e 2,mem (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨e 3,mem (by decide),?_⟩
  refine List.mem_map.mpr ⟨e 4,mem (by decide),?_⟩
  funext j
  fin_cases j <;> rfl

theorem key_sort (e : Tuple5) : key (e ∘ Tuple.sortDesc e) = key e := by
  apply congrArg rankList
  exact ((List.mergeSort_perm _ _).trans
    (((Tuple.sortDesc e).ofFn_comp_perm e).trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise'
      (r := (· ≥ ·)) (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)

theorem moment_sort {K : Type} [Field K] (r : Fin 23 → PowerSeries K) (e : Tuple5) :
    moment r (e ∘ Tuple.sortDesc e) = moment r e := by
  unfold moment
  apply Finset.sum_congr rfl
  intro H _
  exact Equiv.prod_comp (Tuple.sortDesc e) (fun i => ∑ j ∈ H, r j ^ (e i).val)

end Mathieu.LocalTails.Series
