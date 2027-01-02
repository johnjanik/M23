import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Two elementary transfers of adic completeness used for the tame
ramified coefficient extension. A finite basis allows coefficientwise
limits. Passing from a power of the maximal ideal to that ideal amounts
to taking a cofinal subsequence. -/
set_option autoImplicit false
namespace Mathieu.LocalTails.Central.RamifiedBase
open Module

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

private theorem coord_mem {ι : Type*} (b : Basis ι A M) (i : ι) (J : Ideal A)
    {x y : M} (h : x ≡ y [SMOD (J • ⊤ : Submodule A M)]) :
    b.coord i x ≡ b.coord i y [SMOD (J • ⊤ : Submodule A A)] :=
  SModEq.mono (Submodule.map_le_iff_le_comap.mpr
    (Submodule.smul_top_le_comap_smul_top J (b.coord i))) (h.map _)

theorem complete_basis {ι : Type*} [Fintype ι] (b : Basis ι A M)
    (I : Ideal A) [IsAdicComplete I A] : IsAdicComplete I M where
  haus' x hx := by
    apply b.equivFun.injective
    funext i
    rw [map_zero,Pi.zero_apply]
    apply IsHausdorff.haus' (I := I)
    intro n
    simpa only [map_zero,Basis.coord_apply,Basis.equivFun_apply] using
      coord_mem b i _ (hx n)
  prec' f hf := by
    have conv (i : ι) := IsPrecomplete.prec' (I := I) (fun n => b.coord i (f n))
      (fun h => coord_mem b i _ (hf h))
    choose l hl using conv
    refine ⟨b.equivFun.symm l, fun n => ?_⟩
    rw [SModEq.sub_mem, ← b.sum_repr (f n), b.equivFun_symm_apply, ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [← sub_smul]
    have h := hl i n
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Basis.coord_apply] at h
    exact Submodule.smul_mem_smul h Submodule.mem_top

theorem complete_of_pow (I : Ideal A) {e : ℕ} (he : 0 < e)
    [IsAdicComplete (I ^ e) M] : IsAdicComplete I M where
  haus' x hx := IsHausdorff.haus' (I := I^e) x fun n => by rw [← pow_mul]; exact hx _
  prec' f hf := by
    obtain ⟨l,hl⟩ := IsPrecomplete.prec' (I := I^e) (fun n => f (e*n)) (by
      intro m n h
      rw [← pow_mul]
      exact hf (Nat.mul_le_mul_left e h))
    refine ⟨l,fun n => ?_⟩
    have hn : n ≤ e*n := Nat.le_mul_of_pos_left n he
    have h := hl n
    rw [← pow_mul] at h
    exact (hf hn).trans (SModEq.mono (Submodule.pow_smul_top_le I M hn) h)

end Mathieu.LocalTails.Central.RamifiedBase
