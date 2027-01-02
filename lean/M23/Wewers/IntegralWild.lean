import M23.Wewers.KummerScale
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Realize the wild root of unity in the scale extension itself.
The coordinate (ξ - 1)/λ reduces to 1 and fixes the wild generator. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R]

theorem scaledPower_monic (s : ℕ) (lam : R) : (scaledPower s lam).Monic := by
  unfold scaledPower
  apply monic_X_pow_sub
  refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hh := Finset.mem_range.mp hi
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow,← map_pow,← map_natCast C,← map_mul,natDegree_C]
  omega

variable [CharZero R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [CharP (ResidueField R) 23]

theorem wild_lift (lam : R) (he : lam ^ 22 = -23) :
    ∃ u : R, residue R u = 1 ∧ IsPrimitiveRoot (1 + lam*u) 23 := by
  have hp : (23 : ResidueField R) = 0 := by simpa using CharP.cast_eq_zero (ResidueField R) 23
  have hz : residue R lam = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 22)
    rw [← map_pow,he,map_neg,map_ofNat,hp,neg_zero]
  have hr := scaledPower_map 1 lam (by decide) (residue R) hz
  have h : (scaledPower 1 lam).eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,← eval_map_apply,hr,map_one]
    simp
  have hd : IsUnit ((scaledPower 1 lam).derivative.eval 1) := by
    rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,← derivative_map,hr,map_one]
    simp
    rw [← Nat.cast_ofNat (n := 22),CharP.cast_eq_zero_iff (ResidueField R) 23]
    decide
  obtain ⟨u,hu,hh⟩ := HenselianRing.is_henselian (I := maximalIdeal R)
    _ (scaledPower_monic 1 lam) _ h (hd.map _)
  rw [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at hh
  have ne : 1 + lam*u ≠ 1 := by
    have hl : lam ≠ 0 := by rintro rfl; norm_num at he
    have hn : u ≠ 0 := fun e => zero_ne_one ((map_zero (residue R)).symm.trans (e ▸ hh))
    exact fun e => (mul_ne_zero hl hn) (add_eq_left.mp e)
  have eq : (1+lam*u)^23 = 1 := by
    have e := congrArg (eval u) (scaledPower_identity 1 lam (by simpa using he))
    rw [IsRoot.def] at hu
    simpa only [eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_X,eval_one,pow_one,hu,
      mul_zero,sub_eq_zero] using e
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact ⟨u,hh,eq,fun m hm => (orderOf_eq_prime eq ne) ▸ orderOf_dvd_of_pow_eq_one hm⟩

theorem primitive_wild (lam : R) (he : lam ^ 22 = -23) : ∃ ξ : R, IsPrimitiveRoot ξ 23 := by
  obtain ⟨u,_,hu⟩ := wild_lift lam he
  exact ⟨_,hu⟩
end Mathieu.LocalTails.Central
