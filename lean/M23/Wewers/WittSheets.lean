import M23.Wewers.TailClosure
import M23.Wewers.WittAction

/-!
Lift each of the 23 generic sheets with its prescribed reduction. Work
over the Witt ring of the perfection of the actual residual splitting
field. This gives a test at the generic point of the tame disk.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial WittBase

variable (i : Tail) {A B : Type} [CommRing A] [CommRing B]

def fiberPoly (t : A) : A[X] := i.Q A * i.H A ^ i.n - C (t ^ i.n)

theorem fiberPoly_map (t : A) (f : A →+* B) :
    (i.fiberPoly t).map f = i.fiberPoly (f t) := by
  rw [fiberPoly,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    _root_.map_pow,(i.map_equations A f).1,(i.map_equations A f).2.1]
  rfl

theorem fiberPoly_monic [Nontrivial A] (t : A) :
    (i.fiberPoly t).Monic ∧ (i.fiberPoly t).natDegree = 23 := by
  obtain ⟨hq,hh,_,hd⟩ := i.monic_degree A
  have mon := hq.mul (hh.pow i.n)
  have e : (i.Q A * i.H A ^ i.n).natDegree = 23 := by
    rw [hq.natDegree_mul (hh.pow _),hh.natDegree_pow,hd]
  have d : (C (t ^ i.n)).natDegree < (i.Q A * i.H A ^ i.n).natDegree := by
    rw [e,natDegree_C]; decide
  exact ⟨mon.sub_of_left (degree_lt_degree d), (natDegree_sub_eq_left_of_natDegree_lt d).trans e⟩

variable (K : Type) [Field K] [CharP K 23]

abbrev Perfect := PerfectClosure (i.Closure K) 23
abbrev embed := PerfectClosure.of (i.Closure K) 23
abbrev liftedT := WittVector.teichmuller 23
  (i.embed K (algebraMap (RatFunc K) (i.Closure K) RatFunc.X))
abbrev liftedPolynomial := i.fiberPoly (i.liftedT K)

theorem lift_reduces :
    (i.liftedPolynomial K).map (reduction (i.Perfect K)) =
      ((i.eliminant K).map (algebraMap (RatFunc K) (i.Closure K))).map (i.embed K) := by
  have e : i.eliminant K = i.fiberPoly (RatFunc.X : RatFunc K) := by
    rw [eliminant, prodQ, Polynomial.map_mul, Polynomial.map_pow,
      (i.map_equations K _).1,(i.map_equations K _).2.1]
    rfl
  rw [liftedPolynomial,i.fiberPoly_map,liftedT,reduce_teichmuller]
  simp only [e,
    i.fiberPoly_map]

theorem lift_sheet (s : i.Sheets K) :
    ∃! a : W (i.Perfect K), (i.liftedPolynomial K).IsRoot a ∧
      reduction _ a = i.embed K s.val := by
  apply lift_root _ (i.fiberPoly_monic _).1
  · rw [i.lift_reduces]
    exact IsRoot.map _ (by rw [IsRoot.def,eval_map_algebraMap];exact (mem_rootSet.mp s.property).2)
  · rw [i.lift_reduces, derivative_map, derivative_map, eval_map_apply, eval_map_algebraMap]
    exact (_root_.map_ne_zero _).mpr ((i.generic_separable K).aeval_derivative_ne_zero
      (mem_rootSet.mp s.property).2)

def sheet (s : i.Sheets K) := (i.lift_sheet K s).choose

theorem sheet_spec (s : i.Sheets K) :
    (i.liftedPolynomial K).IsRoot (i.sheet K s) ∧
    reduction _ (i.sheet K s) = i.embed K s.val :=
  (i.lift_sheet K s).choose_spec.1

theorem sheet_injective : Function.Injective (i.sheet K) := by
  intro a b e
  have h := congrArg (reduction _) e
  rw [(i.sheet_spec K a).2,(i.sheet_spec K b).2] at h
  exact Subtype.ext ((i.embed K).injective h)

theorem lift_splits : (i.liftedPolynomial K).Splits := by
  classical
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' _) ?_
  let S := (i.liftedPolynomial K).roots.toFinset
  have hs (s : i.Sheets K) : i.sheet K s ∈ S := by
    rw [show S = _ from rfl,Multiset.mem_toFinset,mem_roots (i.fiberPoly_monic _).1.ne_zero]
    exact (i.sheet_spec K s).1
  have h := Fintype.card_le_of_injective (fun s => (⟨i.sheet K s,hs s⟩ : S))
    (fun a b e => i.sheet_injective K (congrArg Subtype.val e))
  rw [Fintype.card_coe,i.generic_sheets] at h
  rw [(i.fiberPoly_monic _).2]
  exact le_trans h (Multiset.toFinset_card_le _)

abbrev liftedAction : (i.eliminant K).Gal →*
    (W (i.Perfect K) ≃+* W (i.Perfect K)) :=
  WittAction.lift (RatFunc K) (i.Closure K)

theorem lift_equivariant (σ : (i.eliminant K).Gal) (s : i.Sheets K) :
    i.liftedAction K σ (i.sheet K s) = i.sheet K (σ • s) := by
  apply (i.lift_sheet K (σ • s)).unique _ (i.sheet_spec K _)
  let f : W (i.Perfect K) →+* W (i.Perfect K) := (i.liftedAction K σ).toRingHom
  have ht : f (i.liftedT K) = i.liftedT K :=
    WittAction.lift_teichmuller_base (RatFunc K) (i.Closure K) σ RatFunc.X
  have h := IsRoot.map f (i.sheet_spec K s).1
  rw [liftedPolynomial,fiberPoly_map,ht] at h
  exact ⟨h, WittAction.lift_reduction _ _ σ _ _ (i.sheet_spec K s).2⟩

theorem lift_coordinates (s : i.Sheets K) :
    ∃! y : W (i.Perfect K), y^i.n = (i.Q _).eval (i.sheet K s) ∧
      y * (i.H _).eval (i.sheet K s) = i.liftedT K := by
  have he := (i.sheet_spec K s).1
  rw [IsRoot.def,liftedPolynomial,fiberPoly,eval_sub,eval_C,eval_mul,eval_pow,sub_eq_zero] at he
  have ht : IsUnit (i.liftedT K) := by
    rw [unit_iff,liftedT,reduce_teichmuller]
    exact (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  have hh : IsUnit ((i.H _).eval (i.sheet K s)) := by
    have u := (ht.pow i.n)
    rw [← he] at u
    exact isUnit_of_dvd_unit (dvd_pow_self _ (by cases i <;> decide : i.n ≠ 0)) (isUnit_of_mul_isUnit_right u)
  obtain ⟨y,hy⟩ := (hh.dvd : (i.H _).eval (i.sheet K s) ∣ i.liftedT K)
  rw [mul_comm] at hy
  refine ⟨y,⟨?_,hy.symm⟩,fun z hz => hh.mul_right_cancel (hz.2.trans hy)⟩
  rw [hy,mul_pow] at he
  exact (hh.pow i.n).mul_right_cancel he.symm

end Mathieu.LocalTails.Tail
