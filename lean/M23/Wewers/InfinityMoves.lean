import M23.Wewers.InfinityChart
import Mathlib.Algebra.Ring.GeomSum

/-!
Lift each reciprocal branch to a change of the uniformizer t ↦ tR(t).
The prescribed leading factor is an eleventh root of unity. A
prime-to-23 power and this leading factor determine the unit R.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open PowerSeries Infinity
variable {i : Tail} {k : Type} [Field k]
local notation "A" => PowerSeries k

theorem unit_root_unique (V W : A) (n : ℕ) (hn : (n : k) ≠ 0)
    (hV : constantCoeff V = 1) (hW : constantCoeff W = 1) (h : V^n = W^n) :
    V = W := by
  have he := geom_sum₂_mul V W n
  rw [h,sub_self] at he
  have hu : IsUnit (∑ j ∈ Finset.range n, V^j * W^(n-1-j)) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    simpa [hV,hW] using hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hu.ne_zero)

private theorem order_of_move (R : A) (hR : constantCoeff R ≠ 0) :
    (X * R).order = ↑(1 : ℕ) := by
  have hu : IsUnit R := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hR)
  rw [order_mul,order_X,order_zero_of_isUnit hu,add_zero,Nat.cast_one]

private theorem contacts (R B : A) (n s : ℕ) (hn : (n : k) ≠ 0)
    (hR : constantCoeff R = 1) (hp : R^n = 1 + X^s*B) :
    X^(s+1) ∣ X*R-X ∧ (constantCoeff B ≠ 0 → ¬ X^(s+2) ∣ X*R-X) := by
  have hu : IsUnit (∑ j ∈ Finset.range n, R^j) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    simpa [hR] using hn
  have test (m : ℕ) : X^(m+1) ∣ X*R-X ↔ X^m ∣ X^s*B := by
    rw [pow_succ',show X*R-X = X*(R-1) by ring,
      mul_dvd_mul_iff_left X_ne_zero,← hu.dvd_mul_left,geom_sum_mul,hp,add_sub_cancel_left]
  refine ⟨(test s).mpr (dvd_mul_right _ _),fun h => ?_⟩
  rw [test (s+1),pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff]
  exact h

variable [CharP k 23] (p : i.InfinityChart k)

private theorem target_fixed (j : Fin 23) (R : A) (h : (X*R).order = ↑(1 : ℕ))
    (a : k) (ha : a^11 = 1) (hR : constantCoeff R = a)
    (hp : R^i.depth = 1 + X^i.conductor * p.c j) :
    fracSub (Nat.zero_lt_succ 0) h (p.base RatFunc.X) = p.base RatFunc.X := by
  have hn : (i.n : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 23]
    cases i <;> decide
  have hr : R ≠ 0 := by
    intro he
    rw [he,map_zero] at hR
    rw [← hR,zero_pow (by decide)] at ha
    exact zero_ne_one ha
  have hu : Infinity.sub (Nat.zero_lt_succ 0) h p.U = p.U * R^253 := by
    apply unit_root_unique _ _ i.n hn
    · have hd : X ∣ p.U - 1 := X_dvd_iff.mpr (by rw [map_sub,p.hU,map_one,sub_self])
      have hm := map_dvd (Infinity.sub (Nat.zero_lt_succ 0) h) hd
      rw [sub_X,map_sub,map_one] at hm
      have he := X_dvd_iff.mp ((dvd_mul_right X R).trans hm)
      rwa [map_sub,map_one,sub_eq_zero] at he
    · rw [map_mul,map_pow,p.hU,hR,show a^253 = (a^11)^23 by rw [← pow_mul],ha,one_pow,one_mul]
    · rw [← map_pow,p.powU,recip_map,map_pow,sub_X,mul_pow,hp,← branch,p.eqn,
        mul_pow p.U,p.powU,← pow_mul,show 253*i.n=i.depth*23 by unfold depth;ring,
        pow_mul,hp]
  have sub_inc (f : A) : fracSub (Nat.zero_lt_succ 0) h (inc k f) =
      inc k (Infinity.sub (Nat.zero_lt_succ 0) h f) := fracSub_apply _ _ f
  rw [p.target,map_div₀,sub_inc,sub_inc,hu,map_pow,sub_X,
      div_eq_div_iff (inc_ne (pow_ne_zero _ (mul_ne_zero X_ne_zero hr)))
        (inc_ne (pow_ne_zero _ X_ne_zero)),← map_mul,← map_mul,mul_pow]
  congr 1
  ring

theorem moves (j : Fin 23) (a : k) (ha : a^11 = 1) :
    ∃ (R : A) (h : (X*R).order = ↑(1 : ℕ)), constantCoeff R = a ∧
      (X*R)^i.depth = i.branch k (p.c j) ∧
      fracSub (Nat.zero_lt_succ 0) h (p.base RatFunc.X) = p.base RatFunc.X ∧
      (a=1 → (X : A)^(i.conductor+1) ∣ X*R-X) ∧
      (a=1 → j ≠ 0 → ¬ (X : A)^(i.conductor+2) ∣ X*R-X) := by
  have hn : (i.depth : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 23]
    cases i <;> decide
  have hs : constantCoeff (1 + X^i.conductor * p.c j) = 1 := by
    rw [map_add,map_one,map_mul,map_pow,constantCoeff_X,zero_pow i.conductor_pos.ne',
      zero_mul,add_zero]
  obtain ⟨V,hV,hp⟩ := Ramified.root_one _ hs _ hn
  let R := C a * V
  have hR : constantCoeff R = a := by simp [R,hV]
  have hv : R^i.depth = 1 + X^i.conductor * p.c j := by
    rw [show R = _ from rfl,mul_pow,hp,← map_pow,depth,pow_mul,ha,one_pow,map_one,one_mul]
  have h0 : a ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at ha
    exact zero_ne_one ha
  have h := order_of_move R (hR.trans_ne h0)
  refine ⟨R,h,hR,by rw [mul_pow,hv,branch],p.target_fixed j R h a ha hR hv,
    fun e => (contacts R _ _ _ hn (hR.trans e) hv).1,fun e hj => ?_⟩
  apply (contacts R _ _ _ hn (hR.trans e) hv).2
  intro hz
  apply hj
  apply p.distinct
  dsimp only
  rw [hz,p.zero,map_zero]

end Mathieu.LocalTails.Tail.InfinityChart
