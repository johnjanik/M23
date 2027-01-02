import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement

/-! The two marked generators of the auxiliary deck group determine
its identification with the marked inertia group. Their orders and
generation follow from the relation, noncommutation and cardinality. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Subgroup
variable {G H : Type} [Group G] [Group H] {m : ℕ} {s t : G}

private theorem deck_order (hc : Nat.card G = 253) (hn : t*s ≠ s*t) :
    orderOf t = 11 ∨ orderOf t = 23 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hd : orderOf t ∣ 11*23 := by have h := orderOf_dvd_natCard t; rw [hc] at h; exact h
  have h1 : orderOf t ≠ 1 := by
    intro he
    exact hn (by rw [orderOf_eq_one_iff.mp he,one_mul,mul_one])
  have h2 : orderOf t ≠ 253 := by
    intro he
    have h := (zpowers t).eq_top_of_card_eq (by rw [Nat.card_zpowers,he,hc])
    obtain ⟨a,ha⟩ := mem_zpowers_iff.mp (show s ∈ zpowers t by rw [h]; trivial)
    rw [← ha] at hn
    exact hn (Commute.self_zpow t a)
  obtain ⟨a,b,ha,hb,e⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp ha with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hb with rfl|rfl
  · exact (h1 e.symm).elim
  · exact Or.inr e.symm
  · exact Or.inl e.symm
  · exact (h2 e.symm).elim

private theorem commute_powers (r : t*s = s*t^m) (i j : ℕ) :
    t^i * s^j = s^j * t^(i*m^j) := by
  have h (a : ℕ) : t^a * s = s * t^(a*m) := by
    induction a with
    | zero => rw [zero_mul,pow_zero,one_mul,mul_one]
    | succ n ih =>
      rw [pow_succ',mul_assoc,ih,← mul_assoc,r,mul_assoc,← pow_add,Nat.succ_mul,add_comm]
  induction j with
  | zero => rw [pow_zero,pow_zero,mul_one,mul_one,one_mul]
  | succ j ih =>
    rw [pow_succ,← mul_assoc,ih,mul_assoc,h,pow_succ,← Nat.mul_assoc,← mul_assoc]

theorem deck_orders (hc : Nat.card G = 253) (hm : m = 3 ∨ m = 13)
    (r : t*s = s*t^m) (hn : t*s ≠ s*t) : orderOf s = 11 ∧ orderOf t = 23 := by
  have e := commute_powers r 1 (orderOf s)
  rw [pow_orderOf_eq_one,mul_one,one_mul,one_mul,pow_eq_pow_iff_modEq] at e
  rcases deck_order hc (Ne.symm hn) with hs|hs <;>
    rcases deck_order hc hn with ht|ht
  · rw [hs,ht] at e
    exfalso; rcases hm with rfl|rfl <;> revert e <;> decide
  · exact ⟨hs,ht⟩
  · rw [hs,ht] at e
    exfalso; rcases hm with rfl|rfl <;> revert e <;> decide
  · rw [hs,ht] at e
    exfalso; rcases hm with rfl|rfl <;> revert e <;> decide

private def words (s t : G) (a : Fin 11 × Fin 23) : G := s^a.1.val*t^a.2.val

private theorem powers_equal {x : G} {n i j : ℕ} (h : orderOf x = n)
    (hi : i < n) (hj : j < n) (e : x^i = x^j) : i = j := by
  rw [pow_eq_pow_iff_modEq,h,Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e
  exact e

private theorem words_bijective (hc : Nat.card G = 253)
    (hs : orderOf s = 11) (ht : orderOf t = 23) : Function.Bijective (words s t) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [Nat.card_prod,
    Nat.card_fin,Nat.card_fin,hc]⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  change s^a.val*t^b.val = s^c.val*t^d.val at e
  have eq : (s^a.val)⁻¹*s^c.val = t^b.val*(t^d.val)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,e,mul_assoc,mul_inv_cancel,mul_one]
  have h11 : ((s^a.val)⁻¹*s^c.val)^11 = 1 := by
    rw [(Commute.pow_pow_self s a.val c.val).inv_left.mul_pow,inv_pow,
      pow_right_comm s a.val,pow_right_comm s c.val,show s^11 = 1 by rw [← hs,pow_orderOf_eq_one],
      one_pow,one_pow,inv_one,one_mul]
  have h23 : ((s^a.val)⁻¹*s^c.val)^23 = 1 := by
    rw [eq,(Commute.pow_pow_self t b.val d.val).inv_right.mul_pow,inv_pow,
      pow_right_comm t b.val,pow_right_comm t d.val,show t^23 = 1 by rw [← ht,pow_orderOf_eq_one],
      one_pow,one_pow,inv_one,one_mul]
  rw [show 23 = 11*2+1 from rfl,pow_succ,pow_mul,h11,one_pow,one_mul,
    inv_mul_eq_one] at h23
  rw [h23] at e
  exact Prod.ext (Fin.ext (powers_equal hs a.isLt c.isLt h23))
    (Fin.ext (powers_equal ht b.isLt d.isLt (mul_left_cancel e)))

theorem deck_equiv (cg : Nat.card G = 253) (ch : Nat.card H = 253)
    (s t : G) (s' t' : H) {m : ℕ} (hm : m = 3 ∨ m = 13)
    (r : t*s = s*t^m) (r' : t'*s' = s'*t'^m) (hn : t*s ≠ s*t) (hn' : t'*s' ≠ s'*t') :
    ∃ e : G ≃* H, e s = s' ∧ e t = t' := by
  obtain ⟨hs,ht⟩ := deck_orders cg hm r hn
  obtain ⟨hs',ht'⟩ := deck_orders ch hm r' hn'
  let a := Equiv.ofBijective (words s t) (words_bijective cg hs ht)
  let b := Equiv.ofBijective (words s' t') (words_bijective ch hs' ht')
  let e := a.symm.trans b
  have ew (i j : ℕ) : e (s^i*t^j) = s'^i*t'^j := by
    let z : Fin 11 × Fin 23 := (⟨i%11,Nat.mod_lt i (by decide)⟩,⟨j%23,Nat.mod_lt j (by decide)⟩)
    have ha : a z = s^i*t^j :=
      congrArg₂ (· * ·) (hs ▸ pow_mod_orderOf s i) (ht ▸ pow_mod_orderOf t j)
    have hb : b z = s'^i*t'^j :=
      congrArg₂ (· * ·) (hs' ▸ pow_mod_orderOf s' i) (ht' ▸ pow_mod_orderOf t' j)
    rw [← ha,← hb]
    exact congrArg b (a.symm_apply_apply _)
  have em (x y : G) : e (x*y) = e x * e y := by
    obtain ⟨⟨i,j⟩,rfl⟩ := a.surjective x
    obtain ⟨⟨k,l⟩,rfl⟩ := a.surjective y
    change e (s^i.val*t^j.val*(s^k.val*t^l.val)) =
      e (s^i.val*t^j.val) * e (s^k.val*t^l.val)
    rw [ew,ew,mul_assoc,← mul_assoc (t^j.val),commute_powers r,mul_assoc (s^k.val),
      ← mul_assoc,← pow_add,← pow_add,ew,pow_add,pow_add,mul_assoc,
      mul_assoc (s'^i.val) (t'^j.val),← mul_assoc (t'^j.val),commute_powers r',mul_assoc]
  exact ⟨{e with map_mul' := em},by simpa using ew 1 0,by simpa using ew 0 1⟩

end Mathieu.LocalTails.Global
