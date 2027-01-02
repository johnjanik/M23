import M23.Wewers.TailEquations
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
Count the geometric points on the primitive quotient charts in characteristic
23. The polynomials are separated by explicit Bézout identities. The
elliptic chart has two choices of y over each of its four critical x values.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Tail
open Polynomial
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem count (P A : K[X]) (d : ℕ) (hP : P.Separable)
    (hs : ∀ x : K, P.eval x = 0 → (X ^ d - C (A.eval x)).Separable) :
    Nat.card {p : K × K // p.2 ^ d = A.eval p.1 ∧ P.eval p.1 = 0} = P.natDegree * d := by
  let Y (x : P.rootSet K) := X ^ d - C (A.eval x.val)
  have px (x : K) : x ∈ P.rootSet K ↔ P.eval x = 0 := by
    rw [mem_rootSet_of_ne hP.ne_zero]
    simp
  have sy (x : P.rootSet K) : (Y x).Separable := hs _ ((px _).mp x.property)
  have py (x : P.rootSet K) (y : K) : y ∈ (Y x).rootSet K ↔ y ^ d = A.eval x.val := by
    rw [mem_rootSet_of_ne (sy x).ne_zero]
    simp [Y, sub_eq_zero]
  let e : {p : K × K // p.2 ^ d = A.eval p.1 ∧ P.eval p.1 = 0} ≃
      Σ x : P.rootSet K, (Y x).rootSet K :=
    { toFun := fun p =>
        ⟨⟨p.val.1,(px _).mpr p.property.2⟩,⟨p.val.2,(py _ _).mpr p.property.1⟩⟩
      invFun := fun p =>
        ⟨(p.1.val,p.2.val),(py _ _).mp p.2.property,(px _).mp p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cy (x : P.rootSet K) : Nat.card ((Y x).rootSet K) = d := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree (sy x) (IsAlgClosed.splits_domain _)]
    exact natDegree_X_pow_sub_C _
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [cy, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    card_rootSet_eq_natDegree hP (IsAlgClosed.splits_domain _)]

variable [CharP K 23]

private theorem c23 (K : Type) [Field K] [CharP K 23] : (23 : K[X]) = 0 := by
  simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero K[X] 23)

omit [IsAlgClosed K] [CharP K 23] in
private theorem avoid {P A : K[X]} (h : IsCoprime P A) (x : K) (hx : P.eval x = 0) :
    A.eval x ≠ 0 :=
  (h.map (evalRingHom x)).ne_zero_or_ne_zero.resolve_left (not_not.mpr hx)

omit [IsAlgClosed K] in
private theorem fq : IsCoprime (X^4+6*X^2+4 : K[X]) (X^3+X) := by
  refine ⟨7*X^2+6, -7*X^3+5*X, ?_⟩
  linear_combination (2*X^4+3*X^2+1)*c23 K

private theorem nonzero_two (K : Type) [Field K] [CharP K 23] : ((2 : ℕ) : K) ≠ 0 :=
  fun h => (by decide : ¬ 23 ∣ 2) ((CharP.cast_eq_zero_iff K 23 2).mp h)

theorem critical_card (i : Tail) (K : Type) [Field K] [CharP K 23] [IsAlgClosed K]
    (hi : i = prim7 ∨ i = prim8) :
    Nat.card {p : K × K // p.2 ^ i.n = (i.Q K).eval p.1 ∧ (i.critical K).eval p.1 = 0} = 8 := by
  rcases hi with rfl|rfl
  · have sep : (X^8+17*X : K[X]).Separable := by
      refine ⟨-5*X^6,-8*X^7-4,?_⟩
      norm_num [derivative_pow,derivative_mul,map_ofNat]
      linear_combination (-3*X^14-11*X^7-3)*c23 K
    rw [critical, n, count _ _ _ sep (fun _ _ => by rw [pow_one]; exact separable_X_sub_C),
      mul_one]
    compute_degree!
  · have sep : (X^4+6*X^2+4 : K[X]).Separable := by
      refine ⟨6-X^2,6*X^3+5*X,?_⟩
      norm_num [derivative_pow,derivative_mul,map_ofNat]
      linear_combination (X^6+4*X^4+4*X^2+1)*c23 K
    rw [critical, Q, n, count _ _ _ sep (fun x hx =>
      separable_X_pow_sub_C _ (nonzero_two K) (avoid fq x hx))]
    have hd : (X^4+6*X^2+4 : K[X]).natDegree = 4 := by compute_degree!
    rw [hd]

/-- The complementary simple points over T = 0. For the jump-eight
chart, three have y = 0 and four lie above x² = 1. -/
theorem simple_card (i : Tail) (K : Type) [Field K] [CharP K 23] [IsAlgClosed K]
    (hi : i = prim7 ∨ i = prim8) :
    Nat.card {p : K × K // p.2 ^ i.n = (i.Q K).eval p.1 ∧
      p.2 * (i.H K).eval p.1 = 0 ∧ (i.critical K).eval p.1 ≠ 0} = 7 := by
  classical
  rcases hi with rfl|rfl
  · have sep : (X^7 + 12 : K[X]).Separable := by
      refine ⟨2,3*X,?_⟩
      norm_num [derivative_pow,map_ofNat]
      linear_combination (X^7+1)*c23 K
    have cp : IsCoprime (X^8+17*X : K[X]) (X^7+12) := by
      refine ⟨-5*X^6,5*X^7+2,?_⟩
      linear_combination (1-X^7)*c23 K
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_))
      ((count _ (Q prim7 K) 1 sep (fun _ _ => by rw [pow_one]; exact separable_X_sub_C)).trans ?_)
    · rintro ⟨x,y⟩
      change y ^ 1 = ((X^8+17*X : K[X])^2 * (X^7+12)).eval x ∧
        y * (1 : K[X]).eval x = 0 ∧ (X^8+17*X : K[X]).eval x ≠ 0 ↔ _
      simp only [Q, pow_one, eval_one, mul_one, eval_mul, eval_pow]
      constructor
      · rintro ⟨hy,hy0,h⟩
        exact ⟨hy, (mul_eq_zero.mp (hy.symm.trans hy0)).resolve_left (pow_ne_zero 2 h)⟩
      · rintro ⟨hy,h⟩
        exact ⟨hy, by rw [hy,h,mul_zero], avoid cp.symm x h⟩
    · rw [mul_one]; compute_degree!
  · let A : Set (K × K) := {p | p.2^1 = (0:K[X]).eval p.1 ∧ (X^3+X : K[X]).eval p.1 = 0}
    let B : Set (K × K) := {p | p.2^2 = (X^3+X : K[X]).eval p.1 ∧ (X^2-1 : K[X]).eval p.1 = 0}
    have cp : IsCoprime (X^3+X : K[X]) (X^2-1) := by
      refine ⟨-11*X,11*X^2-1,?_⟩
      linear_combination (-X^2)*c23 K
    have cf : IsCoprime (X^4+6*X^2+4 : K[X]) (X^2-1) := by
      refine ⟨-2,2*X^2-9,?_⟩
      linear_combination (-X^2)*c23 K
    have da : Disjoint A B := Set.disjoint_left.mpr fun p ha hb => avoid cp p.1 ha.2 hb.2
    have ca : Nat.card A = 3 := by
      have sep : (X^3+X : K[X]).Separable := by
        refine ⟨7*X,1-10*X^2,?_⟩
        norm_num [derivative_pow,map_ofNat]
        linear_combination (-X^4)*c23 K
      unfold A
      refine (count _ 0 1 sep (fun _ _ => by rw [pow_one]; exact separable_X_sub_C)).trans ?_
      rw [mul_one]; compute_degree!
    have cb : Nat.card B = 4 := by
      have sep : (X^2-1 : K[X]).Separable := by
        refine ⟨-1,-11*X,?_⟩
        norm_num [derivative_pow,map_ofNat]
        linear_combination (-X^2)*c23 K
      have hd : (X^2-1 : K[X]).natDegree = 2 := by compute_degree!
      unfold B
      refine (count _ _ 2 sep (fun x hx =>
        separable_X_pow_sub_C _ (nonzero_two K) (avoid cp.symm x hx))).trans ?_
      rw [hd]
    have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    have : Finite B := Nat.finite_of_card_ne_zero (by omega)
    have card : Nat.card (A ∪ B : Set (K × K)) = 7 := by
      rw [Nat.card_congr (Equiv.Set.union da), Nat.card_sum, ca, cb]
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) card
    rintro ⟨x,y⟩
    simp only [n,Q,H,critical,A,B,Set.mem_union,Set.mem_ofPred_eq,eval_mul,eval_pow,
      pow_one, eval_zero]
    constructor
    · rintro ⟨hy,h,hf⟩
      rcases mul_eq_zero.mp h with hy0|hm
      · exact Or.inl ⟨hy0, by rw [← hy,hy0]; simp⟩
      · exact Or.inr ⟨hy,(mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hf)⟩
    · rintro (⟨hy,h⟩|⟨hy,h⟩)
      · exact ⟨by rw [hy,h]; simp, by rw [hy,zero_mul], avoid fq.symm x h⟩
      · exact ⟨hy,by rw [h,mul_zero,mul_zero],avoid cf.symm x h⟩

end Mathieu.LocalTails.Tail
