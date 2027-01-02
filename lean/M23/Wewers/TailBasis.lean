import Mathlib.RingTheory.AdjoinRoot

/-!
The degree-23 tail charts over coefficient rings. The variable in the
polynomial ring of coefficients for the radical equation is x. The
structure map of the cover sends its variable T to y H(x).

Multiplication by T cycles the powers of y. The factor in the target
component k is H when k is positive, and Q H at k = 0. Use the monomials
x^i y^k with 0 ≤ k < n and i strictly below the degree of this factor.
Division by a monic polynomial proves spanning. In any relation, looking
at each component modulo its factor first gives independence at T = 0.
Dividing the relation by T then proves the vanishing of each coefficient.
-/

set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.TailBasis
open Polynomial

variable {R : Type} [CommRing R]

abbrev chart (Q : R[X]) (n : ℕ) :=
  AdjoinRoot (X ^ n - C Q : R[X][X])

abbrev inc (Q : R[X]) (n : ℕ) : R[X] →ₐ[R] chart Q n :=
  IsScalarTower.toAlgHom R R[X] (chart Q n)

abbrev y (Q : R[X]) (n : ℕ) : chart Q n := AdjoinRoot.root _

def parameter (Q H : R[X]) (n : ℕ) : chart Q n := y Q n * inc Q n H

abbrev cover (Q H : R[X]) (n : ℕ) : Algebra R[X] (chart Q n) :=
  (aeval (parameter Q H n)).toRingHom.toAlgebra

theorem power (Q : R[X]) (n : ℕ) : y Q n ^ n = inc Q n Q := by
  have h := AdjoinRoot.eval₂_root (X ^ n - C Q : R[X][X])
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

open Module

/-- A remainder of degree less than the monic divisor determines all its coefficients. -/
private theorem separate {P : R[X]} (hP : P.Monic) (b : Fin P.natDegree → R) (q : R[X])
    (h : P * q + ∑ i, C (b i) * X ^ i.val = 0) :
    q = 0 ∧ ∀ i, b i = 0 := by
  have hz : q = 0 := by
    by_contra hn
    let d := (P * q).natDegree
    have hd : P.natDegree ≤ d := by unfold d; rw [hP.natDegree_mul' hn]; exact Nat.le_add_right _ _
    have hh := congrArg (fun p : R[X] => p.coeff d) h
    have hc (i : Fin P.natDegree) : (C (b i) * X ^ i.val).coeff d = 0 :=
      by rw [coeff_C_mul_X_pow, ite_eq_right (ne_of_gt (lt_of_lt_of_le i.isLt hd))]
    simp only [coeff_add, finsetSum_coeff, hc, Finset.sum_const_zero, add_zero, coeff_zero] at hh
    exact (leadingCoeff_ne_zero.mpr (hP.mul_right_ne_zero hn)) (coeff_natDegree.symm.trans hh)
  refine ⟨hz, fun i => ?_⟩
  rw [hz, mul_zero, zero_add] at h
  have hi := congrArg (fun p : R[X] => p.coeff i.val) h
  simpa only [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Fintype.sum_ite_eq, coeff_zero]
    using hi

/-- Strip off the constant coefficients of a polynomial relation recursively. -/
private theorem lift_independent {S I : Type} [CommRing S] [Module R[X] S] [Fintype I]
    (v : I → S) (h : ∀ (b : I → R) (z : S),
      (X : R[X]) • z + ∑ i, (C (b i)) • v i = 0 → z = 0 ∧ ∀ i, b i = 0) :
    LinearIndependent R[X] v := by
  have coeff_zero (m : ℕ) (b : I → R[X]) (hb : ∑ i, b i • v i = 0) (i : I) :
      (b i).coeff m = 0 := by
    induction m generalizing b with
    | _ =>
      have eq : (X : R[X]) • (∑ i, (b i).divX • v i) + ∑ i, C ((b i).coeff 0) • v i = 0 := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        simpa only [← mul_smul, ← add_smul, X_mul_divX_add] using hb
      have hh := h _ _ eq
      first | exact hh.2 i | rw [← coeff_divX]; apply_assumption; exact hh.1
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  ext m
  exact (coeff_zero m b hb i).trans (Polynomial.coeff_zero _).symm

variable (Q H : R[X]) (n : ℕ)

/-- The module over the target polynomial ring. This explicit instance
avoids the x-coordinate module structure inherited from AdjoinRoot. -/
abbrev coverModule : Module R[X] (chart Q n) := @Algebra.toModule R[X] (chart Q n) _ _ (cover Q H n)

private def prev (hn : 0 < n) : Fin n ≃ Fin n := by
  let p (k : Fin n) : Fin n := ⟨if k.val = 0 then n-1 else k.val - 1, by split <;> omega⟩
  have h : Function.Injective p := by
    intro a b hab
    have h := congrArg Fin.val hab
    simp only [p] at h
    apply Fin.ext
    split_ifs at h <;> omega
  exact Equiv.ofBijective p ⟨h,Finite.surjective_of_injective h⟩

private theorem prev_val (hn : 0 < n) (k : Fin n) :
    (prev n hn k).val = if k.val = 0 then n-1 else k.val - 1 := rfl

private def factor (k : Fin n) := if k.val = 0 then Q * H else H

private theorem factor_monic (hQ : Q.Monic) (hH : H.Monic) (k : Fin n) :
    (factor Q H n k).Monic := by unfold factor; split; exact hQ.mul hH; exact hH

private theorem step (hn : 0 < n) (k : Fin n) :
    parameter Q H n * y Q n ^ (prev n hn k).val =
      inc Q n (factor Q H n k) * y Q n ^ k.val := by
  unfold parameter factor
  rw [prev_val, mul_comm (y Q n), mul_assoc, ← pow_succ']
  split
  · rename_i h
    rw [Nat.sub_add_cancel hn, power, h, pow_zero, mul_one, map_mul, mul_comm]
  · rename_i h
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

private abbrev Idx := Σ k : Fin n, Fin (factor Q H n k).natDegree

private def gen (a : Idx Q H n) : chart Q n :=
  inc Q n (X ^ a.2.val) * y Q n ^ a.1.val

variable [Nontrivial R]

private theorem coord (hn : 0 < n) : ∃ e : Basis (Fin n) R[X] (chart Q n),
    ∀ k, e k = y Q n ^ k.val := by
  let b := AdjoinRoot.powerBasis' (monic_X_pow_sub_C Q hn.ne')
  have hd : b.dim = n := by rw [show b.dim = _ from AdjoinRoot.powerBasis'_dim _, natDegree_X_pow_sub_C]
  refine ⟨b.basis.reindex (finCongr hd),fun k => ?_⟩
  rw [Basis.reindex_apply, b.basis_eq_pow]
  rfl

private theorem expand_y (hn : 0 < n) (z : chart Q n) :
    ∃ a : Fin n → R[X], ∑ k, inc Q n (a k) * y Q n ^ k.val = z := by
  obtain ⟨e,he⟩ := coord Q n hn
  refine ⟨e.equivFun z,?_⟩
  have h := e.sum_equivFun z
  simp only [he, Algebra.smul_def] at h
  exact h

private theorem independent_y (hn : 0 < n) (a : Fin n → R[X])
    (ha : ∑ k, inc Q n (a k) * y Q n ^ k.val = 0) : ∀ k, a k = 0 := by
  obtain ⟨e,he⟩ := coord Q n hn
  apply Fintype.linearIndependent_iff.mp e.linearIndependent a
  simp only [he, Algebra.smul_def]
  exact ha

private theorem linear (hn : 0 < n) (hQ : Q.Monic) (hH : H.Monic) :
    letI := coverModule Q H n
    LinearIndependent R[X] (gen Q H n) := by
  let := coverModule Q H n
  let : SMul R[X] (chart Q n) := ⟨fun p z => aeval (parameter Q H n) p * z⟩
  apply lift_independent
  intro b z h
  obtain ⟨a,ha⟩ := expand_y Q n hn z
  have hX : (X : R[X]) • z = parameter Q H n * z := by
    exact congrArg (· * z) (aeval_X (R := R) (parameter Q H n))
  have hC (r : R) (w : chart Q n) :
      (C r : R[X]) • w = inc Q n (C r) * w := by
    exact congrArg (· * w) (aeval_C (parameter Q H n) r)
  have eq : ∑ k : Fin n, inc Q n (factor Q H n k * a (prev n hn k) +
      ∑ i, C (b ⟨k,i⟩) * X ^ i.val) * y Q n ^ k.val = 0 := by
    rw [hX, ← ha, Finset.mul_sum, Fintype.sum_sigma] at h
    simp only [map_add, map_mul, map_sum, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [← h]
    apply congrArg₂ (· + ·)
    · apply Fintype.sum_equiv (prev n hn)
      intro k
      rw [mul_left_comm (parameter Q H n), step, mul_comm (inc Q n (factor Q H n k)),
        mul_assoc]
    · simp only [hC, gen, mul_assoc]
  have e := independent_y Q n hn _ eq
  have eqs (k : Fin n) :=
    separate (factor_monic Q H n hQ hH k) (fun i => b ⟨k,i⟩) (a (prev n hn k)) (e k)
  constructor
  · have az (k : Fin n) : a k = 0 := by
      obtain ⟨l,rfl⟩ := (prev n hn).surjective k
      exact (eqs l).1
    rw [← ha]
    simp [az]
  · rintro ⟨k,i⟩
    exact (eqs k).2 i

omit [Nontrivial R] in
private theorem card (hn : 0 < n) (hQ : Q.Monic) (hH : H.Monic) :
    Fintype.card (Idx Q H n) = Q.natDegree + n * H.natDegree := by
  have deg (k : Fin n) : (factor Q H n k).natDegree =
      (if k = (⟨0,hn⟩ : Fin n) then Q.natDegree else 0) + H.natDegree := by
    unfold factor
    simp only [Fin.ext_iff]
    split
    · exact hQ.natDegree_mul hH
    · exact (Nat.zero_add _).symm
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, deg, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Division with remainder decreases the measure n deg(p) + k. -/
private theorem span (hn : 0 < n) (hQ : Q.Monic) (hH : H.Monic)
    (hd : Q.natDegree + n * H.natDegree = 23) :
    letI := coverModule Q H n
    ⊤ ≤ Submodule.span R[X] (Set.range (gen Q H n)) := by
  let := coverModule Q H n
  let : SMul R[X] (chart Q n) := ⟨fun p z => aeval (parameter Q H n) p * z⟩
  let V := Submodule.span R[X] (Set.range (gen Q H n))
  have small (k : Fin n) (p : R[X]) (hp : p.degree < (factor Q H n k).degree) :
      inc Q n p * y Q n ^ k.val ∈ V := by
    by_cases pz : p = 0
    · simp only [pz, map_zero, zero_mul, V.zero_mem]
    have h := p.as_sum_range_C_mul_X_pow' (n := (factor Q H n k).natDegree)
      ((natDegree_lt_iff_degree_lt pz).mpr (hp.trans_le degree_le_natDegree))
    rw [h, map_sum, Finset.sum_mul]
    apply V.sum_mem
    intro i hi
    let a : Idx Q H n := ⟨k,⟨i,Finset.mem_range.mp hi⟩⟩
    have hh := V.smul_mem (C (p.coeff i)) (Submodule.subset_span (Set.mem_range_self (f := gen Q H n) a))
    rw [map_mul, mul_assoc]
    change aeval (parameter Q H n) (C (p.coeff i)) * gen Q H n a ∈ V at hh
    rw [aeval_C] at hh
    exact hh
  have all (k : Fin n) (p : R[X]) : inc Q n p * y Q n ^ k.val ∈ V := by
    generalize hp : p.natDegree * n + k.val = m
    induction m using Nat.strong_induction_on generalizing p k with
    | ind m ih =>
      let P := factor Q H n k
      have hP := factor_monic Q H n hQ hH k
      by_cases less : p.degree < P.degree
      · exact small k p less
      have hle := natDegree_le_natDegree (le_of_not_gt less)
      have bound : (p /ₘ P).natDegree * n + (prev n hn k).val < m := by
        rw [natDegree_divByMonic p hP, ← hp, prev_val]
        by_cases kz : k.val = 0
        · have pos : 0 < P.natDegree := by
            unfold P factor
            rw [ite_eq_left kz, hQ.natDegree_mul hH]
            by_contra! hz
            have u : H.natDegree = 0 := by omega
            rw [u,mul_zero] at hd
            omega
          have h₁ : p.natDegree - P.natDegree + 1 ≤ p.natDegree := by omega
          have h₂ := Nat.mul_le_mul_right n h₁
          rw [Nat.add_mul, one_mul] at h₂
          rw [ite_eq_left kz]
          unfold P at h₂
          omega
        · rw [ite_eq_right kz]
          exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n (Nat.sub_le _ _)) (by omega)
      have mem := ih _ bound (prev n hn k) (p /ₘ P) rfl
      have sm := V.smul_mem (X : R[X]) mem
      change aeval (parameter Q H n) (X : R[X]) * _ ∈ V at sm
      rw [aeval_X, mul_left_comm, step, ← mul_assoc, ← map_mul, mul_comm (p /ₘ P)] at sm
      have ans := V.add_mem (small k (p %ₘ P) (degree_modByMonic_lt p hP)) sm
      rw [← add_mul, ← map_add, modByMonic_add_div] at ans
      exact ans
  intro z _
  obtain ⟨a,ha⟩ := expand_y Q n hn z
  rw [← ha]
  exact V.sum_mem fun k _ => all k (a k)

/-- The chart is free of degree 23 over the polynomial ring with
generator acting by y H(x), even for coefficients with zero divisors. -/
theorem rank23 (hQ : Q.Monic) (hH : H.Monic) (hn : 0 < n)
    (hd : Q.natDegree + n * H.natDegree = 23) :
    letI := coverModule Q H n
    Nonempty (Basis (Fin 23) R[X] (chart Q n)) := by
  let := coverModule Q H n
  let b := Basis.mk (linear Q H n hn hQ hH) (span Q H n hn hQ hH hd)
  exact ⟨b.reindex (Fintype.equivFinOfCardEq ((card Q H n hn hQ hH).trans hd))⟩

end Mathieu.LocalTails.TailBasis
