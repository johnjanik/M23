import M23.Wewers.InfinityUniformizer
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
Uniqueness of the pole on the degree-23 quotient. Write an affine function as
a sum of polynomials in x times powers of y. At any pole of T, these terms
have distinct weights modulo n, so the largest weight determines the value.
This argument allows arbitrary ordered value groups.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial

variable (i : Tail) (k : Type) [Field k]

private def weight (p : k[X]) (j : Fin i.n) : ℕ :=
  i.n * p.natDegree + (i.Q k).natDegree * j.val

private theorem weight_separates {p q : k[X]} {j l : Fin i.n}
    (h : i.weight k p j = i.weight k q l) : j = l := by
  have hj := j.isLt
  have hl := l.isLt
  apply Fin.ext
  unfold weight at h
  cases i with
  | prim7 => simp only [n] at hj hl; omega
  | prim8 =>
    have d : (prim8.Q k).natDegree = 3 := by simp only [Q]; compute_degree!
    simp only [d,n] at h hj hl; omega
  | new14 =>
    have d : (new14.Q k).natDegree = 7 := by simp only [Q]; compute_degree!
    simp only [d,n] at h hj hl; omega
  | new15 =>
    have d : (new15.Q k).natDegree = 5 := by simp only [Q]; compute_degree!
    simp only [d,n] at h hj hl; omega

private theorem highest (z : i.Source k) (hz : z ≠ 0) :
    ∃ (a : Fin i.n → k[X]) (j : Fin i.n),
      (∑ l, i.coeff k (a l) * i.radical k ^ l.val) = z ∧ a j ≠ 0 ∧
      ∀ l, l ≠ j → a l ≠ 0 → i.weight k (a l) l < i.weight k (a j) j := by
  classical
  let b := AdjoinRoot.powerBasis'
    (monic_X_pow_sub_C (i.Q k) (i.monic_degree k).2.2.1.ne')
  have hd : b.dim = i.n := by
    rw [show b.dim = _ from AdjoinRoot.powerBasis'_dim _,natDegree_X_pow_sub_C]
  let e := b.basis.reindex (finCongr hd)
  let a := e.equivFun z
  have ha : (∑ l, i.coeff k (a l) * i.radical k ^ l.val) = z := by
    have he (j : Fin i.n) : e j = i.radical k ^ j.val := by
      rw [show e = _ from rfl,Module.Basis.reindex_apply,b.basis_eq_pow]
      rfl
    have h := e.sum_equivFun z
    simp only [he,Algebra.smul_def] at h
    exact h
  let s := Finset.univ.filter fun j => a j ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨j,hj,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha ▸ hz :
      (∑ l, i.coeff k (a l) * i.radical k ^ l.val) ≠ 0)
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,fun he => h (by rw [he,map_zero,zero_mul])⟩⟩
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun l => i.weight k (a l) l) hs
  exact ⟨a,j,ha,(Finset.mem_filter.mp hj).2,fun l hlj hl =>
    lt_of_le_of_ne (hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))
      (fun h => hlj (i.weight_separates _ h))⟩

variable {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
  (v : Valuation (i.Source k) Γ) [hv : v.IsTrivialOn k]

theorem pole_of_target (ht : 1 < v (i.target k)) : 1 < v (i.coeff k X) := by
  by_contra! h
  have hpoly (p : k[X]) : v (i.coeff k p) ≤ 1 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact (v.map_add _ _).trans (max_le hp hq)
    | monomial n a =>
      by_cases ha : a = 0
      · simp [ha]
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,v.map_mul,v.map_pow]
      have ha' : v (i.coeff k (C a)) = 1 := by
        rw [show i.coeff k (C a) = _ from (i.coeff k).commutes a,hv.eq_one a ha]
      rw [ha',one_mul]
      exact pow_le_one₀ zero_le h
  apply ht.not_ge
  rw [target,TailBasis.parameter,v.map_mul]
  refine (mul_le_of_le_one_right zero_le (hpoly (i.H k))).trans ?_
  apply le_of_not_gt
  rw [← one_lt_pow_iff_of_nonneg zero_le (i.monic_degree k).2.2.1.ne',← v.map_pow,
    TailBasis.power]
  exact (hpoly _).not_gt

private theorem valuation_term (hx : 1 < v (i.coeff k X)) (p : k[X]) (hp : p ≠ 0)
    (j : Fin i.n) :
    v (i.coeff k p * i.radical k ^ j.val) ^ i.n =
      v (i.coeff k X) ^ i.weight k p j := by
  have hf (a : k[X]) (ha : a ≠ 0) : v (i.coeff k a) = v (i.coeff k X) ^ a.natDegree := by
    have hh := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ hx ha
    rwa [aeval_algHom_apply,aeval_X_left,AlgHom.id_apply] at hh
  have hy : v (i.radical k) ^ i.n = v (i.coeff k X) ^ (i.Q k).natDegree := by
    rw [← v.map_pow,radical,TailBasis.power]
    exact hf _ (i.monic_degree k).1.ne_zero
  rw [v.map_mul,v.map_pow,mul_pow,hf p hp,← pow_mul (v (i.radical k)),mul_comm j.val,
    pow_mul (v (i.radical k)),hy,weight,pow_add,mul_comm i.n p.natDegree,pow_mul,pow_mul]

private theorem leading (hx : 1 < v (i.coeff k X)) (a : Fin i.n → k[X]) (j : Fin i.n)
    (hj : a j ≠ 0) (hm : ∀ l, l ≠ j → a l ≠ 0 →
      i.weight k (a l) l < i.weight k (a j) j) :
    v (∑ l, i.coeff k (a l) * i.radical k ^ l.val) ^ i.n =
      v (i.coeff k X) ^ i.weight k (a j) j := by
  rw [← i.valuation_term k v hx _ hj j]
  congr 1
  apply v.map_sum_eq_of_lt (Finset.mem_univ _)
  intro l hl
  have hlj : l ≠ j := (Finset.mem_sdiff.mp hl).2 ∘ Finset.mem_singleton.mpr
  rw [← pow_lt_pow_iff_left₀ zero_le zero_le (i.monic_degree k).2.2.1.ne',
    i.valuation_term k v hx _ hj j]
  by_cases h : a l = 0
  · rw [h,map_zero,zero_mul,v.map_zero,zero_pow (i.monic_degree k).2.2.1.ne']
    exact pow_pos (zero_lt_one.trans hx) _
  rw [i.valuation_term k v hx _ h l]
  exact pow_lt_pow_right₀ hx (hm l hlj h)

theorem affine_pole_unique (w : Valuation (i.Source k) Δ) [w.IsTrivialOn k]
    (ht : 1 < v (i.target k)) (ht' : 1 < w (i.target k)) : v.IsEquiv w := by
  have hx := i.pole_of_target k v ht
  have hy := i.pole_of_target k w ht'
  have hn := (i.monic_degree k).2.2.1.ne'
  have hm (z : i.Source k) (hz : z ≠ 0) :
      ∃ m : ℕ, v z ^ i.n = v (i.coeff k X) ^ m ∧ w z ^ i.n = w (i.coeff k X) ^ m := by
    obtain ⟨a,j,he,hj,hmax⟩ := i.highest k z hz
    rw [← he]
    exact ⟨_,i.leading k v hx a j hj hmax,i.leading k w hy a j hj hmax⟩
  intro a b
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨m,hmv,hmw⟩ := hm a ha
  rw [← pow_le_pow_iff_left₀ zero_le zero_le hn,hmv,
    ← pow_le_pow_iff_left₀ (a := w a) zero_le zero_le hn,hmw]
  by_cases hb : b = 0
  · rw [hb,v.map_zero,w.map_zero,zero_pow hn,zero_pow hn]
    exact iff_of_false (pow_pos (zero_lt_one.trans hx) m).not_ge
      (pow_pos (zero_lt_one.trans hy) m).not_ge
  obtain ⟨n,hnv,hnw⟩ := hm b hb
  rw [hnv,hnw,pow_le_pow_iff_right₀ hx,pow_le_pow_iff_right₀ hy]

/-- All places on the quotient function field above infinity are equivalent.
In particular this does not assume the place arises from the chosen series. -/
theorem pole_unique {K : Type*} [Field K] [Algebra k K] [Algebra (i.Source k) K]
    [IsFractionRing (i.Source k) K] [IsScalarTower k (i.Source k) K]
    (v : Valuation K Γ) (w : Valuation K Δ) [hv : v.IsTrivialOn k] [hw : w.IsTrivialOn k]
    (ht : 1 < v (algebraMap (i.Source k) K (i.target k)))
    (ht' : 1 < w (algebraMap (i.Source k) K (i.target k))) : v.IsEquiv w := by
  let f := algebraMap (i.Source k) K
  have : (v.comap f).IsTrivialOn k := ⟨fun a ha => by
    rw [Valuation.comap_apply,show f = _ from rfl,← IsScalarTower.algebraMap_apply,
      hv.eq_one a ha]⟩
  have : (w.comap f).IsTrivialOn k := ⟨fun a ha => by
    rw [Valuation.comap_apply,show f = _ from rfl,← IsScalarTower.algebraMap_apply,
      hw.eq_one a ha]⟩
  have he := i.affine_pole_unique k (v.comap f) (w.comap f) ht ht'
  apply Valuation.isEquiv_of_val_le_one
  intro z
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (i.Source k) z
  have hb' : f b ≠ 0 := (IsLocalization.map_units K
    (⟨b,hb⟩ : nonZeroDivisors (i.Source k))).ne_zero
  rw [v.map_div,w.map_div,div_le_one₀ (v.pos_iff.mpr hb'),div_le_one₀ (w.pos_iff.mpr hb')]
  exact he _ _

end Mathieu.LocalTails.Tail
