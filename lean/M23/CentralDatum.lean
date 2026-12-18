import M23.FramedLifts
import Mathlib.RingTheory.Derivation.Basic

namespace Mathieu.LocalTails.Central
noncomputable section

/-- The eleven squares of the prime field and the integer representatives
of their residues for a pole orbit with jump 11-d. -/
def z (j : Fin 11) : ℕ := ![1,2,3,4,6,8,9,12,13,16,18] j
def n (d : ℕ) (j : Fin 11) := ((z j : ZMod 23) ^ (11-d)).val

private theorem fourier23 (d : ℕ) (hd : d = 3 ∨ d = 4) :
    ∀ i : Fin 11, (∑ j : Fin 11, (n d j : ZMod 23) * (z j : ZMod 23)^(10-i.val)) =
      if i.val = 10-d then 11 else 0 := by
  rcases hd with rfl|rfl <;> decide +kernel

variable {K : Type*} [Field K] [CharP K 23]
theorem fourier (d : ℕ) (hd : d = 3 ∨ d = 4) (i : ℕ) (hi : i < 11) :
    (∑ j : Fin 11, (n d j : K) * (z j : K)^(10-i)) =
      if i = 10-d then 11 else 0 := by
  have e := congrArg (ZMod.castHom (dvd_refl 23) K) (fourier23 d hd ⟨i,hi⟩)
  simpa only [map_sum, map_mul, map_pow, map_natCast, apply_ite, map_ofNat, map_zero] using e

theorem root (j : Fin 11) : (z j : K)^11 = 1 := by
  have e : ∀ l, (z l : ZMod 23)^11 = 1 := by decide +kernel
  simpa using congrArg (ZMod.castHom (dvd_refl 23) K) (e j)

def orbit (d : ℕ) (x r : K) := ∏ j : Fin 11, (x - r*z j)^n d j

theorem away {x r : K} (hx : x^11 ≠ r^11) (j : Fin 11) : x - r*z j ≠ 0 := by
  intro e
  apply hx
  rw [sub_eq_zero.mp e, mul_pow, root, mul_one]

theorem nonzero (d : ℕ) {x r : K} (hx : x^11 ≠ r^11) : orbit d x r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (away hx j)

variable {k : Type*} [Field k] [Algebra k K] (D : Derivation k K K)
omit [CharP K 23] in
private theorem dlog_prod (s : Finset (Fin 11)) (f : Fin 11 → K) (hf : ∀ i, f i ≠ 0) :
    D (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ← ih, D.leibniz, smul_eq_mul, smul_eq_mul]
    have hs : ∏ j ∈ s, f j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hf j
    have := hf i
    field_simp
    ring

theorem orbit_log (d : ℕ) (hd : d = 3 ∨ d = 4) (x r : K)
    (dx : D x = 1) (dr : D r = 0) (hr : r^d = 1) (hx : x^11 ≠ r^11) :
    D (orbit d x r) / orbit d x r = 11 * x^(10-d) / (x^11-r^11) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx)]
  unfold orbit
  rw [dlog_prod D _ _ (fun j => pow_ne_zero _ (away hx j)), Finset.sum_mul]
  have term (j : Fin 11) :
      D ((x - r*z j)^n d j) / (x - r*z j)^n d j * (x^11-r^11) =
      ∑ i ∈ Finset.range 11, x^i * r^(10-i) * (n d j * (z j : K)^(10-i)) := by
    have ne := away hx j
    have de : D (x - r*z j) = 1 := by
      rw [map_sub, dx, D.leibniz, dr, D.map_natCast]; simp
    have hn : 0 < n d j := by
      rcases hd with rfl|rfl
      · exact (show ∀ l, 0 < n 3 l by decide +kernel) j
      · exact (show ∀ l, 0 < n 4 l by decide +kernel) j
    have diff := geom_sum₂_mul x (r*z j) 11
    rw [mul_pow, root, mul_one] at diff
    rw [D.leibniz_pow, de, smul_eq_mul, mul_one, nsmul_eq_mul, ← diff]
    conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [show 11-1 = 10 by decide]
    have hnz := pow_ne_zero (n d j - 1) ne
    field_simp
    simp only [Finset.mul_sum, mul_pow]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [term]
  rw [Finset.sum_comm]
  have collapse (i : ℕ) (hi : i ∈ Finset.range 11) :
      (∑ j : Fin 11, x^i * r^(10-i) * (n d j * (z j : K)^(10-i))) =
      if i = 10-d then 11*x^(10-d) else 0 := by
    rw [← Finset.mul_sum, fourier d hd i (Finset.mem_range.mp hi)]
    split
    · subst i
      rw [show 10-(10-d) = d by omega, hr]; ring
    · ring
  rw [Finset.sum_congr rfl collapse]
  simp [show 10-d < 11 by omega]


/-- Ratio of the two orbit products, with r^11 = b. -/
def kummer (d : ℕ) (x r : K) := orbit d x 1 / orbit d x r

theorem logarithmic (d : ℕ) (hd : d = 3 ∨ d = 4) (x r : K)
    (dx : D x = 1) (dr : D r = 0) (hr : r^d = 1)
    (h1 : x^11 ≠ 1) (hx : x^11 ≠ r^11) :
    kummer d x r ≠ 0 ∧ D (kummer d x r) / kummer d x r =
      11 * (1 - r^11) * x^(10-d) / ((x^11-1)*(x^11-r^11)) := by
  have h : x^11 ≠ (1:K)^11 := by simpa
  have a := nonzero d h
  have b := nonzero d hx
  refine ⟨div_ne_zero a b, ?_⟩
  unfold kummer
  calc
    _ = D (orbit d x 1) / orbit d x 1 - D (orbit d x r) / orbit d x r := by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    _ = _ := by
      rw [orbit_log D d hd x 1 dx (by simp) (one_pow d) h,
        orbit_log D d hd x r dx dr hr hx, one_pow]
      have := sub_ne_zero.mpr h1
      have := sub_ne_zero.mpr hx
      field_simp
      ring

/-- The same formula works simultaneously for the harmonic position
and both conjugate pairs. The residue ratio is -1 at the chosen poles. -/
theorem central (ζ x : K) (hz : IsPrimitiveRoot ζ 12) (j : Position)
    (dx : D x = 1) (dz : D ζ = 0) (h1 : x^11 ≠ 1) (hx : x^11 ≠ location ζ j) :
    ∃ U : K, U ≠ 0 ∧ D U / U = 11 * (1 - location ζ j) * x^(jump j - 1) /
      ((x^11-1)*(x^11-location ζ j)) := by
  let d := 11 - jump j
  let r := (location ζ j)^23
  have hd : d = 3 ∨ d = 4 := by unfold d jump; split <;> decide
  have hr : r^d = 1 := by
    rw [show r = location ζ (flip j) from (location_signature hz j).2.2,
      show d = 11 - jump (flip j) from
        (show ∀ i, 11 - jump i = 11 - jump (flip i) by decide) j]
    exact (location_signature hz _).2.1
  have he : r^11 = location ζ j := by
    have h12 : location ζ j ^ 12 = 1 := by
      unfold location
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    unfold r
    rw [← pow_mul, show 23*11 = 12*21+1 by decide, pow_succ, pow_mul, h12, one_pow, one_mul]
  have dr : D r = 0 := by simp [r, location, D.leibniz_pow, dz]
  have h := logarithmic D d hd x r dx dr hr h1 (by rwa [he])
  rw [he, show 10 - d = jump j - 1 by unfold d jump; split <;> decide] at h
  exact ⟨_,h⟩

end
end Mathieu.LocalTails.Central
