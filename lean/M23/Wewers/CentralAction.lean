import M23.Wewers.CentralCover

/-!
Scaling the base coordinate permutes both marked eleven-element orbits.
The Kummer function changes by a power and an explicit 23rd-power factor.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central

/-- Permutation induced on the labels by multiplication by 2 modulo 23. -/
def rotate : Equiv.Perm (Fin 11) where
  toFun := ![1,3,4,5,7,9,10,0,2,6,8]
  invFun := ![7,0,8,1,2,3,9,4,10,5,6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def multiplier (d : ℕ) := n d 1
def carry (d : ℕ) (i : Fin 11) := n d i * multiplier d / 23

theorem rotated_exponent (d : ℕ) (hd : d = 3 ∨ d = 4) (i : Fin 11) :
    n d i * multiplier d = n d (rotate i) + carry d i * 23 := by
  revert i
  rcases hd with rfl|rfl <;> decide +kernel

variable {K : Type*} [Field K] {η : K}

def term (η r x : K) (i : Fin 11) := (x - η^index i)/(x - r*η^index i)
def value (d : ℕ) (η r x : K) := ∏ i : Fin 11, term η r x i ^ n d i
def correction (d : ℕ) (η r x : K) := (∏ i : Fin 11, term η r x i ^ carry d i)⁻¹

theorem ratio_eq_value (d : ℕ) (η r : K) :
    ratio d η r = value d (RatFunc.C η) (RatFunc.C r) RatFunc.X := by
  simp only [ratio, factors, value, term, map_prod, map_pow, map_sub,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, one_mul, map_mul, div_pow,
    Finset.prod_div_distrib]

theorem term_ne_zero (hη : IsPrimitiveRoot η 11) (x r : K) (h1 : x^11 ≠ 1)
    (hr : x^11 ≠ r^11) (i : Fin 11) : term η r x i ≠ 0 := by
  have h : (η^index i)^11 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hη.pow_eq_one, one_pow]
  refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
  · intro e
    exact h1 (e ▸ h)
  · intro e
    apply hr
    rw [e, mul_pow, h,mul_one]

theorem value_ne_zero (d : ℕ) (hη : IsPrimitiveRoot η 11) (x r : K)
    (h1 : x^11 ≠ 1) (hr : x^11 ≠ r^11) : value d η r x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (term_ne_zero hη x r h1 hr i)

theorem correction_ne_zero (d : ℕ) (hη : IsPrimitiveRoot η 11) (x r : K)
    (h1 : x^11 ≠ 1) (hr : x^11 ≠ r^11) : correction d η r x ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (term_ne_zero hη x r h1 hr i))

theorem rotated_term (hη : IsPrimitiveRoot η 11) (x r : K) (i : Fin 11) :
    term η r (η*x) (rotate i) = term η r x i := by
  have hz : η ^ index (rotate i) = η * η ^ index i := by
    rw [← pow_succ']
    rcases (show ∀ j, index (rotate j) = index j + 1 ∨
        (index (rotate j) = 0 ∧ index j + 1 = 11) by decide) i with h | ⟨h,k⟩
    · rw [h]
    · rw [h,k,pow_zero,hη.pow_eq_one]
  unfold term
  rw [hz, mul_left_comm r η, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ (hη.ne_zero (by decide))]

/-- The carry accounts for the discrepancy between multiplication of
integer exponents and the action on residues modulo 23. -/
theorem covariance (d : ℕ) (hd : d = 3 ∨ d = 4) (hη : IsPrimitiveRoot η 11)
    (x r : K) (h1 : x^11 ≠ 1) (hr : x^11 ≠ r^11) :
    value d η r (η*x) = value d η r x ^ multiplier d * correction d η r x ^ 23 := by
  unfold value correction
  rw [← Equiv.prod_comp rotate (fun i => term η r (η*x) i ^ n d i), inv_pow, ← Finset.prod_pow,
    ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [rotated_term hη, ← pow_mul, ← pow_mul, rotated_exponent d hd, pow_add,
    mul_inv_cancel_right₀ (pow_ne_zero _ (term_ne_zero hη x r h1 hr i))]

end Mathieu.LocalTails.Central
