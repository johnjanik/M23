/-
Conjugacy of full cycles.

If `d` is a cycle through all 23 points, a permutation `τ` with `τ d τ⁻¹ = w` is
determined by `τ 0`, because `τ (d^k 0) = w^k (τ 0)`.  So `w` is conjugate to `d` inside
a subgroup `H` containing `d` exactly when the one conjugating map that fixes `0` lies in
`H`.  The code of that map is `canon`.
-/
import M23.Kit.Chain

namespace M23.Kit

theorem iterAp_code (σ : P23) (k : ℕ) (p : Fin 23) :
    iterAp (code σ) k p = ((σ ^ k) p : ℕ) := by
  induction k with
  | zero => simp [iterAp]
  | succ k ih =>
    rw [iterAp, ih, pow_succ', Equiv.Perm.mul_apply, ap_code_fin]

theorem isDlog_spec {d : P23} {dlog : List ℕ} (h : isDlog (code d) dlog = true) (i : Fin 23) :
    (d ^ dlog.getD i 0) 0 = i := by
  simp only [isDlog, List.all_eq_true, List.mem_range, nat_beq_iff] at h
  have := h i i.isLt
  rw [show (0 : ℕ) = ((0 : Fin 23) : ℕ) from rfl, iterAp_code] at this
  exact Fin.ext this

/-- A conjugating map carries powers to powers. -/
theorem conj_pow_apply {τ d w : P23} (h : τ * d = w * τ) (k : ℕ) (p : Fin 23) :
    τ ((d ^ k) p) = (w ^ k) (τ p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    congr 1
    exact congrArg (fun f : P23 => f p) h

/-- The conjugating map that fixes `0` has code `canon`. -/
theorem code_eq_canon {d : P23} {dlog : List ℕ} (hd : isDlog (code d) dlog = true)
    {τ w : P23} (h : τ * d = w * τ) (h0 : τ 0 = 0) : code τ = canon dlog (code w) := by
  refine horner_congr 23 (fun i hi => ?_) 0
  have h1 := isDlog_spec hd ⟨i, hi⟩
  have h2 := conj_pow_apply h (dlog.getD i 0) 0
  rw [h1, h0] at h2
  simp only [dig, hi, dite_true]
  rw [h2, show (0 : ℕ) = ((0 : Fin 23) : ℕ) from rfl, iterAp_code]

/-- If `w` is conjugate to `d` in `H`, the map with code `canon` is an element of `H`. -/
theorem exists_canon_of_conj {H : Subgroup P23} {d : P23} (hdH : d ∈ H) {dlog : List ℕ}
    (hd : isDlog (code d) dlog = true) {w : P23} (hw : ∃ h ∈ H, h * d * h⁻¹ = w) :
    ∃ τ ∈ H, code τ = canon dlog (code w) ∧ τ * d * τ⁻¹ = w := by
  obtain ⟨h, hh, rfl⟩ := hw
  set k := dlog.getD (h⁻¹ 0 : Fin 23) 0 with hk
  have h1 : (d ^ k) 0 = h⁻¹ 0 := isDlog_spec hd (h⁻¹ 0)
  have h2 : h * d ^ k * d = h * d * h⁻¹ * (h * d ^ k) := by
    rw [mul_assoc, ← pow_succ, pow_succ']
    group
  refine ⟨h * d ^ k, H.mul_mem hh (H.pow_mem hdH k), code_eq_canon hd h2 ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h1]
    exact h.apply_symm_apply 0
  · have h3 : d ^ k * d * (d ^ k)⁻¹ = d := by
      rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
    rw [mul_inv_rev, ← mul_assoc, mul_assoc h, mul_assoc h, h3]

/-- Two maps conjugating a full cycle `d` to the same `w` and agreeing at `0` are equal. -/
theorem conj_unique {d : P23} {dlog : List ℕ} (hd : isDlog (code d) dlog = true)
    {τ τ' w : P23} (h : τ * d = w * τ) (h' : τ' * d = w * τ') (h0 : τ 0 = τ' 0) : τ = τ' := by
  ext i
  have h1 := isDlog_spec hd i
  rw [← h1, conj_pow_apply h, conj_pow_apply h', h0]

/-- The centralizer of a full cycle consists of its powers. -/
theorem commute_full_cycle {d : P23} {dlog : List ℕ} (hd : isDlog (code d) dlog = true)
    {τ : P23} (h : τ * d = d * τ) : ∃ k : ℕ, τ = d ^ k := by
  refine ⟨dlog.getD (τ 0 : Fin 23) 0, conj_unique hd h ?_ ?_⟩
  · rw [← pow_succ, pow_succ']
  · exact (isDlog_spec hd (τ 0)).symm

end M23.Kit
