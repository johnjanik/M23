/-
The even Golay code is irreducible.

The even Golay code `G₀ = G ∩ P0` has dimension `11`.  This file proves that it has no
proper nonzero subspace stable under the 23-cycle `g₂`; in particular it is an irreducible
module for `M₂₃`, and for every subgroup containing an element of order `23`.

The proof is a certificate.  Let `r₀` be the sum of the heptad `Fix(g₁)` and its image
under `g₂`.  The vectors `r_j = g₂ ^ j r₀`, `j < 11`, span `G₀` (`even_code`).  For each of
the `2047` nonzero vectors `v` of `G₀`, the data give a set `p` of exponents below `11`
with `∑_{j ∈ p} g₂ ^ j v = r₀` (`irred_check`).  So a subspace stable under `g₂` that
contains `v` contains `r₀`, hence every `r_j`, hence `G₀`.
-/
import M23.Golay
import M23.Data.Lifts

namespace Mathieu

open M23.Kit M23.Data PermModule PerfectCode

local notation "𝔽" => ZMod 2

theorem shift_check : golayShift = shifts c2inv 11 (golayShift.headD 0) := by decide +kernel

theorem even_check :
    (List.range 4096).all (fun y => Nat.beq (popc (comb golayBasis y) 23 % 2) 1 ||
      (Nat.blt (sfx y 11) 2048 &&
        Nat.beq (comb golayBasis y) (comb golayShift (sfx y 11)))) = true := by
  decide +kernel

theorem irred_check :
    irredCert.map Prod.fst = (List.range 2047).map (fun x => comb golayShift (x + 1)) ∧
      irredCert.all (fun q =>
        Nat.beq (comb (shifts c2inv 11 q.1) q.2) (golayShift.headD 0)) = true := by
  decide +kernel

/-- Every even vector of the Golay code is a combination of `r₀, …, r₁₀`. -/
theorem even_code {c : Fin 23 → 𝔽} (hc : c ∈ golay) (h0 : c ∈ P0 𝔽 23) :
    ∃ x < 2048, c = vec 23 (comb golayShift x) := by
  obtain ⟨y, hy, rfl⟩ := exists_code hc
  have h := all_range even_check hy
  simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_iff, nat_blt_iff] at h
  rcases h with h | ⟨h1, h2⟩
  · exfalso
    have h3 : dot 𝔽 23 (one 𝔽 23) (vec 23 (comb golayBasis y)) = 0 := h0
    rw [dot_one_vec, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at h3
    omega
  · exact ⟨_, h1, by rw [h2]⟩

/-- **Irreducibility under the 23-cycle.**  A subspace of `𝔽₂²³` stable under `g₂` that
contains a nonzero even vector of the Golay code contains the even Golay code. -/
theorem golay_irreducible {T : Submodule 𝔽 (Fin 23 → 𝔽)}
    (hT : T ≤ T.comap (permRep 𝔽 23 g₂)) {v : Fin 23 → 𝔽} (hv : v ∈ T) (hvG : v ∈ golay)
    (hv0 : v ∈ P0 𝔽 23) (hne : v ≠ 0) : golay ⊓ P0 𝔽 23 ≤ T := by
  obtain ⟨x, hx, rfl⟩ := even_code hvG hv0
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hne (by rw [comb_zero, vec_zero])
  -- the certificate for this vector
  have hmem : comb golayShift x ∈ irredCert.map Prod.fst := by
    rw [irred_check.1, List.mem_map]
    exact ⟨x - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]⟩
  obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hmem
  have hq2 := List.all_eq_true.mp irred_check.2 q hq
  rw [nat_beq_iff, hq1] at hq2
  have hshift : ∀ (k m : ℕ), vec 23 m ∈ T → ∀ b ∈ shifts c2inv k m, vec 23 b ∈ T := by
    have := shifts_mem (σ := g₂) hT
    rwa [code_g₂_inv] at this
  -- `r₀` is in `T`
  have hr0 : vec 23 (golayShift.headD 0) ∈ T := by
    rw [← hq2]
    exact spanL_le (hshift 11 _ hv) (vec_comb_mem 23 _ q.2)
  -- so are its shifts
  have hall : spanL 23 golayShift ≤ T := by
    rw [shift_check]
    exact spanL_le (hshift 11 _ hr0)
  rintro c ⟨hc, hc0⟩
  obtain ⟨x', -, rfl⟩ := even_code hc hc0
  exact hall (vec_comb_mem 23 golayShift x')

end Mathieu
