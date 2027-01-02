import M23.Frobenius

/-! A place above 23 and its residue field. -/

set_option autoImplicit false
namespace M23Audit.ResidueAction
open NumberField Ideal

theorem exists_place (K : Type*) [Field K] [NumberField K] :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (span {(23 : ℤ)}) := by
  have : (span {(23 : ℤ)}).IsPrime :=
    (span_singleton_prime (by decide : (23 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23))
  obtain ⟨⟨Q,hQ,hp⟩⟩ := nonempty_primesOver (S := 𝓞 K) (span {(23 : ℤ)})
  exact ⟨Q,hQ,hp⟩

variable {K : Type*} [Field K] [NumberField K]

theorem maximal (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(23 : ℤ)})] :
    Q.IsMaximal := by
  have hp : span {(23 : ℤ)} ≠ ⊥ := by rw [Ne, span_singleton_eq_bot]; decide
  exact isMaximal_of_isPrime_of_ne_bot Q (ne_bot_of_liesOver_of_ne_bot hp Q)

omit [NumberField K] in
theorem characteristic (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(23 : ℤ)})] :
    CharP (𝓞 K ⧸ Q) 23 := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk Q) n, Ideal.Quotient.eq_zero_iff_mem]
  have hn : (n : 𝓞 K) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
  rw [hn, ← mem_of_liesOver Q (span {(23 : ℤ)}), mem_span_singleton]
  exact Int.natCast_dvd_natCast

end M23Audit.ResidueAction
