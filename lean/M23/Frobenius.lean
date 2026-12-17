/-
Frobenius elements at a prime where the polynomial is irreducible [GM, Proposition 5.1].

Let `K` be a number field, Galois over `ℚ`, and `β₀, …, β₂₂ ∈ K` the roots of `f ∈ ℤ[X]`
(`f = ∏ (X - βᵢ)`), distinct, on which the automorphisms of `K` act through `M₂₃`.  Let `p` be a
prime with `f mod p` irreducible, and `Q` a prime of `𝓞 K` over `p`.

* `frobenius_order_23`: a Frobenius element at `Q` (`IsArithFrobAt`: `φ x ≡ x ^ p` modulo `Q`)
  acts on the roots by an element of `M₂₃` of order 23.  Modulo `Q` it raises the roots to the
  power `p`; the roots stay distinct modulo `Q` (`f mod p` is separable), and a root `x` of the
  irreducible `f mod p` of degree 23 has `x ^ (p ^ 23) = x ≠ x ^ p`.
* `exists_frobenius`: there are a prime `Q` of `𝓞 K` over `p` and a Frobenius element at `Q`.
* `labelling_of_frobenius`: the roots have a labelling by the powers of a Frobenius element at
  `Q`, on which exactly one of `S₊`, `S₋` is preserved, with rational `T₅`
  (`labelling_of_order_23`).  This is Proposition 5.1 with Frobenius elements.
-/
import M23.Labelling
import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Algebra.ZMod

namespace Mathieu

open M23.Kit Polynomial NumberField Ideal

/-! ### Roots of an integer polynomial -/

section Roots

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] {β : ι → K} {f : ℤ[X]}

theorem eval_prod_X_sub_C_self {R : Type*} [CommRing R] (b : ι → R) (j : ι) :
    eval (b j) (∏ i, (X - C (b i))) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem monic_of_map_eq_prod (hf : f.map (algebraMap ℤ K) = ∏ i, (X - C (β i))) : f.Monic := by
  have h1 : (f.map (algebraMap ℤ K)).Monic := by
    rw [hf]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)
  have hι : Function.Injective (algebraMap ℤ K) := (algebraMap ℤ K).injective_int
  have h2 := h1.leadingCoeff
  rw [leadingCoeff_map_of_injective hι] at h2
  exact hι (h2.trans (map_one _).symm)

theorem natDegree_of_map_eq_prod (hf : f.map (algebraMap ℤ K) = ∏ i, (X - C (β i))) :
    f.natDegree = Fintype.card ι := by
  have hι : Function.Injective (algebraMap ℤ K) := (algebraMap ℤ K).injective_int
  rw [← natDegree_map_eq_of_injective hι, hf,
    natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)]
  simp

theorem isIntegral_of_map_eq_prod (hf : f.map (algebraMap ℤ K) = ∏ i, (X - C (β i))) (j : ι) :
    IsIntegral ℤ (β j) :=
  ⟨f, monic_of_map_eq_prod hf, by rw [← eval_map, hf]; exact eval_prod_X_sub_C_self β j⟩

end Roots

/-! ### Frobenius elements -/

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem card_quotient_under (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.LiesOver (span {(p : ℤ)})] : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
  rw [← over_def Q (span {(p : ℤ)}), Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
    Nat.card_zmod]

/-- **A Frobenius element acts on the roots by an element of order 23** (Proposition 5.1): at a
prime `Q` over a prime `p` with `f mod p` irreducible, a Frobenius element `φ` permutes the roots
by an element `c ∈ M₂₃` with `c ^ 23 = 1` and `c ≠ 1`. -/
theorem frobenius_order_23 {β : Fin 23 → K} (hG : ActsThroughM23 β) {f : ℤ[X]}
    (hf : f.map (algebraMap ℤ K) = ∏ i, (X - C (β i))) {p : ℕ} [hp : Fact p.Prime]
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] {φ : Gal(K/ℚ)} (hφ : IsArithFrobAt ℤ φ Q) :
    ∃ c ∈ M23, c ^ 23 = 1 ∧ c ≠ 1 ∧ ∀ j, φ (β j) = β (c j) := by
  obtain ⟨c, hc, hφc⟩ := hG.mem φ
  refine ⟨c, hc, ?_⟩
  -- the roots in `𝓞 K`
  let γ : Fin 23 → 𝓞 K := fun j => ⟨β j, isIntegral_of_map_eq_prod hf j⟩
  have hγf : f.map (algebraMap ℤ (𝓞 K)) = ∏ i, (X - C (γ i)) := by
    apply map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  -- the residue field `k = 𝓞 K / Q`, of characteristic `p`
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  have : Q.IsMaximal := isMaximal_of_isPrime_of_ne_bot Q (ne_bot_of_liesOver_of_ne_bot hp0 Q)
  let := Ideal.Quotient.field Q
  have hchar : CharP (𝓞 K ⧸ Q) p := by
    refine ⟨fun n => ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk Q) n, Ideal.Quotient.eq_zero_iff_mem]
    have hn : ((n : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
    rw [hn, ← mem_of_liesOver Q (span {(p : ℤ)}), mem_span_singleton, Int.natCast_dvd_natCast]
  let := ZMod.algebra (𝓞 K ⧸ Q) p
  set g := f.map (Int.castRingHom (ZMod p)) with hg
  -- `f` modulo `Q` is the product of the `X - γ̄ᵢ`
  have hgk : g.map (algebraMap (ZMod p) (𝓞 K ⧸ Q)) =
      ∏ i, (X - C (Ideal.Quotient.mk Q (γ i))) := by
    rw [hg, Polynomial.map_map, show (algebraMap (ZMod p) (𝓞 K ⧸ Q)).comp (Int.castRingHom (ZMod p)) =
      (Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K)) from RingHom.ext_int _ _, ← Polynomial.map_map,
      hγf,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  -- the roots are distinct modulo `Q`, since `f mod p` is separable
  have hinj : Function.Injective fun j => Ideal.Quotient.mk Q (γ j) := by
    have hsep := (PerfectField.separable_of_irreducible hirr).map
      (f := algebraMap (ZMod p) (𝓞 K ⧸ Q))
    rw [hgk] at hsep
    exact separable_prod_X_sub_C_iff.mp hsep
  -- the Frobenius element raises the roots to the power `p` modulo `Q`
  have hfrob : ∀ j, Ideal.Quotient.mk Q (γ (c j)) = Ideal.Quotient.mk Q (γ j) ^ p := by
    intro j
    have h1 := hφ.mk_apply (γ j)
    rw [card_quotient_under p Q] at h1
    have h2 : MulSemiringAction.toAlgHom ℤ (𝓞 K) φ (γ j) = γ (c j) := by
      ext
      exact hφc j
    rw [h2] at h1
    exact h1
  have hpow : ∀ n j, Ideal.Quotient.mk Q (γ ((c ^ n) j)) = Ideal.Quotient.mk Q (γ j) ^ p ^ n := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [pow_succ', Equiv.Perm.mul_apply, hfrob, ih, ← pow_mul, ← pow_succ]
  -- the roots modulo `Q` are roots of the irreducible `f mod p`, of degree 23
  have hroot : ∀ j, aeval (Ideal.Quotient.mk Q (γ j)) g = 0 := by
    intro j
    rw [aeval_def, ← eval_map, hgk]
    exact eval_prod_X_sub_C_self _ j
  have hdeg : g.natDegree = 23 := by
    rw [hg, (monic_of_map_eq_prod hf).natDegree_map, natDegree_of_map_eq_prod hf, Fintype.card_fin]
  have h23 : ∀ j, Ideal.Quotient.mk Q (γ j) ^ p ^ 23 = Ideal.Quotient.mk Q (γ j) := by
    intro j
    have hdvd : g ∣ X ^ Nat.card (ZMod p) ^ 23 - X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [hdeg])
    have := (hirr.dvd_iff_aeval_eq_zero (hroot j)).mpr hdvd
    simpa [Nat.card_zmod, sub_eq_zero] using this
  have hne : ∀ j, Ideal.Quotient.mk Q (γ j) ^ p ≠ Ideal.Quotient.mk Q (γ j) := by
    intro j h
    have h0 : aeval (Ideal.Quotient.mk Q (γ j)) (X ^ Nat.card (ZMod p) ^ 1 - X : (ZMod p)[X]) = 0 := by
      simp [h]
    have := hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      ((hirr.dvd_iff_aeval_eq_zero (hroot j)).mp h0)
    rw [hdeg] at this
    norm_num at this
  refine ⟨?_, fun h1 => ?_, hφc⟩
  · refine Equiv.ext fun j => hinj ?_
    show Ideal.Quotient.mk Q (γ ((c ^ 23) j)) = Ideal.Quotient.mk Q (γ ((1 : P23) j))
    rw [hpow, h23, Equiv.Perm.one_apply]
  · have h := hfrob 0
    rw [h1, Equiv.Perm.one_apply] at h
    exact hne 0 h.symm

variable [IsGalois ℚ K]

/-- There are a prime `Q` of `𝓞 K` over `p` and a Frobenius element at `Q`. -/
theorem exists_frobenius (p : ℕ) [hp : Fact p.Prime] :
    ∃ (Q : Ideal (𝓞 K)) (_ : Q.IsPrime) (_ : Q.LiesOver (span {(p : ℤ)})) (φ : Gal(K/ℚ)),
      IsArithFrobAt ℤ φ Q := by
  have hpr : (span {(p : ℤ)}).IsPrime :=
    (span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  obtain ⟨⟨Q, hQ1, hQ2⟩⟩ := nonempty_primesOver (S := 𝓞 K) (span {(p : ℤ)})
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  have := Ring.HasFiniteQuotients.finiteQuotient (ne_bot_of_liesOver_of_ne_bot hp0 Q)
  obtain ⟨φ, hφ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q
  exact ⟨Q, hQ1, hQ2, φ, hφ⟩

/-- **[GM, Proposition 5.1], with Frobenius elements.**  At a prime `Q` over a prime `p` with
`f mod p` irreducible, the roots have a labelling by the powers of a Frobenius element at `Q`,
and exactly one of `S₊`, `S₋` is preserved on it, with rational `T₅`. -/
theorem labelling_of_frobenius {β : Fin 23 → K} (hβ : Function.Injective β)
    (hG : ActsThroughM23 β) {f : ℤ[X]} (hf : f.map (algebraMap ℤ K) = ∏ i, (X - C (β i)))
    {p : ℕ} [Fact p.Prime] (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] {φ : Gal(K/ℚ)}
    (hφ : IsArithFrobAt ℤ φ Q) :
    ∃ ρ : P23, (∀ k, φ (β (ρ k)) = β (ρ (k + 1))) ∧
      ∃ ε : Bool, Preserves (β ∘ ρ) ε ∧ ¬ Preserves (β ∘ ρ) (!ε) ∧
        T5 (β ∘ ρ) ε ∈ Set.range (algebraMap ℚ K) := by
  obtain ⟨c, hc, h23, h1, hφc⟩ := frobenius_order_23 hG hf hirr Q hφ
  exact labelling_of_order_23 hβ hG hc h23 h1 hφc

end Mathieu
