/-
Perlis's theorem: Gassmann-equivalent subgroups of a Galois group have fixed fields with the same
Dedekind zeta function [Perlis, J. Number Theory 9 (1977)].

* `exists_equiv_of_card_fiber_eq`: two maps whose fibers are finite and of equal sizes are
  intertwined by a bijection.
* `card_absNorm_eq_of_equiv`: a bijection between the nonzero primes of two Dedekind domains that
  keeps the absolute norm gives, for every `n`, a bijection between their ideals of norm `n`,
  by unique factorization (`card_absNorm_eq_card_multiset`).
* `card_absNorm_eq`: if `H, H' ≤ Gal(L/ℚ)` have the same permutation character, the rings of
  integers of their fixed fields have, for every `n`, the same number of ideals of norm `n`.
  The bijection between their nonzero primes keeps the rational prime under a prime and its
  inertia degree (`card_key_eq`), which is `card_primes_inertiaDeg_eq`.
* `dedekindZeta_eq`: the two fixed fields have the same Dedekind zeta function.
-/
import M23.PerlisPrimes
import Mathlib.NumberTheory.NumberField.DedekindZeta

namespace Perlis

open NumberField Ideal MulAction UniqueFactorizationMonoid

/-! ### Bijections between fibers -/

/-- Two maps whose fibers are finite and of equal sizes are intertwined by a bijection. -/
theorem exists_equiv_of_card_fiber_eq {α β γ : Type*} (κ : α → γ) (κ' : β → γ)
    (hα : ∀ c, Finite {a // κ a = c}) (hβ : ∀ c, Finite {b // κ' b = c})
    (h : ∀ c, Nat.card {a // κ a = c} = Nat.card {b // κ' b = c}) :
    ∃ e : α ≃ β, ∀ a, κ' (e a) = κ a := by
  have f : ∀ c, {a // κ a = c} ≃ {b // κ' b = c} := fun c =>
    haveI := hα c; haveI := hβ c; Classical.choice (Finite.card_eq.mp (h c))
  exact ⟨(Equiv.sigmaFiberEquiv κ).symm.trans ((Equiv.sigmaCongrRight f).trans
    (Equiv.sigmaFiberEquiv κ')), fun a => (f (κ a) ⟨a, rfl⟩).2⟩

/-- `Multiset.map` along a bijection. -/
def multisetCongr {α β : Type*} (e : α ≃ β) : Multiset α ≃ Multiset β where
  toFun := Multiset.map e
  invFun := Multiset.map e.symm
  left_inv s := by rw [Multiset.map_map]; simp
  right_inv s := by rw [Multiset.map_map]; simp

/-! ### Ideals of a Dedekind domain by their prime factors -/

section Ideals

variable {S : Type*} [CommRing S] [IsDedekindDomain S]

/-- The nonzero prime ideals. -/
abbrev Pr (S : Type*) [CommRing S] := {Q : Ideal S // Q.IsPrime ∧ Q ≠ ⊥}

theorem prime_pr (Q : Pr S) : Prime Q.1 := (prime_iff_isPrime Q.2.2).mpr Q.2.1

/-- The product of a multiset of nonzero primes. -/
def prodPr (s : Multiset (Pr S)) : Ideal S := (s.map Subtype.val).prod

theorem absNorm_prodPr (s : Multiset (Pr S)) :
    absNorm (prodPr s) = (s.map fun Q => absNorm Q.1).prod := by
  rw [prodPr, map_multiset_prod, Multiset.map_map]
  rfl

theorem normalizedFactors_prodPr (s : Multiset (Pr S)) :
    normalizedFactors (prodPr s) = s.map Subtype.val :=
  normalizedFactors_prod_of_prime fun _ hp => by
    obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.mp hp
    exact prime_pr Q

theorem prodPr_injective : Function.Injective (prodPr (S := S)) := fun s t h =>
  Multiset.map_injective Subtype.val_injective (by
    rw [← normalizedFactors_prodPr, ← normalizedFactors_prodPr, h])

theorem exists_prodPr {I : Ideal S} (hI : I ≠ ⊥) : ∃ s, prodPr s = I := by
  refine ⟨(normalizedFactors I).attach.map fun Q => ⟨Q.1, isPrime_of_prime
    (prime_of_normalized_factor _ Q.2), (prime_of_normalized_factor _ Q.2).ne_zero⟩, ?_⟩
  rw [prodPr, Multiset.map_map]
  show ((normalizedFactors I).attach.map Subtype.val).prod = I
  rw [Multiset.attach_map_val, prod_normalizedFactors_eq_self hI]

/-- **Ideals by their factors.**  For `n ≠ 0`, the ideals of norm `n` correspond to the multisets
of nonzero primes the product of whose norms is `n`. -/
theorem card_absNorm_eq_card_multiset {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal S // absNorm I = n} =
      Nat.card {s : Multiset (Pr S) // (s.map fun Q => absNorm Q.1).prod = n} := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun s : {s : Multiset (Pr S) // (s.map fun Q => absNorm Q.1).prod = n} =>
      (⟨prodPr s.1, (absNorm_prodPr s.1).trans s.2⟩ : {I : Ideal S // absNorm I = n}))
    ⟨fun s t h => Subtype.ext (prodPr_injective (congrArg Subtype.val h)), ?_⟩)).symm
  rintro ⟨I, hI⟩
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [absNorm_bot] at hI
    exact hn hI.symm
  obtain ⟨s, rfl⟩ := exists_prodPr hI0
  exact ⟨⟨s, (absNorm_prodPr s).symm.trans hI⟩, rfl⟩

theorem card_absNorm_zero [Ring.HasFiniteQuotients S] :
    Nat.card {I : Ideal S // absNorm I = 0} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((absNorm_eq_zero_iff.mp a.2).trans
    (absNorm_eq_zero_iff.mp b.2).symm)⟩, ⟨⟨⊥, absNorm_bot⟩⟩⟩

variable {S' : Type*} [CommRing S'] [IsDedekindDomain S']

/-- **Primes with the same norms give ideals with the same norms.** -/
theorem card_absNorm_eq_of_equiv [Ring.HasFiniteQuotients S] [Ring.HasFiniteQuotients S']
    (e : Pr S ≃ Pr S') (he : ∀ Q, absNorm (e Q).1 = absNorm Q.1) (n : ℕ) :
    Nat.card {I : Ideal S // absNorm I = n} = Nat.card {I : Ideal S' // absNorm I = n} := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [card_absNorm_zero, card_absNorm_zero]
  rw [card_absNorm_eq_card_multiset hn, card_absNorm_eq_card_multiset hn]
  refine Nat.card_congr (Equiv.subtypeEquiv (multisetCongr e) fun s => ?_)
  show _ = n ↔ ((s.map e).map fun Q => absNorm Q.1).prod = n
  rw [Multiset.map_map]
  simp only [Function.comp_def, he]

/-- The fibers of a map on the nonzero primes that determines their norms are finite. -/
theorem finite_fiber [Ring.HasFiniteQuotients S] {γ : Type*} (κ : Pr S → γ) (N : γ → ℕ)
    (hN : ∀ Q, absNorm Q.1 = N (κ Q)) (c : γ) : Finite {Q // κ Q = c} := by
  have := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := S) (N c)).to_subtype
  exact Finite.of_injective (fun Q : {Q // κ Q = c} =>
    (⟨Q.1.1, show absNorm Q.1.1 = N c from (hN Q.1).trans (congrArg N Q.2)⟩ :
      {I : Ideal S | absNorm I = N c}))
    fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')

/-- If maps `κ`, `κ'` on the nonzero primes determine the norms in the same way, and have fibers of
the same sizes, then the two rings have the same number of ideals of each norm. -/
theorem card_absNorm_eq_of_key [Ring.HasFiniteQuotients S] [Ring.HasFiniteQuotients S']
    {γ : Type*} (κ : Pr S → γ) (κ' : Pr S' → γ) (N : γ → ℕ)
    (hN : ∀ Q, absNorm Q.1 = N (κ Q)) (hN' : ∀ Q, absNorm Q.1 = N (κ' Q))
    (h : ∀ c, Nat.card {Q // κ Q = c} = Nat.card {Q // κ' Q = c}) (n : ℕ) :
    Nat.card {I : Ideal S // absNorm I = n} = Nat.card {I : Ideal S' // absNorm I = n} := by
  obtain ⟨e, he⟩ := exists_equiv_of_card_fiber_eq κ κ' (finite_fiber κ N hN)
    (finite_fiber κ' N hN') h
  exact card_absNorm_eq_of_equiv e (fun Q => by rw [hN', he, hN]) n

end Ideals

/-! ### The fixed fields -/

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The key of a nonzero prime of `𝓞 K`: the rational prime under it and its inertia degree. -/
noncomputable def key (H : Subgroup Gal(L/ℚ)) (Q : Pr (RK H)) : Ideal ℤ × ℕ :=
  (Q.1.under ℤ, Q.1.inertiaDeg ℤ)

omit [IsGalois ℚ L] in
theorem absNorm_eq_key (H : Subgroup Gal(L/ℚ)) (Q : Pr (RK H)) :
    absNorm Q.1 = absNorm (key H Q).1 ^ (key H Q).2 := by
  have := Q.2.1
  exact (absNorm_pow_inertiaDeg (Q.1.under ℤ) Q.1).symm

omit [IsGalois ℚ L] in
theorem under_isMaximal (H : Subgroup Gal(L/ℚ)) (Q : Pr (RK H)) : (Q.1.under ℤ).IsMaximal := by
  have := Q.2.1
  have : Q.1.IsMaximal := isMaximal_of_isPrime_of_ne_bot Q.1 Q.2.2
  infer_instance

omit [IsGalois ℚ L] in
/-- Over a rational prime `q`, the nonzero primes of key `(q, n)` are the primes over `q` of
inertia degree `n`. -/
theorem card_key_fiber (H : Subgroup Gal(L/ℚ)) (q : Ideal ℤ) [q.IsMaximal] (n : ℕ) :
    Nat.card {Q : Pr (RK H) // key H Q = (q, n)} =
      Nat.card {Q : primesOver q (RK H) // Q.1.inertiaDeg ℤ = n} :=
  Nat.card_congr
    { toFun := fun Q => ⟨⟨Q.1.1, Q.1.2.1, ⟨(congrArg Prod.fst Q.2).symm⟩⟩, congrArg Prod.snd Q.2⟩
      invFun := fun Q => ⟨⟨Q.1.1, Q.1.2.1, by
          have := Q.1.2.2
          exact ne_bot_of_liesOver_of_ne_bot (Ideal.IsMaximal.ne_bot_of_isIntegral_int q) Q.1.1⟩,
        Prod.ext Q.1.2.2.over.symm Q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The keys have fibers of the same sizes**, when the permutation characters agree. -/
theorem card_key_eq (H H' : Subgroup Gal(L/ℚ))
    (hχ : ∀ g : Gal(L/ℚ),
      Nat.card (fixedBy (Gal(L/ℚ) ⧸ H) g) = Nat.card (fixedBy (Gal(L/ℚ) ⧸ H') g))
    (c : Ideal ℤ × ℕ) :
    Nat.card {Q : Pr (RK H) // key H Q = c} = Nat.card {Q : Pr (RK H') // key H' Q = c} := by
  obtain ⟨q, n⟩ := c
  by_cases hq : q.IsMaximal
  · rw [card_key_fiber H q n, card_key_fiber H' q n]
    obtain ⟨⟨P, hP1, hP2⟩⟩ := nonempty_primesOver (S := 𝓞 L) q
    exact card_primes_inertiaDeg_eq H q P H' hχ n
  · have h0 : ∀ K : Subgroup Gal(L/ℚ), IsEmpty {Q : Pr (RK K) // key K Q = (q, n)} :=
      fun K => ⟨fun Q => hq (by
        have := under_isMaximal K Q.1
        rwa [show Q.1.1.under ℤ = q from congrArg Prod.fst Q.2] at this)⟩
    have := h0 H
    have := h0 H'
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- **Perlis, the ideals.**  If `H` and `H'` have the same permutation character, the rings of
integers of their fixed fields have the same number of ideals of each norm. -/
theorem card_absNorm_eq (H H' : Subgroup Gal(L/ℚ))
    (hχ : ∀ g : Gal(L/ℚ),
      Nat.card (fixedBy (Gal(L/ℚ) ⧸ H) g) = Nat.card (fixedBy (Gal(L/ℚ) ⧸ H') g))
    (n : ℕ) :
    Nat.card {I : Ideal (RK H) // absNorm I = n} = Nat.card {I : Ideal (RK H') // absNorm I = n} :=
  card_absNorm_eq_of_key (key H) (key H') (fun c => absNorm c.1 ^ c.2) (absNorm_eq_key H)
    (absNorm_eq_key H') (card_key_eq H H' hχ) n

/-- **Perlis's theorem.**  If `H` and `H'` have the same permutation character, their fixed fields
have the same Dedekind zeta function. -/
theorem dedekindZeta_eq (H H' : Subgroup Gal(L/ℚ))
    (hχ : ∀ g : Gal(L/ℚ),
      Nat.card (fixedBy (Gal(L/ℚ) ⧸ H) g) = Nat.card (fixedBy (Gal(L/ℚ) ⧸ H') g)) :
    dedekindZeta (IntermediateField.fixedField H) =
      dedekindZeta (IntermediateField.fixedField H') := by
  funext s
  exact LSeries_congr (fun {n} _ => by rw [card_absNorm_eq H H' hχ n]) s

end Perlis
