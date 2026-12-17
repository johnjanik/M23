/-
Perlis's theorem, the primes of an intermediate field.

Let `L` be a number field, Galois over `ℚ` with group `G`, let `H ≤ G` with fixed field `K`, and
let `P` be a prime of `𝓞 L` over a rational prime `p`, with decomposition group `D` and inertia
group `I`.

* `psi`: the map `G ⧸ H → {primes of 𝓞 K over p}`, `g H ↦ (g⁻¹ P) ∩ 𝓞 K`.  It is onto
  (`psi_surjective`), and two cosets have the same image exactly when they are in the same
  `D`-orbit (`psi_eq_iff`).
* `inertiaDeg_psi_mul`: the inertia degree of `psi (g H)` over `p`, times the size of the
  `I`-orbit of `g H`, is the size of its `D`-orbit.  This is the classical description of the
  splitting of `p` in `K` by the double cosets `H \ G / D`.
* `exists_generator`: `D / I` is cyclic (it is the Galois group of the residue fields).
* `psiY`: `psi` on the `I`-orbits of `G ⧸ H`.  Its fibers are the `D`-orbits (`psiY_eq_iff`) and
  the inertia degree of `psiY y` is the size of the `D`-orbit of `y` (`inertiaDeg_psiY`), so `n`
  times the number of primes over `p` of inertia degree `n` is the number of `I`-orbits whose
  `D`-orbit has `n` elements (`card_orbitSize_eq_mul`).
* `card_primes_inertiaDeg_eq`: if the permutation characters of `G` on `G ⧸ H` and on `G ⧸ H'`
  agree, then for every `n` the fixed fields of `H` and `H'` have the same number of primes over
  `p` of inertia degree `n`.
-/
import M23.PerlisGroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Finite.Basic

namespace Perlis

open NumberField Ideal MulAction
open scoped Pointwise

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] (H : Subgroup Gal(L/ℚ))

instance isGaloisGroup_fixedField : IsGaloisGroup H (IntermediateField.fixedField H) L :=
  IsGaloisGroup.subgroup Gal(L/ℚ) ℚ L H

instance isGaloisGroup_fixedField_int :
    IsGaloisGroup H (𝓞 (IntermediateField.fixedField H)) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing H (𝓞 (IntermediateField.fixedField H)) (𝓞 L)
    (IntermediateField.fixedField H) L

/-- The ring of integers of the fixed field of `H`. -/
abbrev RK := 𝓞 (IntermediateField.fixedField H)

variable (p : Ideal ℤ) [p.IsMaximal] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p]

/-! ### Decomposition and inertia -/

omit [IsGalois ℚ L] [P.IsPrime] in
theorem conj_mem_inertia {d : Gal(L/ℚ)} (hd : d ∈ stabilizer Gal(L/ℚ) P) {τ : Gal(L/ℚ)}
    (hτ : τ ∈ inertia Gal(L/ℚ) P) : d * τ * d⁻¹ ∈ inertia Gal(L/ℚ) P := by
  rw [mem_inertia] at hτ ⊢
  intro x
  have h1 : d • (τ • (d⁻¹ • x) - d⁻¹ • x) ∈ d • P := smul_mem_pointwise_smul d _ P (hτ _)
  rw [show d • P = P from hd] at h1
  simpa [mul_smul, smul_sub] using h1

instance fact_le_normalizer :
    Fact (stabilizer Gal(L/ℚ) P ≤ Subgroup.normalizer (inertia Gal(L/ℚ) P : Set Gal(L/ℚ))) := by
  refine ⟨fun d hd => Subgroup.mem_normalizer_iff.mpr fun τ => ⟨fun h => conj_mem_inertia P hd h,
    fun h => ?_⟩⟩
  have := conj_mem_inertia P (Subgroup.inv_mem _ hd) h
  simpa [mul_assoc] using this

omit [IsGalois ℚ L] [P.IsPrime] in
theorem inertia_le_stabilizer' : inertia Gal(L/ℚ) P ≤ stabilizer Gal(L/ℚ) P :=
  inertia_le_stabilizer P

include p in
omit [IsGalois ℚ L] in
theorem isMaximal_P : P.IsMaximal :=
  Ideal.isMaximal_of_isPrime_of_ne_bot P
    (ne_bot_of_liesOver_of_ne_bot (Ideal.IsMaximal.ne_bot_of_isIntegral_int p) P)

include p in
/-- **`D / I` is cyclic**: every element of the decomposition group is `σ^k τ` with `τ` in the
inertia group. -/
theorem exists_generator : ∃ σ : stabilizer Gal(L/ℚ) P, ∀ d : stabilizer Gal(L/ℚ) P,
    ∃ k : ℕ, ((σ : Gal(L/ℚ)) ^ k)⁻¹ * d ∈ inertia Gal(L/ℚ) P := by
  have := isMaximal_P p P
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field p
  have hcyc : IsCyclic (stabilizer Gal(L/ℚ) P ⧸ inertia (stabilizer Gal(L/ℚ) P) P) :=
    isCyclic_of_surjective (Ideal.Quotient.stabilizerQuotientInertiaEquiv Gal(L/ℚ) p P).symm
      (Ideal.Quotient.stabilizerQuotientInertiaEquiv Gal(L/ℚ) p P).symm.surjective
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨σ, fun d => ?_⟩
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (d : _ ⧸ _))
  refine ⟨k, ?_⟩
  have hk' : ((σ ^ k : stabilizer Gal(L/ℚ) P) : _ ⧸ inertia (stabilizer Gal(L/ℚ) P) P) = d := by
    rw [QuotientGroup.mk_pow]; exact hk
  rw [QuotientGroup.eq, mem_inertia] at hk'
  rw [mem_inertia]
  intro x
  exact hk' x

/-! ### The map from cosets to primes -/

/-- The prime of `𝓞 K` under a prime of `𝓞 L` over `p`. -/
noncomputable def underK (Q : primesOver p (𝓞 L)) : primesOver p (RK H) :=
  haveI := Q.2.1; haveI := Q.2.2; primesOver.mk p (Q.1.under (RK H))

omit [IsGalois ℚ L] [p.IsMaximal] in
theorem coe_underK (Q : primesOver p (𝓞 L)) : (underK H p Q).1 = Q.1.under (RK H) := rfl

theorem under_smul_of_mem {h : Gal(L/ℚ)} (hh : h ∈ H) (Q : Ideal (𝓞 L)) :
    (h • Q).under (RK H) = Q.under (RK H) :=
  Ideal.under_smul (A := RK H) Q (⟨h, hh⟩ : H)

/-- The prime `(g⁻¹ P) ∩ 𝓞 K` of the coset `g H`. -/
noncomputable def psi : Gal(L/ℚ) ⧸ H → primesOver p (RK H) :=
  Quotient.lift (fun g => underK H p (primesOver.mk p (g⁻¹ • P))) (by
    intro a b hab
    have hab : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    apply Subtype.ext
    change (a⁻¹ • P).under (RK H) = (b⁻¹ • P).under (RK H)
    have hb : b⁻¹ = (a⁻¹ * b)⁻¹ * a⁻¹ := by group
    rw [hb, mul_smul, under_smul_of_mem H (H.inv_mem hab)])

omit [p.IsMaximal] in
theorem psi_mk (g : Gal(L/ℚ)) :
    (psi H p P (g : Gal(L/ℚ) ⧸ H)).1 = (g⁻¹ • P).under (RK H) := rfl

omit [p.IsMaximal] in
theorem psi_surjective : Function.Surjective (psi H p P) := by
  rintro ⟨q, hq1, hq2⟩
  -- a prime of `𝓞 L` over `q`
  obtain ⟨⟨Q, hQ1, hQ2⟩⟩ := nonempty_primesOver (S := 𝓞 L) q
  have hQp : Q.LiesOver p := LiesOver.trans Q q p
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isGaloisGroup p P Q Gal(L/ℚ)
  refine ⟨(g⁻¹ : Gal(L/ℚ)), Subtype.ext ?_⟩
  rw [psi_mk, inv_inv, hg]
  exact (over_def Q q).symm

omit [p.IsMaximal] in
theorem psi_eq_iff (x y : Gal(L/ℚ) ⧸ H) :
    psi H p P x = psi H p P y ↔ y ∈ orbit (stabilizer Gal(L/ℚ) P) x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction y using QuotientGroup.induction_on with
  | H b =>
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rw [psi_mk, psi_mk] at h'
    -- `a⁻¹ P` and `b⁻¹ P` lie over the same prime `q` of `𝓞 K`
    set q := (a⁻¹ • P).under (RK H) with hq
    have h1 : (a⁻¹ • P).LiesOver q := ⟨hq⟩
    have h2 : (b⁻¹ • P).LiesOver q := ⟨h'⟩
    obtain ⟨⟨h, hh⟩, hh'⟩ := exists_smul_eq_of_isGaloisGroup q (a⁻¹ • P) (b⁻¹ • P) H
    have hd : b * h * a⁻¹ ∈ stabilizer Gal(L/ℚ) P := by
      rw [mem_stabilizer_iff]
      have : (h : Gal(L/ℚ)) • (a⁻¹ • P) = b⁻¹ • P := hh'
      rw [mul_smul, mul_smul, this, smul_inv_smul]
    refine ⟨⟨b * h * a⁻¹, hd⟩, ?_⟩
    show ((b * h * a⁻¹ * a : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) = b
    rw [inv_mul_cancel_right, QuotientGroup.eq]
    simpa using H.inv_mem hh
  · rintro ⟨d, hd⟩
    have hd' : ((d * a : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) = b := hd
    rw [← hd']
    apply Subtype.ext
    rw [psi_mk, psi_mk, mul_inv_rev, mul_smul]
    congr 2
    have : (d : Gal(L/ℚ))⁻¹ • P = P := by
      rw [inv_smul_eq_iff]
      exact d.2.symm
    exact this.symm

/-! ### Inertia degrees -/

omit [IsGalois ℚ L] in
theorem natCard_stabilizer_sub {X : Type*} [MulAction Gal(L/ℚ) X] (D : Subgroup Gal(L/ℚ)) (x : X) :
    Nat.card (stabilizer D x) = Nat.card {d : Gal(L/ℚ) // d ∈ D ∧ d • x = x} :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ D) (fun d => d • x = x))

omit [IsGalois ℚ L] in
theorem natCard_stabilizer_H (Q : Ideal (𝓞 L)) :
    Nat.card (stabilizer H Q) = Nat.card {h : Gal(L/ℚ) // h ∈ H ∧ h • Q = Q} :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ H) (fun h => h • Q = Q))

omit [IsGalois ℚ L] in
theorem natCard_inertia_H (Q : Ideal (𝓞 L)) :
    Nat.card (inertia H Q) = Nat.card {h : Gal(L/ℚ) // h ∈ H ∧ h ∈ inertia Gal(L/ℚ) Q} :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ H) (· ∈ inertia Gal(L/ℚ) Q))

omit [IsGalois ℚ L] [P.IsPrime] in
/-- The stabilizer of `g H` in `D` is conjugate to the stabilizer of `g⁻¹ P` in `H`. -/
theorem card_stabilizer_coset (g : Gal(L/ℚ)) :
    Nat.card (stabilizer (stabilizer Gal(L/ℚ) P) (g : Gal(L/ℚ) ⧸ H)) =
      Nat.card (stabilizer H (g⁻¹ • P)) := by
  rw [natCard_stabilizer_sub, natCard_stabilizer_H]
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g⁻¹).toEquiv fun d => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv,
    mem_stabilizer_iff, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := H.inv_mem h2
      simpa [mul_assoc] using this
    · rw [mul_smul, mul_smul, smul_inv_smul, h1]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [mul_smul, mul_smul, smul_inv_smul] at h2
      exact smul_left_cancel _ h2
    · have := H.inv_mem h1
      simpa [mul_assoc] using this

omit [IsGalois ℚ L] [P.IsPrime] in
/-- The stabilizer of `g H` in `I` is conjugate to the inertia group of `g⁻¹ P` in `H`. -/
theorem card_stabilizer_coset_inertia (g : Gal(L/ℚ)) :
    Nat.card (stabilizer (inertia Gal(L/ℚ) P) (g : Gal(L/ℚ) ⧸ H)) =
      Nat.card (inertia H (g⁻¹ • P)) := by
  rw [natCard_stabilizer_sub, natCard_inertia_H]
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g⁻¹).toEquiv fun d => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv,
    MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, inertia_smul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by simpa [mul_assoc] using h1⟩
    have := H.inv_mem h2
    simpa [mul_assoc] using this
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [mul_assoc] using h2, ?_⟩
    have := H.inv_mem h1
    simpa [mul_assoc] using this

/-- **The inertia degree of `psi (g H)`**: times the size of the `I`-orbit of `g H`, it is the size
of the `D`-orbit. -/
theorem inertiaDeg_psi_mul (x : Gal(L/ℚ) ⧸ H) :
    (psi H p P x).1.inertiaDeg ℤ * (orbit (inertia Gal(L/ℚ) P) x).ncard =
      (orbit (stabilizer Gal(L/ℚ) P) x).ncard := by
  induction x using QuotientGroup.induction_on with
  | H g =>
  set Q := g⁻¹ • P with hQ
  set q := Q.under (RK H) with hq
  have hQp : Q.LiesOver p := inferInstance
  -- the four group orders
  have hD := card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/ℚ)) p P
  have hH : Nat.card (stabilizer H Q) = Nat.card (inertia H Q) * Q.inertiaDeg (RK H) :=
    card_stabilizer_eq_card_inertia_mul_finrank (G := H) q Q
  have htower : Q.inertiaDeg ℤ = q.inertiaDeg ℤ * Q.inertiaDeg (RK H) := inertiaDeg_tower q Q
  have hsmul : Q.inertiaDeg ℤ = P.inertiaDeg ℤ := inertiaDeg_smul ℤ P g⁻¹
  have horbD := Nat.card_congr (orbitProdStabilizerEquivGroup (stabilizer Gal(L/ℚ) P)
    (g : Gal(L/ℚ) ⧸ H))
  have horbI := Nat.card_congr (orbitProdStabilizerEquivGroup (inertia Gal(L/ℚ) P)
    (g : Gal(L/ℚ) ⧸ H))
  rw [Nat.card_prod, card_stabilizer_coset] at horbD
  rw [Nat.card_prod, card_stabilizer_coset_inertia] at horbI
  rw [Nat.card_coe_set_eq, ← hQ] at horbD horbI
  rw [psi_mk]
  have hpos1 : 0 < Nat.card (inertia H Q) := Nat.card_pos
  have hpos2 : 0 < Q.inertiaDeg (RK H) := inertiaDeg_pos Q (RK H)
  -- `|D x| |Stab_H Q| = |D| = |I| f = |I x| |In_H Q| f`
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos1 hpos2)
  calc q.inertiaDeg ℤ * (orbit (inertia Gal(L/ℚ) P) (g : Gal(L/ℚ) ⧸ H)).ncard *
        (Nat.card (inertia H Q) * Q.inertiaDeg (RK H))
      = (orbit (inertia Gal(L/ℚ) P) (g : Gal(L/ℚ) ⧸ H)).ncard * Nat.card (inertia H Q) *
          (q.inertiaDeg ℤ * Q.inertiaDeg (RK H)) := by ring
    _ = Nat.card (inertia Gal(L/ℚ) P) * P.inertiaDeg ℤ := by rw [horbI, ← htower, hsmul]
    _ = (orbit (stabilizer Gal(L/ℚ) P) (g : Gal(L/ℚ) ⧸ H)).ncard *
          (Nat.card (inertia H Q) * Q.inertiaDeg (RK H)) := by rw [← hD, ← horbD, hH]

/-! ### The orbits of the inertia group -/

omit [IsGalois ℚ L] [P.IsPrime] in
theorem mem_orbit_stabilizer_of_inertia {x y : Gal(L/ℚ) ⧸ H}
    (h : x ∈ orbit (inertia Gal(L/ℚ) P) y) : x ∈ orbit (stabilizer Gal(L/ℚ) P) y := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨⟨τ, inertia_le_stabilizer' P τ.2⟩, hτ⟩

/-- `psi` on the `I`-orbits of `G ⧸ H`. -/
noncomputable def psiY : Orb (inertia Gal(L/ℚ) P) (Gal(L/ℚ) ⧸ H) → primesOver p (RK H) :=
  Quotient.lift (psi H p P) fun x y hxy => by
    rw [psi_eq_iff]
    exact mem_orbit_symm.mp (mem_orbit_stabilizer_of_inertia H P (orbitRel_apply.mp hxy))

omit [p.IsMaximal] in
theorem psiY_mk (x : Gal(L/ℚ) ⧸ H) : psiY H p P (Quotient.mk'' x) = psi H p P x := rfl

omit [p.IsMaximal] in
theorem psiY_surjective : Function.Surjective (psiY H p P) := by
  intro Q
  obtain ⟨x, hx⟩ := psi_surjective H p P Q
  exact ⟨Quotient.mk'' x, hx⟩

omit [p.IsMaximal] in
/-- The fibers of `psiY` are the orbits of the decomposition group. -/
theorem psiY_eq_iff (y z : Orb (inertia Gal(L/ℚ) P) (Gal(L/ℚ) ⧸ H)) :
    psiY H p P y = psiY H p P z ↔ z ∈ orbit (stabilizer Gal(L/ℚ) P) y := by
  induction y using Quotient.inductionOn' with | h x => ?_
  induction z using Quotient.inductionOn' with | h w => ?_
  rw [psiY_mk, psiY_mk, psi_eq_iff]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    have hd2 : (Quotient.mk'' ((d : Gal(L/ℚ)) • x) : Orb (inertia Gal(L/ℚ) P) (Gal(L/ℚ) ⧸ H)) =
        Quotient.mk'' w := hd
    obtain ⟨τ, hτ⟩ := (mk_eq_mk_iff (inertia Gal(L/ℚ) P)).mp hd2
    have hτ' : (τ : Gal(L/ℚ)) • w = (d : Gal(L/ℚ)) • x := hτ
    refine ⟨⟨(τ : Gal(L/ℚ))⁻¹ * d,
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (inertia_le_stabilizer' P τ.2)) d.2⟩, ?_⟩
    show ((τ : Gal(L/ℚ))⁻¹ * d) • x = w
    rw [mul_smul, ← hτ', inv_smul_smul]

/-- **The inertia degree of `psiY y` is the size of the `D`-orbit of `y`.** -/
theorem inertiaDeg_psiY (y : Orb (inertia Gal(L/ℚ) P) (Gal(L/ℚ) ⧸ H)) :
    (psiY H p P y).1.inertiaDeg ℤ = (orbit (stabilizer Gal(L/ℚ) P) y).ncard := by
  induction y using Quotient.inductionOn' with | h x => ?_
  rw [psiY_mk]
  have h1 := inertiaDeg_psi_mul H p P x
  rw [card_orbit_eq (stabilizer Gal(L/ℚ) P) (inertia Gal(L/ℚ) P) (inertia_le_stabilizer' P) x]
    at h1
  have hpos : 0 < (orbit (inertia Gal(L/ℚ) P) x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (nonempty_orbit x)
  exact Nat.eq_of_mul_eq_mul_right hpos h1

/-- **Counting primes by orbits.**  `n` times the number of primes of `K` over `p` of inertia
degree `n` is the number of `I`-orbits of `G ⧸ H` whose `D`-orbit has `n` elements. -/
theorem card_orbitSize_eq_mul (n : ℕ) :
    Nat.card {y : Orb (inertia Gal(L/ℚ) P) (Gal(L/ℚ) ⧸ H) //
        (orbit (stabilizer Gal(L/ℚ) P) y).ncard = n} =
      n * Nat.card {Q : primesOver p (RK H) // Q.1.inertiaDeg ℤ = n} := by
  have : Finite (primesOver p (RK H)) := Finite.of_surjective _ (psiY_surjective H p P)
  show Nat.card {y : Orb (inertia Gal(L/ℚ) P) (Gal(L/ℚ) ⧸ H) |
        (orbit (stabilizer Gal(L/ℚ) P) y).ncard = n} =
      n * Nat.card {Q : primesOver p (RK H) | Q.1.inertiaDeg ℤ = n}
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  refine M23.Kit.ncard_eq_mul_of_fibers (psiY H p P) _ _ (fun y (hy : _ = n) =>
    show _ = n from (inertiaDeg_psiY H p P y).trans hy) n ?_
  intro Q (hQ : Q.1.inertiaDeg ℤ = n)
  obtain ⟨y₀, rfl⟩ := psiY_surjective H p P Q
  have hset : {y | y ∈ {y : Orb (inertia Gal(L/ℚ) P) (Gal(L/ℚ) ⧸ H) |
      (orbit (stabilizer Gal(L/ℚ) P) y).ncard = n} ∧ psiY H p P y = psiY H p P y₀} =
      orbit (stabilizer Gal(L/ℚ) P) y₀ := by
    ext y
    constructor
    · rintro ⟨-, hy⟩
      exact (psiY_eq_iff H p P y₀ y).mp hy.symm
    · intro hy
      have hy' := (psiY_eq_iff H p P y₀ y).mpr hy
      refine ⟨?_, hy'.symm⟩
      show (orbit (stabilizer Gal(L/ℚ) P) y).ncard = n
      rw [← inertiaDeg_psiY H p P y, ← hy']
      exact hQ
  rw [hset, ← inertiaDeg_psiY H p P y₀]
  exact hQ

omit [IsGalois ℚ L] [p.IsMaximal] in
theorem inertiaDeg_ne_zero (K : Subgroup Gal(L/ℚ)) (Q : primesOver p (RK K)) :
    Q.1.inertiaDeg ℤ ≠ 0 := by
  have := Q.2.1
  exact (inertiaDeg_pos Q.1 ℤ).ne'

include P in
/-- **Perlis, the primes.**  If the permutation characters of `G` on `G ⧸ H` and on `G ⧸ H'` agree,
then for every `n` the fixed fields of `H` and of `H'` have the same number of primes over `p` of
inertia degree `n`. -/
theorem card_primes_inertiaDeg_eq (H' : Subgroup Gal(L/ℚ))
    (hχ : ∀ g : Gal(L/ℚ),
      Nat.card (fixedBy (Gal(L/ℚ) ⧸ H) g) = Nat.card (fixedBy (Gal(L/ℚ) ⧸ H') g))
    (n : ℕ) :
    Nat.card {Q : primesOver p (RK H) // Q.1.inertiaDeg ℤ = n} =
      Nat.card {Q : primesOver p (RK H') // Q.1.inertiaDeg ℤ = n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ K : Subgroup Gal(L/ℚ),
        IsEmpty {Q : primesOver p (RK K) // Q.1.inertiaDeg ℤ = 0} :=
      fun K => ⟨fun Q => inertiaDeg_ne_zero p K Q.1 Q.2⟩
    have := h0 H
    have := h0 H'
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  · obtain ⟨σ, hσ⟩ := exists_generator p P
    have h := card_orbitSize_eq (X := Gal(L/ℚ) ⧸ H) (X' := Gal(L/ℚ) ⧸ H')
      (inertia_le_stabilizer' P) σ hσ (fun g _ => hχ g) hn
    rw [card_orbitSize_eq_mul H p P, card_orbitSize_eq_mul H' p P] at h
    exact Nat.eq_of_mul_eq_mul_left hn h

end Perlis
