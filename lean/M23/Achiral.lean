/-
The results of [Janik26]: real structure in the Nielsen class `(2A, 23A, 23B)` of `M₂₃`.

Group theory, proved without hypotheses:

* `proposition_4_1`: over the six orderings of the three classes there are 42 classes of
  triples; they form 7 braid orbits of size 6, the orbits of the rows of Table 1, and
  each orbit meets each ordering in one class.
* `kappa_T`, `theorem_4_4`: the map induced by complex conjugation,
  `(a, b, c) ↦ (c⁻¹, b⁻¹, a⁻¹)` on braid orbits, is the permutation `(2 6)(3 5)` of the
  seven rows; it fixes exactly the rows `0, 1, 4`.
* `proposition_5_1`: the triple `(g₁, g₂, g₃)` of [HJLPPZ26] is conjugate to row `1`, one
  of the three fixed rows.

Arithmetic, conditional on the hypothesis `Nielsen.HurwitzData` (see `M23.RealPoints`):

* `theorem_1_1`: the Hurwitz algebra has a real point, by parity alone;
* `theorem_1_2`: it has degree 7 and exactly three real points.

[Janik26] J. A. Janik, Real structure in the Nielsen class (2, 23A, 23B) of M23.
[HJLPPZ26] X. Huang, B. Jackson, K.-H. Lee, B. Poonen, R. Pries, S. Zhang, The Mathieu
group M23 is a Galois group over Q.
-/
import M23.Passport
import M23.RealPoints

namespace Mathieu

open M23.Kit M23.Data Nielsen Nielsen.Triple

/-! ### Proposition 4.1 -/

/-- **[Janik26, Proposition 4.1].**  The 42 classes of triples realizing the six orderings
of `(2A, 23A, 23B)` form 7 braid orbits of size 6, each containing exactly one class of
each ordering.  The orbits are those of the seven rows of Table 1. -/
theorem proposition_4_1 :
    (NiInAll C2A C23A C23B).ncard = 42 ∧
    NiInAll C2A C23A C23B = ⋃ i, braidOrbit (cls (T i)) ∧
    (∀ i, (braidOrbit (cls (T i))).ncard = 6) ∧
    (∀ i j, braidOrbit (cls (T i)) = braidOrbit (cls (T j)) → i = j) ∧
    ∀ i,
      braidOrbit (cls (T i)) ∩ NiIn C2A C23A C23B = {cls (T i)} ∧
      braidOrbit (cls (T i)) ∩ NiIn C23A C2A C23B = {q₁ (cls (T i))} ∧
      braidOrbit (cls (T i)) ∩ NiIn C2A C23B C23A = {q₂ (cls (T i))} ∧
      braidOrbit (cls (T i)) ∩ NiIn C23B C2A C23A = {q₁ (q₂ (cls (T i)))} ∧
      braidOrbit (cls (T i)) ∩ NiIn C23A C23B C2A = {q₂ (q₁ (cls (T i)))} ∧
      braidOrbit (cls (T i)) ∩ NiIn C23B C23A C2A = {q₁ (q₂ (q₁ (cls (T i))))} := by
  have hT : ∀ i, cls (T i) ∈ NiIn C2A C23A C23B := fun i => ⟨T i, T_mem i, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ncard_NiInAll C2A_ne_C23A C2A_ne_C23B C23A_ne_C23B, ncard_NiIn]
  · rw [NiInAll_eq_iUnion, NiIn_eq]
    ext y
    simp
  · exact fun i => ncard_braidOrbit C2A_ne_C23A C2A_ne_C23B C23A_ne_C23B (hT i)
  · intro i j h
    exact cls_T_injective
      (braidOrbit_injOn C2A_ne_C23A C2A_ne_C23B C23A_ne_C23B (hT i) (hT j) h)
  · exact fun i => braidOrbit_inter_all C2A_ne_C23A C2A_ne_C23B C23A_ne_C23B (hT i)

/-! ### Theorem 4.4 -/

theorem kappaL_ok : kappaL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

/-- An element of `M₂₃` carrying `(g₁, cᵢ⁻¹, bᵢ⁻¹)` to a row of Table 1. -/
def hκ (i : Fin 7) : P23 := permAt kappaL kappaL_ok i

@[codes] theorem code_hκ (i : Fin 7) : code (hκ i) = (kappaL.getD i idPair).1 :=
  code_permAt _ _ _
@[codes] theorem code_hκ_inv (i : Fin 7) : code (hκ i)⁻¹ = (kappaL.getD i idPair).2 :=
  code_permAt_inv _ _ _

/-- The permutation `(2 6)(3 5)` of the seven rows of Table 1. -/
def π : Equiv.Perm (Fin 7) := Equiv.swap 2 6 * Equiv.swap 3 5

theorem π_fixed (i : Fin 7) : π i = i ↔ i = 0 ∨ i = 1 ∨ i = 4 := by
  revert i
  decide

theorem hκ_mem (i : Fin 7) : hκ i ∈ M23 := by fin_cases i <;> mem_M23

theorem hκ_a (i : Fin 7) : hκ i * g₁⁻¹ * (hκ i)⁻¹ = g₁ := by fin_cases i <;> by_codes

theorem hκ_b (i : Fin 7) : hκ i * (c i)⁻¹ * (hκ i)⁻¹ = b (π i) := by
  fin_cases i <;> by_codes

theorem hκ_c (i : Fin 7) : hκ i * (b i)⁻¹ * (hκ i)⁻¹ = c (π i) := by
  fin_cases i <;> by_codes

/-- The map `(a, b, c) ↦ (a⁻¹, c⁻¹, b⁻¹)` sends row `i` of Table 1 to row `π i`, up to
conjugation in `M₂₃`. -/
theorem kappa_T (i : Fin 7) : kappaCls (cls (T i)) = cls (T (π i)) := by
  rw [kappaCls_cls, cls_eq_iff]
  exact ⟨⟨hκ i, hκ_mem i⟩,
    Triple.ext (Subtype.ext (hκ_a i)) (Subtype.ext (hκ_b i)) (Subtype.ext (hκ_c i))⟩

theorem kappa_T_fixed (i : Fin 7) :
    kappaCls (cls (T i)) = cls (T i) ↔ i = 0 ∨ i = 1 ∨ i = 4 := by
  rw [kappa_T, ← π_fixed]
  exact ⟨fun h => cls_T_injective h, fun h => by rw [h]⟩

/-- The braid orbit of the tuple `(cᵢ⁻¹, bᵢ⁻¹, g₁⁻¹)` of the complex conjugate cover is
the braid orbit of row `π i`. -/
theorem mirror_T (i : Fin 7) :
    braidOrbit (cls (mirror (T i))) = braidOrbit (cls (T (π i))) := by
  rw [braidOrbit_mirror (T_mem i).2.2.2.1, kappa_T]

/-- **[Janik26, Theorem 4.4], group-theoretic form.**  The involution induced on the seven
braid orbits by `(g₁, g₂, g₃) ↦ (g₃⁻¹, g₂⁻¹, g₁⁻¹)` is `(2 6)(3 5)` in the numbering of
Table 1.  It fixes exactly the three orbits `0, 1, 4`. -/
theorem theorem_4_4 :
    (∀ i, braidOrbit (cls (mirror (T i))) = braidOrbit (cls (T (π i)))) ∧
    (∀ i, braidOrbit (cls (mirror (T i))) = braidOrbit (cls (T i)) ↔ i = 0 ∨ i = 1 ∨ i = 4) ∧
    {x ∈ NiIn C2A C23A C23B | kappaCls x = x} = {cls (T 0), cls (T 1), cls (T 4)} ∧
    {x ∈ NiIn C2A C23A C23B | kappaCls x = x}.ncard = 3 := by
  have hT : ∀ i, cls (T i) ∈ NiIn C2A C23A C23B := fun i => ⟨T i, T_mem i, rfl⟩
  have hset : {x ∈ NiIn C2A C23A C23B | kappaCls x = x} = {cls (T 0), cls (T 1), cls (T 4)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hfix⟩
      rw [NiIn_eq] at hx
      obtain ⟨i, rfl⟩ := hx
      rcases (kappa_T_fixed i).mp hfix with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hT 0, (kappa_T_fixed 0).mpr (Or.inl rfl)⟩
      · exact ⟨hT 1, (kappa_T_fixed 1).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hT 4, (kappa_T_fixed 4).mpr (Or.inr (Or.inr rfl))⟩
  refine ⟨mirror_T, fun i => ?_, hset, ?_⟩
  · rw [mirror_T, ← π_fixed]
    constructor
    · intro h
      exact cls_T_injective
        (braidOrbit_injOn C2A_ne_C23A C2A_ne_C23B C23A_ne_C23B (hT _) (hT _) h)
    · intro h
      rw [h]
  · rw [hset, Set.ncard_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · exact fun h => absurd (cls_T_injective h) (by decide)
    · exact fun h => absurd (cls_T_injective h) (by decide)
    · exact fun h => absurd (cls_T_injective h) (by decide)

/-! ### Proposition 5.1 -/

/-- The triple `(g₁, g₂, g₃)` printed in [HJLPPZ26, Section 3.1]. -/
def THJ : Triple M23 := ⟨G₁, G₂, G₃⟩

/-- An element of `M₂₃` carrying `(g₁, g₂, g₃)` to row 1 of Table 1. -/
def hHJ' : P23 := ofPair hHJ.1 hHJ.2 (by decide +kernel)

@[codes] theorem code_hHJ' : code hHJ' = hHJ.1 := code_ofPair _ _ _
@[codes] theorem code_hHJ'_inv : code hHJ'⁻¹ = hHJ.2 := code_ofPair_inv _ _ _

theorem hHJ'_mem : hHJ' ∈ M23 := by mem_M23

/-- **[Janik26, Proposition 5.1].**  The triple of [HJLPPZ26] is conjugate in `M₂₃` to row
1 of Table 1. -/
theorem proposition_5_1 : cls THJ = cls (T 1) := by
  rw [cls_eq_iff]
  refine ⟨⟨hHJ', hHJ'_mem⟩, Triple.ext (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · show hHJ' * g₁ * hHJ'⁻¹ = g₁
    by_codes
  · show hHJ' * g₂ * hHJ'⁻¹ = b 1
    by_codes
  · show hHJ' * g₃ * hHJ'⁻¹ = c 1
    by_codes

/-- The triple of [HJLPPZ26] is in the Nielsen class. -/
theorem THJ_mem : THJ ∈ Ni C2A C23A C23B := by
  rw [← cls_mem_NiIn, proposition_5_1]
  exact ⟨T 1, T_mem 1, rfl⟩

/-- **[Janik26, Theorem 1.3].**  The class of the triple of [HJLPPZ26] is fixed by the
involution of Theorem 4.4: its braid orbit is the braid orbit of the tuple of the complex
conjugate cover. -/
theorem theorem_1_3 :
    kappaCls (cls THJ) = cls THJ ∧
      braidOrbit (cls (mirror THJ)) = braidOrbit (cls THJ) := by
  have h : kappaCls (cls THJ) = cls THJ := by
    rw [proposition_5_1]
    exact (kappa_T_fixed 1).mpr (Or.inr (Or.inl rfl))
  exact ⟨h, by rw [braidOrbit_mirror THJ_mem.2.2.2.1, h]⟩

/-! ### Theorems 1.1 and 1.2, conditional on the hypothesis from geometry -/

section Arithmetic

variable {L : Type*} [CommRing L] [Algebra ℚ L] (D : HurwitzData C2A C23A C23B L)
include D

/-- The Hurwitz algebra has degree 7: it has seven complex points. -/
theorem card_complexPt : Nat.card (L →ₐ[ℚ] ℂ) = 7 := by
  rw [D.card_complexPt, ncard_NiIn]

/-- **[Janik26, Theorem 1.1].**  The Hurwitz space has a real point.  The proof uses only
that the number of classes is odd. -/
theorem theorem_1_1 : Nonempty (L →ₐ[ℚ] ℝ) :=
  D.nonempty_realPt_of_odd (by rw [ncard_NiIn]; decide)

/-- **[Janik26, Theorem 1.2].**  The Hurwitz space has exactly three real points: the
algebra `L` of degree 7 has exactly three real embeddings. -/
theorem theorem_1_2 : Nat.card (L →ₐ[ℚ] ℝ) = 3 := by
  rw [D.card_realPt]
  exact theorem_4_4.2.2.2

end Arithmetic

end Mathieu
