/-
Perlis's theorem, the group theory.

Let a group `G` act on a finite set `X`, and let `I ≤ D` be subgroups of `G` with `D` normalizing
`I` (an inertia group inside a decomposition group).  The orbits of `I` form a set
`Orb I X` on which `D` acts.

* `card_orbit_eq`: `|D x| = |D [x]| · |I x|`; a `D`-orbit of `X` is the union of `|D [x]|` orbits of
  `I`, all of the same size.
* `card_mul_card_fixedBy`: the twisted Burnside lemma `|I| · |Fix(d)| = ∑_{τ ∈ I} |Fix_X(d τ)|`,
  where `Fix(d)` is the set of `I`-orbits that `d` maps to themselves.
* If every element of `D` is `σ^k τ` with `τ ∈ I`, then `σ^k [x] = [x]` exactly when `|D [x]|`
  divides `k` (`pow_smul_eq_iff`), so the fixed points of `σ^k` are counted by the divisors of `k`
  (`card_fixedBy_pow`).
* `card_orbitSize_eq`: two finite `G`-sets with the same permutation character on `D` have, for
  every `n`, the same number of `I`-orbits whose `D`-orbit has `n` elements.
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.Divisors
import M23.Kit.Count

namespace Perlis

open MulAction Function

/-! ### Divisor sums -/

/-- Two functions with the same divisor sums at every positive integer agree at every positive
integer. -/
theorem eq_of_sum_divisors_eq {W W' : ℕ → ℕ}
    (h : ∀ k, 0 < k → ∑ n ∈ k.divisors, W n = ∑ n ∈ k.divisors, W' n) :
    ∀ n, 0 < n → W n = W' n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hk := h n hn
    rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons, Finset.sum_cons,
      Finset.sum_congr rfl fun m hm => ih m (Nat.mem_properDivisors.mp hm).2
        (Nat.pos_of_mem_properDivisors hm)] at hk
    exact Nat.add_right_cancel hk

/-! ### The action on the orbits of a normalized subgroup -/

variable {G X : Type*} [Group G] [MulAction G X] (D I : Subgroup G)

/-- The orbits of `I` in `X`. -/
abbrev Orb (I : Subgroup G) (X : Type*) [MulAction G X] := orbitRel.Quotient I X

variable [hDI : Fact (D ≤ Subgroup.normalizer (I : Set G))]

theorem conj_mem {d : G} (hd : d ∈ D) {τ : G} (hτ : τ ∈ I) : d * τ * d⁻¹ ∈ I :=
  (Subgroup.mem_normalizer_iff.mp (hDI.out hd) τ).mp hτ

theorem conj_mem' {d : G} (hd : d ∈ D) {τ : G} (hτ : τ ∈ I) : d⁻¹ * τ * d ∈ I := by
  simpa using conj_mem D I (D.inv_mem hd) hτ

theorem smul_mem_orbit {d : G} (hd : d ∈ D) {a b : X} (hab : a ∈ orbit I b) :
    d • a ∈ orbit I (d • b) := by
  obtain ⟨τ, rfl⟩ := hab
  refine ⟨⟨d * τ * d⁻¹, conj_mem D I hd τ.2⟩, ?_⟩
  show (d * τ * d⁻¹) • d • b = d • (τ : G) • b
  simp only [smul_smul, inv_mul_cancel_right]

instance : SMul D (Orb I X) where
  smul d := Quotient.map' (fun x => (d : G) • x) fun _ _ hab => smul_mem_orbit D I d.2 hab

@[simp] theorem smul_mk (d : D) (x : X) :
    d • (Quotient.mk'' x : Orb I X) = Quotient.mk'' ((d : G) • x) := rfl

instance : MulAction D (Orb I X) where
  one_smul y := Quotient.inductionOn' y fun x => congrArg Quotient.mk'' (one_smul G x)
  mul_smul d e y := Quotient.inductionOn' y fun x =>
    congrArg Quotient.mk'' (mul_smul (d : G) (e : G) x)

theorem mk_eq_mk_iff {a b : X} : (Quotient.mk'' a : Orb I X) = Quotient.mk'' b ↔ a ∈ orbit I b :=
  Quotient.eq''

/-- Elements of `I` fix every orbit of `I`. -/
theorem smul_eq_of_mem (d : D) (hd : (d : G) ∈ I) (y : Orb I X) : d • y = y := by
  induction y using Quotient.inductionOn' with
  | h x =>
    rw [smul_mk, mk_eq_mk_iff]
    exact ⟨⟨d, hd⟩, rfl⟩

/-- The `I`-orbit of `d x` is the image of the `I`-orbit of `x` under `d`. -/
theorem image_orbit {d : G} (hd : d ∈ D) (x : X) :
    (fun z => d • z) '' orbit I x = orbit I (d • x) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact smul_mem_orbit D I hd hz
  · rintro ⟨τ, rfl⟩
    refine ⟨((d⁻¹ * τ * d : G)) • x, ⟨⟨d⁻¹ * τ * d, conj_mem' D I hd τ.2⟩, rfl⟩, ?_⟩
    show d • (d⁻¹ * τ * d) • x = (τ : G) • d • x
    simp only [smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]

theorem ncard_orbit_smul {d : G} (hd : d ∈ D) (x : X) :
    (orbit I (d • x)).ncard = (orbit I x).ncard := by
  rw [← image_orbit D I hd x, Set.ncard_image_of_injective _ (MulAction.injective d)]

/-- **Orbits of `D` and of `I`.**  `|D x| = |D [x]| · |I x|`. -/
theorem card_orbit_eq [Finite X] (hID : I ≤ D) (x : X) :
    (orbit D x).ncard = (orbit D (Quotient.mk'' x : Orb I X)).ncard * (orbit I x).ncard := by
  rw [mul_comm]
  refine M23.Kit.ncard_eq_mul_of_fibers (Quotient.mk'' : X → Orb I X) (orbit D x)
    (orbit D (Quotient.mk'' x : Orb I X)) ?_ _ ?_
  · rintro a ⟨d, rfl⟩
    exact ⟨d, rfl⟩
  · rintro y ⟨d, rfl⟩
    rw [← ncard_orbit_smul D I d.2 x]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, ha⟩
      exact (mk_eq_mk_iff I).mp ha
    · intro ha
      refine ⟨?_, (mk_eq_mk_iff I).mpr ha⟩
      obtain ⟨τ, rfl⟩ := ha
      refine ⟨⟨(τ : G) * d, D.mul_mem (hID τ.2) d.2⟩, ?_⟩
      show ((τ : G) * d) • x = (τ : G) • (d : G) • x
      exact mul_smul _ _ _

/-! ### The twisted Burnside lemma -/

/-- `d` fixes the orbit of `x` exactly when `d⁻¹ x` lies in it. -/
theorem smul_mk_eq_iff (d : D) (x : X) :
    d • (Quotient.mk'' x : Orb I X) = Quotient.mk'' x ↔ (d : G)⁻¹ • x ∈ orbit I x := by
  rw [smul_mk, mk_eq_mk_iff]
  constructor
  · intro h
    have := smul_mem_orbit D I (D.inv_mem d.2) h
    rw [inv_smul_smul] at this
    exact mem_orbit_symm.mp this
  · intro h
    have := smul_mem_orbit D I d.2 h
    rw [smul_inv_smul] at this
    exact mem_orbit_symm.mp this

theorem natCard_subtype_eq_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {a // p a} = ∑ a, if p a then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

open Classical in
/-- The number of `τ ∈ I` with `d τ x = x`. -/
theorem card_smul_eq [Finite I] (d : D) (x : X) :
    Nat.card {τ : I // ((d : G) * τ) • x = x} =
      if d • (Quotient.mk'' x : Orb I X) = Quotient.mk'' x then Nat.card (stabilizer I x)
      else 0 := by
  split_ifs with h
  · obtain ⟨τ₀, hτ₀⟩ := (smul_mk_eq_iff D I d x).mp h
    have hτ₀' : (τ₀ : G) • x = (d : G)⁻¹ • x := hτ₀
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft τ₀⁻¹) fun τ => ?_)
    show ((d : G) * τ) • x = x ↔ ((τ₀⁻¹ * τ : I) : G) • x = x
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul, inv_smul_eq_iff, hτ₀']
    exact smul_eq_iff_eq_inv_smul _
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun τ => h ?_⟩
    rw [smul_mk_eq_iff]
    refine ⟨τ.1, ?_⟩
    show (τ.1 : G) • x = (d : G)⁻¹ • x
    rw [eq_inv_smul_iff, smul_smul]
    exact τ.2

open Classical in
/-- **The twisted Burnside lemma.**  `|I| · |Fix(d)| = ∑_{τ ∈ I} |Fix_X(d τ)|`, where `Fix(d)` is
the set of orbits of `I` that `d` maps to themselves. -/
theorem card_mul_card_fixedBy [Fintype I] [Fintype X] (d : D) :
    Nat.card I * Nat.card (fixedBy (Orb I X) d) =
      ∑ τ : I, Nat.card (fixedBy X ((d : G) * τ)) := by
  have : Fintype (Orb I X) := Fintype.ofFinite _
  -- count the pairs `(τ, x)` with `d τ x = x` by `x`
  have hsum : ∑ τ : I, Nat.card (fixedBy X ((d : G) * τ)) =
      ∑ x : X, if d • (Quotient.mk'' x : Orb I X) = Quotient.mk'' x then
        Nat.card (stabilizer I x) else 0 := by
    rw [Finset.sum_congr rfl fun x _ => (card_smul_eq D I d x).symm]
    have h2 : ∀ τ : I, Nat.card (fixedBy X ((d : G) * τ)) =
        ∑ x : X, if ((d : G) * τ) • x = x then 1 else 0 :=
      fun τ => natCard_subtype_eq_sum (fun x => ((d : G) * τ) • x = x)
    have h3 : ∀ x : X, Nat.card {τ : I // ((d : G) * τ) • x = x} =
        ∑ τ : I, if ((d : G) * τ) • x = x then 1 else 0 :=
      fun x => natCard_subtype_eq_sum (fun τ : I => ((d : G) * τ) • x = x)
    rw [Finset.sum_congr rfl fun τ _ => h2 τ, Finset.sum_congr rfl fun x _ => h3 x]
    exact Finset.sum_comm
  rw [hsum, ← Finset.sum_fiberwise (s := Finset.univ) (g := (Quotient.mk'' : X → Orb I X))]
  rw [natCard_subtype_eq_sum (fun y : Orb I X => y ∈ fixedBy (Orb I X) d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  induction y using Quotient.inductionOn' with
  | h x₀ =>
    simp only [mem_fixedBy]
    split_ifs with hy
    · -- the orbit of `x₀` contributes `|I|`
      rw [mul_one, Finset.sum_congr rfl fun x hx => by
        rw [(Finset.mem_filter.mp hx).2, ite_eq_left hy]]
      have hst : ∀ x ∈ Finset.univ.filter fun x : X =>
          (Quotient.mk'' x : Orb I X) = Quotient.mk'' x₀,
          Nat.card (stabilizer I x) = Nat.card (stabilizer I x₀) := by
        intro x hx
        have hx' := (mk_eq_mk_iff I).mp (Finset.mem_filter.mp hx).2
        exact Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hx').toEquiv
      rw [Finset.sum_congr rfl hst, Finset.sum_const, smul_eq_mul]
      have horb : (Finset.univ.filter fun x : X =>
          (Quotient.mk'' x : Orb I X) = Quotient.mk'' x₀).card = Nat.card (orbit I x₀) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun x => mk_eq_mk_iff I)
      rw [horb, ← Nat.card_prod]
      exact (Nat.card_congr (orbitProdStabilizerEquivGroup I x₀)).symm
    · rw [mul_zero, Finset.sum_eq_zero]
      intro x hx
      rw [(Finset.mem_filter.mp hx).2, ite_eq_right hy]

/-! ### A cyclic quotient -/

variable {D I}

/-- If every element of `D` is `σ^k τ` with `τ ∈ I`, the `D`-orbits of the `I`-orbits are the
orbits of `σ`: `σ^k` fixes an `I`-orbit exactly when the size of its `D`-orbit divides `k`. -/
theorem pow_smul_eq_iff [Finite X] (σ : D) (hσ : ∀ d : D, ∃ k : ℕ, ((σ : G) ^ k)⁻¹ * d ∈ I)
    (y : Orb I X) (k : ℕ) : σ ^ k • y = y ↔ (orbit D y).ncard ∣ k := by
  have horb : orbit D y = orbit (Subgroup.zpowers σ) y := by
    ext z
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨j, hj⟩ := hσ d
      refine ⟨⟨σ ^ j, Subgroup.npow_mem_zpowers σ j⟩, ?_⟩
      show σ ^ j • y = d • y
      set τ' : D := ⟨((σ : G) ^ j)⁻¹ * d, D.mul_mem (D.inv_mem (D.pow_mem σ.2 j)) d.2⟩ with hτ'
      have hd : d = σ ^ j * τ' := by
        apply Subtype.ext
        simp [hτ']
      rw [hd, mul_smul, smul_eq_of_mem D I τ' hj]
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
  have : Fintype (orbit (Subgroup.zpowers σ) y) := Fintype.ofFinite _
  rw [horb, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← minimalPeriod_eq_card,
    ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, smul_iterate]

open Classical in
/-- The fixed points of `σ^k` on the `I`-orbits, counted by the sizes of their `D`-orbits. -/
theorem card_fixedBy_pow [Finite X] (σ : D) (hσ : ∀ d : D, ∃ k : ℕ, ((σ : G) ^ k)⁻¹ * d ∈ I)
    {k : ℕ} (hk : 0 < k) :
    Nat.card (fixedBy (Orb I X) (σ ^ k)) =
      ∑ n ∈ k.divisors, Nat.card {y : Orb I X // (orbit D y).ncard = n} := by
  have : Fintype (Orb I X) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := fixedBy _ _), Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun y : Orb I X => (orbit D y).ncard)
      (t := k.divisors)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fixedBy]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [pow_smul_eq_iff σ hσ, h]
      exact (Nat.mem_divisors.mp ‹n ∈ k.divisors›).1
  · intro y hy
    have hy' : σ ^ k • y = y := by simpa [mem_fixedBy] using hy
    exact Nat.mem_divisors.mpr ⟨(pow_smul_eq_iff σ hσ y k).mp hy', hk.ne'⟩

/-- **Equal permutation characters.**  If two finite `G`-sets have the same number of fixed points
for every element of `D`, then for every `n > 0` the same number of their `I`-orbits have a
`D`-orbit with `n` elements. -/
theorem card_orbitSize_eq {X' : Type*} [MulAction G X'] [Finite G] [Finite X] [Finite X']
    (hID : I ≤ D) (σ : D) (hσ : ∀ d : D, ∃ k : ℕ, ((σ : G) ^ k)⁻¹ * d ∈ I)
    (hχ : ∀ g ∈ D, Nat.card (fixedBy X g) = Nat.card (fixedBy X' g)) {n : ℕ} (hn : 0 < n) :
    Nat.card {y : Orb I X // (orbit D y).ncard = n} =
      Nat.card {y : Orb I X' // (orbit D y).ncard = n} := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  have := Fintype.ofFinite I
  refine eq_of_sum_divisors_eq (W := fun n => Nat.card {y : Orb I X // (orbit D y).ncard = n})
    (W' := fun n => Nat.card {y : Orb I X' // (orbit D y).ncard = n}) (fun k hk => ?_) n hn
  rw [← card_fixedBy_pow σ hσ hk, ← card_fixedBy_pow σ hσ hk]
  have hI : 0 < Nat.card I := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_left hI ?_
  rw [card_mul_card_fixedBy, card_mul_card_fixedBy]
  refine Finset.sum_congr rfl fun τ _ => hχ _ ?_
  exact D.mul_mem (by simpa using D.pow_mem σ.2 k) (hID τ.2)

end Perlis
