/-
Local counting for the mixed (2A,23A,23B) passport.
PatchData specifies the geometric inputs from notes/local-tail-count.md.
No local degrees or global coefficient algebras are fields of this structure.
-/
import M23.Passport
import M23.AutSteiner
import M23.Transitive

namespace Mathieu.LocalTails

open M23.Kit

/-- The polynomial tensor detects containment of distinct five-sets. -/
def respectsFive (σ : P23) : Prop :=
  ∀ s : Finset (Fin 23), s.card = 5 → (∃ B, IsHeptad B ∧ s ⊆ B) →
    ∃ B, IsHeptad B ∧ s.image σ ⊆ B

theorem preserves (σ : P23) (h : respectsFive σ) : Pres σ := by
  intro B hB
  obtain ⟨s, hs, h4⟩ := Finset.exists_subset_card_eq (s := B) (n := 4)
    (by rw [hB.card]; decide)
  obtain ⟨C, ⟨hC, hsub⟩, unique⟩ := steiner (s.image σ)
    (by rw [Finset.card_image_of_injective _ σ.injective, h4])
  have le : B.image σ ⊆ C := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hx' : x ∈ s
    · exact hsub (Finset.mem_image_of_mem σ hx')
    obtain ⟨A, hA, hle⟩ := h (insert x s)
      (by rw [Finset.card_insert_of_notMem hx', h4])
      ⟨B,hB,Finset.insert_subset hx hs⟩
    have e : A = C := unique A ⟨hA, (Finset.image_mono σ (Finset.subset_insert x s)).trans hle⟩
    rw [← e]
    exact hle (Finset.mem_image_of_mem σ (Finset.mem_insert_self x s))
  have eq := Finset.eq_of_subset_of_card_le le
    (by rw [Finset.card_image_of_injective _ σ.injective, hB.card, hC.card])
  rwa [eq]

theorem monodromy {H : Subgroup P23}
    (pres : ∀ σ ∈ H, respectsFive σ)
    (tr : ∀ i : Fin 23, ∃ σ ∈ H, σ 0 = i)
    {x : P23} (hx : x ∈ H) (ord : x ^ 253 ≠ 1) : H = M23 :=
  eq_M23_of_transitive (fun σ h => mem_M23_of_pres (preserves σ (pres σ h))) tr hx ord
section TailEquations
open Polynomial
local notation "R" => Polynomial (ZMod 23)

/-- The degree-seven jump tail, its critical factor and its rescaling
shared with the new jump-fourteen tail. -/
theorem tail7 (x : R) :
    (x^8+17*x)^2*(x^7+12) = x^23+7*x^9+18*x^2 ∧
    9*7*x^8+2*18*x = 17*(x^8+17*x) ∧
    (x^7+1)*(x^8+11*x)^2 = x^23+7*2^2*x^9+18*2^3*x^2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> reduce_mod_char

/-- For y² = Q and T = y F² G this is
4F'GQ + 2FG'Q + FGQ', the residual differential factor. -/
theorem tail8 (x : R) :
    4*(4*x^3+12*x)*(x^2-1)*(x^3+x) +
      2*(x^4+6*x^2+4)*(2*x)*(x^3+x) +
      (x^4+6*x^2+4)*(x^2-1)*(3*x^2+1) = 19 := by
  ring_nf
  reduce_mod_char

/-- Residual differential factors for yⁿ = Q, T = yH. -/
theorem new_tails (x : R) :
    2*(8*x^7+11)*(x^7+1)+(x^8+11*x)*(7*x^6) = 22 ∧
    3*(6*x^5+2)*(x^5+17)+(x^6+2*x)*(5*x^4) = 10 ∧
    (x^5+17)*(x^6+2*x)^3 = x^23+22*x^13+5*x^8+21*x^3 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> reduce_mod_char

end TailEquations


section Residues
variable {k : Type*} [Field k]

/-- If r^11 is the ratio of the two pole positions, the residue ratio is
−1/r^d, d = 11−h. Its eleventh power detects opposite classes. -/
theorem opposite (r : k) (hr : r ≠ 0) (d : ℕ) :
    (-1 / r^d)^11 = -1 ↔ (r^11)^d = 1 := by
  rw [div_pow, ← pow_mul, Nat.mul_comm d 11, pow_mul]
  norm_num
  rw [div_eq_iff (by positivity : (r^11)^d ≠ 0)]
  simp [eq_comm]

theorem positions7 (b : k) (hne : b ≠ 1) :
    b^4 = 1 ↔ b = -1 ∨ b^2 = -1 := by
  have h : b^4 - 1 = (b-1)*(b+1)*(b^2+1) := by ring
  rw [← sub_eq_zero, h, mul_eq_zero, mul_eq_zero]
  simp [sub_eq_zero, hne, ← eq_neg_iff_add_eq_zero]

theorem positions8 (b : k) (hne : b ≠ 1) :
    b^3 = 1 ↔ b^2 + b + 1 = 0 := by
  have h : b^3 - 1 = (b-1)*(b^2+b+1) := by ring
  rw [← sub_eq_zero, h, mul_eq_zero]
  simp [sub_eq_zero, hne]

theorem frobenius_inverse (b : k) (h : b^4 = 1 ∨ b^3 = 1) :
    b^23 * b = 1 := by
  rw [← pow_succ]
  rcases h with h | h
  · rw [show 23+1 = 4*6 by decide, pow_mul, h, one_pow]
  · rw [show 23+1 = 3*8 by decide, pow_mul, h, one_pow]

end Residues

open Nielsen
abbrev Points := ↥(NiIn C2A C23A C23B)
abbrev Position := Fin 5
def jump (j : Position) : ℕ := if j.val < 3 then 7 else 8
def symmetry (j : Position) : ℕ := if j.val < 3 then 7 else 4
def flip : Equiv.Perm Position := Equiv.swap 1 2 * Equiv.swap 3 4

/-- Ordered primitive patching choices after quotienting the new tail.
The tag records a bound on the number of choices identifying a given lift.
This part precedes the construction of the Frobenius transport. -/
structure PatchCore where
  patch : (j : Position) → Fin (11 * jump j) → Points
  tag : (j : Position) → Fin (11 * jump j) → Fin (11 * symmetry j)
  separated : ∀ j, Function.Injective (fun t => (patch j t, tag j t))
  distinct : ∀ j l t u, patch j t = patch l u → j = l

structure PatchData extends PatchCore where
  inertia : Equiv.Perm Points
  frob : Equiv.Perm Points
  step : ∀ j t, inertia (patch j t) =
    patch j (⟨(t.val + 1) % (11 * jump j), Nat.mod_lt _ (by unfold jump; split <;> decide)⟩)
  transport : ∀ j t, ∃ u, frob (patch j t) = patch (flip j) u

instance : Coe PatchData PatchCore := ⟨PatchData.toPatchCore⟩

open Classical in
noncomputable def fibre (D : PatchCore) (j : Position) : Finset Points :=
  Finset.univ.image (D.patch j)

section
variable (D : PatchCore)

theorem mem_fibre (j : Position) (x : Points) :
    x ∈ fibre D j ↔ ∃ t, D.patch j t = x := by
  classical
  simp [fibre]

theorem lower (j : Position) :
    11 * jump j ≤ (fibre D j).card * (11 * symmetry j) := by
  let f : Fin (11 * jump j) → ↥(fibre D j) × Fin (11 * symmetry j) :=
    fun t => (⟨D.patch j t, (mem_fibre D j _).mpr ⟨t,rfl⟩⟩, D.tag j t)
  have inj : Function.Injective f := by
    intro x y h
    apply D.separated j
    exact congrArg (fun v : ↥(fibre D j) × Fin (11 * symmetry j) => (v.1.val, v.2)) h
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_le_of_injective f inj

theorem disjoint (j l : Position) (h : j ≠ l) : Disjoint (fibre D j) (fibre D l) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨t, ht⟩ := (mem_fibre D j x).mp hx
  obtain ⟨u, hu⟩ := (mem_fibre D l x).mp hy
  exact h (D.distinct j l t u (ht.trans hu.symm))

theorem points_card : Nat.card Points = 7 := by
  rw [Nat.card_coe_set_eq, ncard_NiIn]

theorem exhaust :
    (fibre D 0).card = 1 ∧ (fibre D 1).card = 1 ∧ (fibre D 2).card = 1 ∧
    (fibre D 3).card = 2 ∧ (fibre D 4).card = 2 ∧
    ∀ x : Points, ∃ j, x ∈ fibre D j := by
  classical
  let _ : Finite Points := Nat.finite_of_card_ne_zero (by rw [points_card]; decide)
  let _ := Fintype.ofFinite Points
  let U := Finset.univ.biUnion (fibre D)
  have hU : U.card = ∑ j, (fibre D j).card :=
    Finset.card_biUnion (fun j _ l _ h => disjoint D j l h)
  have h7 : Fintype.card Points = 7 := by rw [← Nat.card_eq_fintype_card, points_card]
  have le := Finset.card_le_univ U
  rw [h7] at le
  simp only [Position, Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty,
    add_zero] at hU
  change U.card = (fibre D 0).card + ((fibre D 1).card + ((fibre D 2).card +
    ((fibre D 3).card + (fibre D 4).card))) at hU
  have a := lower D 0
  have b := lower D 1
  have c := lower D 2
  have d := lower D 3
  have e := lower D 4
  change 77 ≤ (fibre D 0).card * 77 at a
  change 77 ≤ (fibre D 1).card * 77 at b
  change 77 ≤ (fibre D 2).card * 77 at c
  change 88 ≤ (fibre D 3).card * 44 at d
  change 88 ≤ (fibre D 4).card * 44 at e
  have all : U = Finset.univ := Finset.eq_univ_of_card U (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro x
  have hx : x ∈ U := all.symm ▸ Finset.mem_univ x
  simpa [U] using hx

end

variable (D : PatchData)

/-- The orbit relation expressed by invariant predicates. Using all such
predicates detects exactly the orbit, by taking the orbit itself. -/
def sameOrbit (x y : Points) : Prop :=
  ∀ P : Points → Prop, (∀ z, P (D.inertia z) ↔ P z) →
    (∀ z, P (D.frob z) ↔ P z) → (P x ↔ P y)

private theorem constant_on_patch (P : Points → Prop)
    (h : ∀ z, P (D.inertia z) ↔ P z) (j : Position)
    (m : ℕ) (hm : m < 11 * jump j) :
    P (D.patch j ⟨m,hm⟩) ↔ P (D.patch j ⟨0, by omega⟩) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := h (D.patch j ⟨m, by omega⟩)
    rw [D.step] at e
    simpa only [Nat.mod_eq_of_lt hm] using e.trans (ih (by omega))

theorem inertia_fibre (P : Points → Prop) (h : ∀ z, P (D.inertia z) ↔ P z)
    {j : Position} {x y : Points} (hx : x ∈ fibre D j) (hy : y ∈ fibre D j) :
    P x ↔ P y := by
  obtain ⟨⟨t,ht⟩,rfl⟩ := (mem_fibre D j x).mp hx
  obtain ⟨⟨u,hu⟩,rfl⟩ := (mem_fibre D j y).mp hy
  exact (constant_on_patch D P h j t ht).trans (constant_on_patch D P h j u hu).symm

open Classical in
noncomputable def block (j : Position) := fibre D j ∪ fibre D (flip j)

theorem local_orbit {j : Position} {x : Points} (hx : x ∈ fibre D j) (y : Points) :
    sameOrbit D x y ↔ y ∈ block D j := by
  classical
  have back : ∀ l, flip (flip l) = l := by decide
  have mem : ∀ l t, D.patch l t ∈ block D j ↔ l = j ∨ l = flip j := by
    intro l t
    have e : ∀ a, D.patch l t ∈ fibre D a ↔ l = a := by
      intro a
      rw [mem_fibre]
      constructor
      · rintro ⟨u,hu⟩
        exact D.distinct _ _ _ _ hu.symm
      · rintro rfl
        exact ⟨t,rfl⟩
    simp only [block, Finset.mem_union, e]
  constructor
  · intro horb
    apply (horb (fun z => z ∈ block D j) ?_ ?_).mp (Finset.mem_union_left _ hx)
    · intro z
      obtain ⟨l,hl⟩ := (exhaust D).2.2.2.2.2 z
      obtain ⟨t,rfl⟩ := (mem_fibre D l z).mp hl
      rw [D.step, mem, mem]
    · intro z
      obtain ⟨l,hl⟩ := (exhaust D).2.2.2.2.2 z
      obtain ⟨t,rfl⟩ := (mem_fibre D l z).mp hl
      obtain ⟨u,hu⟩ := D.transport l t
      rw [hu, mem, mem]
      have e : flip l = j ↔ l = flip j := by
        rw [← flip.injective.eq_iff (a := l) (b := flip j), back]
      rw [e, flip.injective.eq_iff, or_comm]
  · intro hy P hI hF
    rcases Finset.mem_union.mp hy with h | h
    · exact inertia_fibre D P hI hx h
    · have hfx : D.frob x ∈ fibre D (flip j) := by
        obtain ⟨t,rfl⟩ := (mem_fibre D j x).mp hx
        obtain ⟨u,hu⟩ := D.transport j t
        exact (mem_fibre D _ _).mpr ⟨u,hu.symm⟩
      exact (hF x).symm.trans (inertia_fibre D P hI hfx h)

theorem local_degrees :
    (block D 0).card = 1 ∧ (block D 1).card = 2 ∧ (block D 3).card = 4 := by
  classical
  obtain ⟨a,b,c,d,e,_⟩ := exhaust D
  unfold block
  rw [show flip 0 = 0 by decide, show flip 1 = 2 by decide, show flip 3 = 4 by decide,
    Finset.union_idempotent, Finset.card_union_of_disjoint (disjoint D 1 2 (by decide)),
    Finset.card_union_of_disjoint (disjoint D 3 4 (by decide)), a,b,c,d,e]
  decide

/-- Exactly one point is fixed under both local generators. -/
theorem harmonic_unique :
    ∃! x : Points, D.inertia x = x ∧ D.frob x = x := by
  classical
  obtain ⟨a,b,c,d,e,cover⟩ := exhaust D
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp a
  have h0 : x ∈ fibre D 0 := by simp [hx]
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (mem_fibre D 0 x).mp h0
    have eq : ∀ u, D.patch 0 u = x := by
      intro u
      have v := (mem_fibre D 0 _).mpr ⟨u,rfl⟩
      simpa [hx] using v
    rw [← ht, D.step]
    obtain ⟨u,hu⟩ := D.transport 0 t
    have hf := (mem_fibre D (flip 0) _).mpr ⟨u, hu.symm⟩
    rw [show flip 0 = 0 by decide, hx, Finset.mem_singleton] at hf
    exact ⟨(eq _).trans ht.symm, hf.trans ht.symm⟩
  · rintro y ⟨_,hy⟩
    obtain ⟨j,hj⟩ := cover y
    obtain ⟨t,ht⟩ := (mem_fibre D j y).mp hj
    obtain ⟨u,hu⟩ := D.transport j t
    rw [ht, hy] at hu
    have hfix := D.distinct j (flip j) t u (ht.trans hu)
    have h : j = 0 := (show ∀ i : Position, i = flip i → i = 0 by decide) j hfix
    simpa [h, hx] using hj

end Mathieu.LocalTails
