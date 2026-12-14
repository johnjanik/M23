/-
Perfect codes and the Lagrangian theorem.

Let `C` be a binary linear code of odd length `n` whose orthogonal is its even part
(so `C = C^⊥ ⊕ ⟨𝟙⟩`), and which is perfect: every vector has a unique nearest codeword,
at distance at most `e`.  Let `H` be a group of permutations of the coordinates preserving
`C`.  Then:

* every coset of `C` fixed by a permutation of `H` contains a fixed vector, its leader;
  this is the exactness of invariants [GM, Lemma 2.3];
* the even part of `C` is a Lagrangian subspace of `P0`, and every tuple in `H` with
  product one generating a transitive group is admissible in the sense of
  `M23.Lagrangian`.

So the conclusions of `Parabolic.IsLagrangian` hold: this is the algebraic form of
[GM, Theorem 4.1], for the Golay code (`n = 23`, `e = 3`) and equally for the Hamming code
(`n = 7`, `e = 1`) [GM, Remark 4.6].
-/
import M23.PermModule
import M23.Lifts
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.ZMod.Basic

namespace PerfectCode

open Module PermModule Parabolic

variable {n : ℕ}

local notation "𝔽" => ZMod 2

/-- A perfect binary code `C` of odd length with `C^⊥ = C ∩ P0`. -/
structure IsPerfect (C : Submodule 𝔽 (Fin n → 𝔽)) (e : ℕ) : Prop where
  odd : Odd n
  radius : e < n
  orth : (dot 𝔽 n).orthogonal C = C ⊓ P0 𝔽 n
  leader : ∀ v : Fin n → 𝔽, ∃! u : Fin n → 𝔽, hammingNorm u ≤ e ∧ v - u ∈ C

/-! ### Preliminaries -/

theorem hammingNorm_permRep (σ : Equiv.Perm (Fin n)) (u : Fin n → 𝔽) :
    hammingNorm (permRep 𝔽 n σ u) = hammingNorm u := by
  unfold hammingNorm
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ⁻¹ (fun i => if u i ≠ 0 then 1 else 0)

theorem hammingNorm_sub_le (u u' : Fin n → 𝔽) :
    hammingNorm (u - u') ≤ hammingNorm u + hammingNorm u' := by
  have h := hammingDist_triangle u' 0 u
  rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm] at h
  have e : -u' + u = u - u' := by abel
  rw [e] at h
  omega

section

variable {C : Submodule 𝔽 (Fin n → 𝔽)} {e : ℕ} (hC : IsPerfect C e)
include hC

theorem natCast_eq_one : ((n : ℕ) : 𝔽) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hC.odd

theorem natCast_ne_zero : ((n : ℕ) : 𝔽) ≠ 0 := by
  rw [natCast_eq_one hC]
  exact one_ne_zero

/-- `𝟙` lies in the code. -/
theorem one_mem : one 𝔽 n ∈ C := by
  have h1 : one 𝔽 n ∈ (dot 𝔽 n).orthogonal ((dot 𝔽 n).orthogonal C) := by
    rw [hC.orth]
    intro c hc
    show dot 𝔽 n c (one 𝔽 n) = 0
    rw [dot_comm]
    exact hc.2
  rwa [LinearMap.BilinForm.orthogonal_orthogonal dot_nondegenerate dot_isSymm.isRefl] at h1

/-- The projection to `P0` along `𝟙`. -/
theorem sub_smul_one_mem (w : Fin n → 𝔽) : w - dot 𝔽 n (one 𝔽 n) w • one 𝔽 n ∈ P0 𝔽 n := by
  rw [P0, LinearMap.mem_ker, map_sub, map_smul, dot_one_one, natCast_eq_one hC, smul_eq_mul,
    mul_one, sub_self]

theorem eq_zero_of_dot {x : Fin n → 𝔽} (hx : x ∈ P0 𝔽 n)
    (h : ∀ y ∈ P0 𝔽 n, dot 𝔽 n x y = 0) : x = 0 := by
  refine dot_nondegenerate.1 x fun w => ?_
  have h1 := h _ (sub_smul_one_mem hC w)
  have h2 : dot 𝔽 n x (one 𝔽 n) = 0 := by
    rw [dot_comm]
    exact hx
  rw [map_sub, map_smul, h2, smul_zero, sub_zero] at h1
  exact h1

/-- **The leader of a fixed coset is fixed.** -/
theorem leader_fixed {σ : Equiv.Perm (Fin n)} (hσ : C ≤ C.comap (permRep 𝔽 n σ))
    {v u : Fin n → 𝔽} (hu : hammingNorm u ≤ e ∧ v - u ∈ C)
    (hv : permRep 𝔽 n σ v - v ∈ C) : permRep 𝔽 n σ u = u := by
  refine (hC.leader v).unique ⟨?_, ?_⟩ hu
  · rw [hammingNorm_permRep]
    exact hu.1
  · have h1 : permRep 𝔽 n σ (v - u) ∈ C := hσ hu.2
    have h2 : v - permRep 𝔽 n σ u = permRep 𝔽 n σ (v - u) - (permRep 𝔽 n σ v - v) := by
      rw [map_sub]
      abel
    rw [h2]
    exact C.sub_mem h1 hv

/-- **A fixed coset is the code.**  If a set of permutations preserving `C` generates a
transitive group and fixes the coset of `v`, then `v` is in `C`: the leader of the coset is
fixed, so it is constant, and its weight is less than `n`, so it is zero. -/
theorem mem_of_forall_sub_mem {S : Set (Equiv.Perm (Fin n))}
    (hS : ∀ σ ∈ S, C ≤ C.comap (permRep 𝔽 n σ))
    (htrans : ∀ x y, ∃ σ ∈ Subgroup.closure S, σ x = y) {v : Fin n → 𝔽}
    (hv : ∀ σ ∈ S, permRep 𝔽 n σ v - v ∈ C) : v ∈ C := by
  obtain ⟨u, hu, -⟩ := hC.leader v
  have hconst := const_of_fixed (k := 𝔽) htrans (v := u) fun σ hσ =>
    leader_fixed hC (hS σ hσ) hu (hv σ hσ)
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le e) hC.radius
  have h0 : u ⟨0, hn⟩ = 0 := by
    by_contra hne
    have hall : hammingNorm u = n := by
      rw [hammingNorm, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
      intro j _
      rw [hconst j ⟨0, hn⟩]
      exact hne
    have := hu.1
    have := hC.radius
    omega
  have hu0 : u = 0 := funext fun j => (hconst j ⟨0, hn⟩).trans h0
  have := hu.2
  rw [hu0, sub_zero] at this
  exact this

end

/-! ### The Lagrangian -/

variable (H : Subgroup (Equiv.Perm (Fin n)))

/-- The representation of a group of permutations on `P0`. -/
def rep0 : Representation 𝔽 H (P0 𝔽 n) := (PermModule.rep0 𝔽 n).comp H.subtype

/-- The standard form on `P0`. -/
def dot0 : LinearMap.BilinForm 𝔽 (P0 𝔽 n) := (dot 𝔽 n).restrict (P0 𝔽 n)

/-- The even part of a code, as a subspace of `P0`. -/
def even (C : Submodule 𝔽 (Fin n → 𝔽)) : Submodule 𝔽 (P0 𝔽 n) := C.comap (P0 𝔽 n).subtype

theorem mem_even {C : Submodule 𝔽 (Fin n → 𝔽)} {x : P0 𝔽 n} :
    x ∈ even C ↔ (x : Fin n → 𝔽) ∈ C := Iff.rfl

theorem rep0_coe (γ : H) (x : P0 𝔽 n) :
    ((rep0 H γ x : P0 𝔽 n) : Fin n → 𝔽) = permRep 𝔽 n γ x := rfl

theorem dot0_apply (x y : P0 𝔽 n) : dot0 x y = dot 𝔽 n x y := rfl

/-! ### The quadratic refinement

Half the weight of an even vector, modulo `2`, is a quadratic form on `P0` that is invariant
under all permutations and whose polar form is the standard form.  Hence the standard form
on `P0` is alternating, and so is the cup product on `H¹par(P0)`. -/

theorem natCast_hammingNorm (u : Fin n → 𝔽) : ((hammingNorm u : ℕ) : 𝔽) = ∑ i, u i := by
  unfold hammingNorm
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ a : 𝔽, ((if a ≠ 0 then 1 else 0 : ℕ) : 𝔽) = a := by decide
  exact key (u i)

theorem even_hammingNorm (u : P0 𝔽 n) : 2 ∣ hammingNorm (u : Fin n → 𝔽) := by
  have h := natCast_hammingNorm (u : Fin n → 𝔽)
  have h0 : ∑ i, (u : Fin n → 𝔽) i = 0 := mem_P0.mp u.2
  rw [h0] at h
  exact (ZMod.natCast_eq_zero_iff _ 2).mp h

/-- `|u + v| + 2 |u ∩ v| = |u| + |v|`. -/
theorem hammingNorm_add (u v : Fin n → 𝔽) :
    hammingNorm (u + v) + 2 * (Finset.univ.filter fun i => u i ≠ 0 ∧ v i ≠ 0).card =
      hammingNorm u + hammingNorm v := by
  unfold hammingNorm
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ a b : 𝔽, (if a + b ≠ 0 then 1 else 0) + 2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) =
      (if a ≠ 0 then 1 else 0 : ℕ) + (if b ≠ 0 then 1 else 0) := by decide
  exact key (u i) (v i)

theorem natCast_card_inter (u v : Fin n → 𝔽) :
    (((Finset.univ.filter fun i => u i ≠ 0 ∧ v i ≠ 0).card : ℕ) : 𝔽) = dot 𝔽 n u v := by
  rw [Finset.card_filter, Nat.cast_sum, dot_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ a b : 𝔽, ((if a ≠ 0 ∧ b ≠ 0 then 1 else 0 : ℕ) : 𝔽) = a * b := by decide
  exact key (u i) (v i)

/-- Half the weight of an even vector, modulo `2`. -/
def q0 (u : P0 𝔽 n) : 𝔽 := ((hammingNorm (u : Fin n → 𝔽) / 2 : ℕ) : 𝔽)

/-- The polar form of `q0` is the standard form. -/
theorem q0_add (u v : P0 𝔽 n) : q0 (u + v) = q0 u + q0 v + dot0 u v := by
  obtain ⟨a, ha⟩ := even_hammingNorm u
  obtain ⟨b, hb⟩ := even_hammingNorm v
  obtain ⟨c, hc⟩ := even_hammingNorm (u + v)
  have h := hammingNorm_add (u : Fin n → 𝔽) (v : Fin n → 𝔽)
  have hI := natCast_card_inter (u : Fin n → 𝔽) (v : Fin n → 𝔽)
  have hc' : hammingNorm ((u : Fin n → 𝔽) + (v : Fin n → 𝔽)) = 2 * c := hc
  rw [hc', ha, hb] at h
  have h' : c + (Finset.univ.filter fun i =>
      (u : Fin n → 𝔽) i ≠ 0 ∧ (v : Fin n → 𝔽) i ≠ 0).card = a + b := by omega
  have h'' := congrArg (Nat.cast : ℕ → 𝔽) h'
  rw [Nat.cast_add, Nat.cast_add, hI] at h''
  have h2 : (2 : 𝔽) * dot 𝔽 n (u : Fin n → 𝔽) (v : Fin n → 𝔽) = 0 := by
    rw [show (2 : 𝔽) = 0 by decide, zero_mul]
  unfold q0
  rw [hc, ha, hb, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
    Nat.mul_div_cancel_left _ two_pos, dot0_apply]
  linear_combination h'' - h2

theorem q0_rep0 (γ : H) (u : P0 𝔽 n) : q0 (rep0 H γ u) = q0 u := by
  unfold q0
  rw [rep0_coe, hammingNorm_permRep]

/-- The standard form on `P0` is alternating. -/
theorem dot0_self (u : P0 𝔽 n) : dot0 u u = 0 := by
  rw [dot0_apply, dot_apply]
  have key : ∀ a : 𝔽, a * a = a := by decide
  rw [Finset.sum_congr rfl fun i _ => key ((u : Fin n → 𝔽) i)]
  exact mem_P0.mp u.2

/-- **The cup product on `H¹par(P0)` is alternating**, for any group of permutations and any
tuple. -/
theorem cup_self {r : ℕ} (g : Fin r → H)
    (hB : ∀ γ u v, dot0 (rep0 H γ u) (rep0 H γ v) = dot0 u v) (x : H1par (rep0 H) g) :
    cup (rep0 H) g dot0 hB x x = 0 :=
  Parabolic.cup_self q0 q0_add (q0_rep0 H) hB x

variable {H} {C : Submodule 𝔽 (Fin n → 𝔽)} {e : ℕ}

/-- A perfect code is the sum of its even part and the line spanned by `𝟙`. -/
theorem eq_sup (hC : IsPerfect C e) :
    C = (C ⊓ P0 𝔽 n) ⊔ Submodule.span 𝔽 {one 𝔽 n} := by
  apply le_antisymm
  · intro c hc
    have h1 : c - dot 𝔽 n (one 𝔽 n) c • one 𝔽 n ∈ C ⊓ P0 𝔽 n :=
      ⟨C.sub_mem hc (C.smul_mem _ (one_mem hC)), sub_smul_one_mem hC c⟩
    have h2 : dot 𝔽 n (one 𝔽 n) c • one 𝔽 n ∈ Submodule.span 𝔽 {one 𝔽 n} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h3 := Submodule.add_mem_sup h1 h2
    rwa [sub_add_cancel] at h3
  · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr (one_mem hC))

/-- **The even part of the code is Lagrangian in `P0`** [GM, Section 2.3]. -/
theorem isLagrangian (hC : IsPerfect C e) (hH : ∀ σ ∈ H, C ≤ C.comap (permRep 𝔽 n σ)) :
    IsLagrangian (rep0 H) dot0 (even C) where
  stable γ := fun a ha => hH γ γ.2 ha
  invariant γ u v := by
    show dot 𝔽 n (permRep 𝔽 n γ u) (permRep 𝔽 n γ v) = dot 𝔽 n u v
    exact dot_permRep _ _ _
  symm := ⟨fun x y => dot_comm (x : Fin n → 𝔽) y⟩
  nondeg := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · exact Subtype.ext (eq_zero_of_dot hC x.2 fun w hw => hx ⟨w, hw⟩)
    · refine Subtype.ext (eq_zero_of_dot hC y.2 fun w hw => ?_)
      rw [dot_comm]
      exact hy ⟨w, hw⟩
  orth := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_even]
    constructor
    · intro hx
      have h1 : (x : Fin n → 𝔽) ∈ (dot 𝔽 n).orthogonal ((dot 𝔽 n).orthogonal C) := by
        rw [hC.orth]
        intro c hc
        exact hx ⟨c, hc.2⟩ hc.1
      rwa [LinearMap.BilinForm.orthogonal_orthogonal dot_nondegenerate dot_isSymm.isRefl] at h1
    · intro hx a ha
      have h1 : (x : Fin n → 𝔽) ∈ (dot 𝔽 n).orthogonal C := by
        rw [hC.orth]
        exact ⟨hx, x.2⟩
      exact h1 a ha

/-- **Coset leaders** [GM, Lemma 2.3].  A class of `P0` modulo the even part of the code
that is fixed by a set of permutations of `H` is the class of a vector fixed by all of
them.  With the two obvious inclusions this is the exactness of
`0 → C₀^K → P0^K → (P0/C₀)^K → 0` for every subgroup `K` of `H`. -/
theorem exists_fixed_lift (hC : IsPerfect C e) (hH : ∀ σ ∈ H, C ≤ C.comap (permRep 𝔽 n σ))
    (S : Set H) (v : P0 𝔽 n) (hv : ∀ γ ∈ S, rep0 H γ v - v ∈ even C) :
    ∃ u : P0 𝔽 n, (∀ γ ∈ S, rep0 H γ u = u) ∧ v - u ∈ even C := by
  obtain ⟨u, hu, -⟩ := hC.leader (v : Fin n → 𝔽)
  refine ⟨⟨u - dot 𝔽 n (one 𝔽 n) u • one 𝔽 n, sub_smul_one_mem hC u⟩, fun γ hγ => ?_, ?_⟩
  · have hfix := leader_fixed hC (hH _ γ.2) hu (hv γ hγ)
    apply Subtype.ext
    rw [rep0_coe]
    show permRep 𝔽 n γ (u - dot 𝔽 n (one 𝔽 n) u • one 𝔽 n) = _
    rw [map_sub, map_smul, permRep_one, hfix]
  · rw [mem_even]
    have h1 : ((v : Fin n → 𝔽) - (u - dot 𝔽 n (one 𝔽 n) u • one 𝔽 n)) =
        ((v : Fin n → 𝔽) - u) + dot 𝔽 n (one 𝔽 n) u • one 𝔽 n := by abel
    show ((v : Fin n → 𝔽) - (u - dot 𝔽 n (one 𝔽 n) u • one 𝔽 n)) ∈ C
    rw [h1]
    exact C.add_mem hu.2 (C.smul_mem _ (one_mem hC))

/-- **Admissible tuples.**  A tuple with product one in a group preserving a perfect code,
generating a transitive group, satisfies the hypotheses of the Lagrangian theorem.  The
first condition is [GM, Lemma 2.3]. -/
theorem admissible (hC : IsPerfect C e) (hH : ∀ σ ∈ H, C ≤ C.comap (permRep 𝔽 n σ)) {r : ℕ}
    (g : Fin r → H) (hprod : (List.ofFn g).prod = 1)
    (htrans : ∀ x y, ∃ σ ∈ Subgroup.closure (Set.range fun i => (g i : Equiv.Perm (Fin n))),
      σ x = y) :
    Admissible (rep0 H) (even C) g where
  prod := hprod
  local_exact i v hv := by
    obtain ⟨u, hu, h⟩ := exists_fixed_lift hC hH {g i} v (by rintro _ rfl; exact hv)
    exact ⟨u, hu (g i) rfl, h⟩
  no_inv v hv := by
    have hconst := const_of_fixed (k := 𝔽) htrans (v := (v : Fin n → 𝔽)) (by
      rintro _ ⟨i, rfl⟩
      exact congrArg Subtype.val (hv i))
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le e) hC.radius
    have hsum : ∑ j, (v : Fin n → 𝔽) j = 0 := mem_P0.mp v.2
    have h0 : (v : Fin n → 𝔽) ⟨0, hn⟩ = 0 := by
      rw [Finset.sum_congr rfl fun j _ => hconst j ⟨0, hn⟩, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, natCast_eq_one hC, one_mul] at hsum
      exact hsum
    exact Subtype.ext (funext fun j => (hconst j ⟨0, hn⟩).trans h0)
  no_inv_quot v hv :=
    mem_of_forall_sub_mem hC (S := Set.range fun i => (g i : Equiv.Perm (Fin n)))
      (by rintro _ ⟨i, rfl⟩; exact hH _ (g i).2) htrans
      (by rintro _ ⟨i, rfl⟩; exact hv i)

/-- **Fixed spaces** [GM, Corollary 2.4].  If `γ` has `c` cycles, its fixed space on the
even part of the code has dimension `(c - 1)/2`. -/
theorem finrank_fixed_even (hC : IsPerfect C e) (hH : ∀ σ ∈ H, C ≤ C.comap (permRep 𝔽 n σ))
    (γ : H) :
    2 * finrank 𝔽 (LinearMap.ker
        ((rep0 H).subrepresentation (even C) (isLagrangian hC hH).stable γ -
          (1 : Module.End 𝔽 (even C)))) + 1 =
      finrank 𝔽 (LinearMap.ker (permRep 𝔽 n γ - 1)) := by
  have h1 := (isLagrangian hC hH).finrank_fixed γ fun v hv => by
    obtain ⟨u, hu, h⟩ := exists_fixed_lift hC hH {γ} v (by rintro _ rfl; exact hv)
    exact ⟨u, hu γ rfl, h⟩
  have h2 := finrank_fixed_P0 (k := 𝔽) (natCast_ne_zero hC) (γ : Equiv.Perm (Fin n))
  have h3 : finrank 𝔽 (LinearMap.ker (rep0 H γ - 1)) =
      finrank 𝔽 (LinearMap.ker (PermModule.rep0 𝔽 n γ - 1)) := rfl
  omega

/-- The same for the quotient `P0/C₀`. -/
theorem finrank_fixed_quot (hC : IsPerfect C e) (hH : ∀ σ ∈ H, C ≤ C.comap (permRep 𝔽 n σ))
    (γ : H) :
    2 * finrank 𝔽 (LinearMap.ker
        ((rep0 H).quotient (even C) (isLagrangian hC hH).stable γ -
          (1 : Module.End 𝔽 (P0 𝔽 n ⧸ even C)))) + 1 =
      finrank 𝔽 (LinearMap.ker (permRep 𝔽 n γ - 1)) := by
  have hloc : ∀ v, rep0 H γ v - v ∈ even C → ∃ u, rep0 H γ u = u ∧ v - u ∈ even C :=
    fun v hv => by
      obtain ⟨u, hu, h⟩ := exists_fixed_lift hC hH {γ} v (by rintro _ rfl; exact hv)
      exact ⟨u, hu γ rfl, h⟩
  have h0 := (isLagrangian hC hH).finrank_fixed_quot γ hloc
  have h1 := finrank_fixed_even hC hH γ
  omega

/-! ### The theorem -/

section theoremA

variable (hC : IsPerfect C e) (hH : ∀ σ ∈ H, C ≤ C.comap (permRep 𝔽 n σ)) {r : ℕ}
  (g : Fin r → H) (hprod : (List.ofFn g).prod = 1)
  (htrans : ∀ x y, ∃ σ ∈ Subgroup.closure (Set.range fun i => (g i : Equiv.Perm (Fin n))),
    σ x = y)
include hC hH hprod htrans

/-- `dim H1par(P0)` is twice the genus given by the Riemann-Hurwitz formula: with `cᵢ` the
number of cycles of `gᵢ`, the formula reads `2 genus - 2 = -2 n + ∑ (n - cᵢ)`. -/
theorem finrank_H1par_P0 :
    finrank 𝔽 (H1par (rep0 H) g) + 2 * n +
        ∑ i, finrank 𝔽 (LinearMap.ker (permRep 𝔽 n (g i) - 1)) = r * n + 2 := by
  have L := isLagrangian hC hH
  have A := admissible hC hH g hprod htrans
  have h1 := finrank_H1par (rep0 H) g hprod A.no_inv (L.iSup_range_eq_top A.no_inv)
  have h2 := finrank_P0 (k := 𝔽) (natCast_ne_zero hC)
  have h3 : ∀ i, finrank 𝔽 (LinearMap.ker (rep0 H (g i) - 1)) + 1 =
      finrank 𝔽 (LinearMap.ker (permRep 𝔽 n (g i) - 1)) :=
    fun i => finrank_fixed_P0 (k := 𝔽) (natCast_ne_zero hC) (g i : Equiv.Perm (Fin n))
  have h4 : ∑ i, finrank 𝔽 (LinearMap.ker (permRep 𝔽 n (g i) - 1)) =
      ∑ i, finrank 𝔽 (LinearMap.ker (rep0 H (g i) - 1)) + r := by
    rw [← Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib]
    simp
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hC.radius; omega⟩
  have h5 : finrank 𝔽 (P0 𝔽 n) = m := by omega
  rw [h5] at h1
  rw [h4]
  have h6 : r * n = r * m + r := by rw [hm]; ring
  omega

end theoremA

/-! ### Vanishing of `H¹` -/

/-- An additive function on the stabilizer of a point with values in `𝔽₂` vanishes when the
stabilizer is generated by elements of odd order. -/
theorem additive_eq_zero_of_odd (H : Subgroup (Equiv.Perm (Fin n))) (x0 : Fin n)
    (hodd : ∀ h : H, (h : Equiv.Perm (Fin n)) x0 = x0 →
      h ∈ Subgroup.closure
        {t : H | (t : Equiv.Perm (Fin n)) x0 = x0 ∧ ∃ m : ℕ, Odd m ∧ t ^ m = 1})
    (φ : H → 𝔽)
    (hφ : ∀ h h' : H, (h : Equiv.Perm (Fin n)) x0 = x0 → (h' : Equiv.Perm (Fin n)) x0 = x0 →
      φ (h * h') = φ h + φ h')
    (h : H) (hh : (h : Equiv.Perm (Fin n)) x0 = x0) : φ h = 0 := by
  have h1 : φ 1 = 0 := by
    have := hφ 1 1 rfl rfl
    rw [mul_one] at this
    exact left_eq_add.mp this
  let K : Subgroup H :=
    { carrier := {h | (h : Equiv.Perm (Fin n)) x0 = x0 ∧ φ h = 0}
      one_mem' := ⟨rfl, h1⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨?_, ?_⟩
        · rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hb, ha]
        · rw [hφ a b ha hb, ha', hb', add_zero]
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        have hinv : ((a⁻¹ : H) : Equiv.Perm (Fin n)) x0 = x0 := by
          rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq]
          exact ha.symm
        refine ⟨hinv, ?_⟩
        have := hφ a a⁻¹ ha hinv
        rw [mul_inv_cancel, h1, ha', zero_add] at this
        exact this.symm }
  have hle : Subgroup.closure
      {t : H | (t : Equiv.Perm (Fin n)) x0 = x0 ∧ ∃ m : ℕ, Odd m ∧ t ^ m = 1} ≤ K := by
    rw [Subgroup.closure_le]
    rintro t ⟨ht, m, hm, htm⟩
    refine ⟨ht, ?_⟩
    have hpow : ∀ j : ℕ, ((t ^ j : H) : Equiv.Perm (Fin n)) x0 = x0 ∧ φ (t ^ j) = j • φ t := by
      intro j
      induction j with
      | zero => exact ⟨rfl, by rw [pow_zero, h1, zero_smul]⟩
      | succ j ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ht, ih.1]
        · rw [pow_succ, hφ _ _ ih.1 ht, ih.2, succ_nsmul]
    have h2 := (hpow m).2
    rw [htm, h1, nsmul_eq_mul, ZMod.natCast_eq_one_iff_odd.mpr hm, one_mul] at h2
    exact h2.symm
  exact (hle (hodd h hh)).2

/-- **Vanishing of `H¹(H, C₀)`.**  Let `H` be a transitive group preserving a perfect code
`C`, such that every additive function from a point stabilizer to `𝔽₂` vanishes.  Then
every crossed homomorphism from `H` to the even part of `C` is principal.

By Shapiro's lemma the crossed homomorphism is `γ ↦ N - γ N` for a vector `N`; the coset
of `N` modulo `C` is fixed by `H`, so `N` is in `C`, and it can be made even by adding `𝟙`. -/
theorem h1Vanishes (hC : IsPerfect C e) (hH : ∀ σ ∈ H, C ≤ C.comap (permRep 𝔽 n σ))
    (x0 : Fin n) (htrans : ∀ x, ∃ σ : H, (σ : Equiv.Perm (Fin n)) x0 = x)
    (hstab : ∀ φ : H → 𝔽,
      (∀ h h' : H, (h : Equiv.Perm (Fin n)) x0 = x0 → (h' : Equiv.Perm (Fin n)) x0 = x0 →
        φ (h * h') = φ h + φ h') →
      ∀ h : H, (h : Equiv.Perm (Fin n)) x0 = x0 → φ h = 0) :
    H1Vanishes ((rep0 H).subrepresentation (even C) (isLagrangian hC hH).stable) := by
  intro z hz
  obtain ⟨N, hN⟩ := crossed_eq_coboundary H x0 htrans hstab
    (fun γ => ((z γ : P0 𝔽 n) : Fin n → 𝔽)) (fun γ δ => by rw [hz]; rfl)
  have htrans' : ∀ x y, ∃ σ ∈ Subgroup.closure (H : Set (Equiv.Perm (Fin n))), σ x = y := by
    intro x y
    obtain ⟨σ, hσ⟩ := htrans x
    obtain ⟨τ, hτ⟩ := htrans y
    refine ⟨τ * σ⁻¹, Subgroup.subset_closure (H.mul_mem τ.2 (H.inv_mem σ.2)), ?_⟩
    rw [Equiv.Perm.mul_apply, ← hσ]
    exact (congrArg _ (Equiv.symm_apply_apply _ x0)).trans hτ
  have hNC : N ∈ C := mem_of_forall_sub_mem hC (S := (H : Set (Equiv.Perm (Fin n)))) hH htrans'
    fun σ hσ => by
      have h1 : ((z ⟨σ, hσ⟩ : P0 𝔽 n) : Fin n → 𝔽) = N - permRep 𝔽 n σ N := hN ⟨σ, hσ⟩
      have h2 : permRep 𝔽 n σ N - N = -((z ⟨σ, hσ⟩ : P0 𝔽 n) : Fin n → 𝔽) := by
        rw [h1]
        abel
      rw [h2]
      exact C.neg_mem (z ⟨σ, hσ⟩).2
  have hm0 : N - dot 𝔽 n (one 𝔽 n) N • one 𝔽 n ∈ P0 𝔽 n := sub_smul_one_mem hC N
  have hmC : (⟨_, hm0⟩ : P0 𝔽 n) ∈ even C :=
    mem_even.mpr (C.sub_mem hNC (C.smul_mem _ (one_mem hC)))
  refine ⟨-⟨⟨_, hm0⟩, hmC⟩, fun γ => Subtype.ext (Subtype.ext ?_)⟩
  have h1 : ((z γ : P0 𝔽 n) : Fin n → 𝔽) = N - permRep 𝔽 n γ N := hN γ
  rw [h1]
  show permRep 𝔽 n γ (-(N - dot 𝔽 n (one 𝔽 n) N • one 𝔽 n)) -
    -(N - dot 𝔽 n (one 𝔽 n) N • one 𝔽 n) = _
  rw [map_neg, map_sub, map_smul, permRep_one]
  abel

end PerfectCode
