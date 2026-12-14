/-
Complex conjugation on `H¹par(P0)` and on the Golay Lagrangian [GM, Theorem 7.2 (iii)].

For the three real rows `i = 0, 1, 4` of Table 1, the triple `(g₁, bᵢ, cᵢ)` has the real
structure `c₀` (`M23.Conjugation`), so complex conjugation acts on `H¹par(P0)` by the
operator `Φ` of `M23.RealStructure`.  This file proves:

* `Φ` is an involution and preserves the Golay Lagrangian `W_G`;
* the fixed space of `Φ` on `H¹par(P0)` has dimension `5, 4, 4` for the rows `1, 0, 4`;
* the fixed space of `Φ` on `W_G` has dimension `3, 2, 2`;
* for row `1`, the class of the triple of [HJLPPZ26], `Φ` acts on `W_G` as a transvection:
  `Φ - 1` has rank one and square zero.

The dimensions are read from certificates (`M23.Data.Conj`, found by `gen/conj.py`): cocycles
whose classes are fixed, cocycles `y` for which the classes `Φ y - y` are independent, and
in both cases linear forms on tuples that vanish on coboundaries and are dual to the
classes.  The kernel checks the certificates on bit masks; the first half of this file
translates the functions on masks of `M23.Kit.BitCode` into statements about tuples.

That `Φ` is the action of complex conjugation on `H¹(X, 𝔽₂)` is geometry and is not
formalized.

[GM] J. A. Janik, The Golay code and the arithmetic of the Mathieu M23 cover.
-/
import M23.RealStructure
import M23.ResultA
import M23.Conjugation
import M23.Data.Conj

namespace Mathieu

open M23.Kit M23.Data PermModule PerfectCode Parabolic Module Nielsen

local notation "𝔽" => ZMod 2

/-! ### The projection to `P0` -/

/-- The projection `v ↦ v - (𝟙 · v) 𝟙` of `𝔽₂²³` to `P0`. -/
def proj0 : (Fin 23 → 𝔽) →ₗ[𝔽] P0 𝔽 23 :=
  LinearMap.codRestrict (P0 𝔽 23)
    (LinearMap.id - (dot 𝔽 23 (one 𝔽 23)).smulRight (one 𝔽 23))
    fun v => by
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
      exact sub_smul_one_mem golay_perfect v

theorem proj0_coe (v : Fin 23 → 𝔽) :
    ((proj0 v : P0 𝔽 23) : Fin 23 → 𝔽) = v - dot 𝔽 23 (one 𝔽 23) v • one 𝔽 23 := rfl

/-- The permutation representation of `M₂₃` on `𝔽₂²³`. -/
def repA : Representation 𝔽 M23 (Fin 23 → 𝔽) := (permRep 𝔽 23).comp M23.subtype

theorem repA_apply (γ : M23) (v : Fin 23 → 𝔽) : repA γ v = permRep 𝔽 23 (γ : P23) v := rfl

theorem proj0_equivariant : Equivariant repA (rep0 M23) proj0 := by
  intro γ v
  apply Subtype.ext
  have h : dot 𝔽 23 (one 𝔽 23) (permRep 𝔽 23 (γ : P23) v) = dot 𝔽 23 (one 𝔽 23) v :=
    dot_permRep (γ : P23) (one 𝔽 23) v
  rw [rep0_coe, proj0_coe, proj0_coe, repA_apply, map_sub, map_smul, permRep_one, h]

/-- A linear form that vanishes on `𝟙` does not see the projection. -/
theorem dot_proj0 {w : Fin 23 → 𝔽} (hw : dot 𝔽 23 (one 𝔽 23) w = 0) (v : Fin 23 → 𝔽) :
    dot 𝔽 23 w (proj0 v : Fin 23 → 𝔽) = dot 𝔽 23 w v := by
  rw [proj0_coe, map_sub, map_smul, dot_comm w (one 𝔽 23), hw, smul_zero, sub_zero]

theorem dot_permRep_inv (σ : P23) (u v : Fin 23 → 𝔽) :
    dot 𝔽 23 u (permRep 𝔽 23 σ v) = dot 𝔽 23 (permRep 𝔽 23 σ⁻¹ u) v := by
  simp only [dot_apply, permRep_apply, inv_inv]
  exact (Equiv.sum_comp σ (fun i => u i * v (σ⁻¹ i))).symm.trans
    (Finset.sum_congr rfl fun i _ => by simp)

/-! ### Triples of masks as tuples of vectors -/

/-- The tuple of vectors of a triple of masks. -/
def vt (m : M3) : Fin 3 → (Fin 23 → 𝔽) := ![vec 23 m.1, vec 23 m.2.1, vec 23 m.2.2]

/-- The tuple of `P0` of a triple of masks. -/
def pt (m : M3) : Fin 3 → P0 𝔽 23 := fun j => proj0 (vt m j)

theorem vec_xor' (m m' : ℕ) : vec 23 (Nat.xor m m') = vec 23 m + vec 23 m' := vec_xor 23 m m'

theorem vt_xor3 (a b : M3) : vt (xor3 a b) = vt a + vt b := by
  funext j
  fin_cases j <;> exact vec_xor' _ _

theorem pt_xor3 (a b : M3) : pt (xor3 a b) = pt a + pt b := by
  funext j
  simp only [pt, vt_xor3, Pi.add_apply, map_add]

theorem eq3_spec {a b : M3} (h : eq3 a b = true) : a = b := by
  simp only [eq3, Bool.and_eq_true, nat_beq_iff] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

theorem repA_vec (γ : M23) (m : ℕ) :
    repA γ (vec 23 m) = vec 23 (actMask (code (γ : P23)⁻¹) m) := permRep_vec _ _

theorem repA_add_vec (γ : M23) (m : ℕ) :
    repA γ (vec 23 m) + vec 23 m = vec 23 (Nat.xor (actMask (code (γ : P23)⁻¹) m) m) := by
  rw [vec_xor', repA_vec]

theorem repA_conj_vec (x γ : M23) (m : ℕ) :
    -(repA (γ * x⁻¹) (vec 23 m)) = vec 23 (actMask (code ((x : P23) * (γ : P23)⁻¹)) m) := by
  have e : ((γ * x⁻¹ : M23) : P23)⁻¹ = (x : P23) * (γ : P23)⁻¹ := by simp [mul_inv_rev]
  rw [ZModModule.neg_eq_self, repA_vec, e]

section codes

variable (g : Fin 3 → M23) (x : M23)

/-- The codes of the inverses of the entries of a triple. -/
def invC : M3 := (code (g 0 : P23)⁻¹, code (g 1 : P23)⁻¹, code (g 2 : P23)⁻¹)

/-- The codes of the entries of a triple. -/
def fwdC : M3 := (code (g 0 : P23), code (g 1 : P23), code (g 2 : P23))

/-- The codes of the permutations `x gⱼ⁻¹`, the inverses of `gⱼ x⁻¹`. -/
def cnjC : M3 :=
  (code ((x : P23) * (g 0 : P23)⁻¹), code ((x : P23) * (g 1 : P23)⁻¹),
    code ((x : P23) * (g 2 : P23)⁻¹))

/-! ### The operations on masks -/

theorem dif_vt (v : M3) : dif repA g (vt v) = vt (difM (invC g) v) := by
  funext j
  rw [dif_apply, ZModModule.sub_eq_add]
  fin_cases j <;> exact repA_add_vec _ _

theorem rel_vt (c : M3) : rel repA g (vt c) = vec 23 (relM (invC g) c) := by
  rw [rel_three, map_mul_apply]
  show vec 23 c.1 + repA (g 0) (vec 23 c.2.1) + repA (g 0) (repA (g 1) (vec 23 c.2.2)) =
    vec 23 (Nat.xor (Nat.xor c.1 (actMask (code (g 0 : P23)⁻¹) c.2.1))
      (actMask (code (g 0 : P23)⁻¹) (actMask (code (g 1 : P23)⁻¹) c.2.2)))
  rw [vec_xor', vec_xor', repA_vec, repA_vec, repA_vec]

theorem conjT_vt (c : M3) : conjT repA g x (vt c) = vt (conjM (cnjC g x) c) := by
  funext j
  fin_cases j <;> exact repA_conj_vec x _ _

theorem cob_vt (a : ℕ) : cob repA g (vec 23 a) = vt (difM (invC g) (a, a, a)) := by
  rw [← dif_vt, ← dif_const]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem dif_pt (v : M3) : dif (rep0 M23) g (pt v) = pt (difM (invC g) v) := by
  unfold pt
  rw [dif_map proj0_equivariant, dif_vt]

theorem rel_pt (c : M3) : rel (rep0 M23) g (pt c) = proj0 (vec 23 (relM (invC g) c)) := by
  unfold pt
  rw [rel_map g proj0_equivariant, rel_vt]

theorem conjT_pt (c : M3) : conjT (rep0 M23) g x (pt c) = pt (conjM (cnjC g x) c) := by
  unfold pt
  rw [conjT_map proj0_equivariant, conjT_vt]

theorem cob_pt (a : ℕ) :
    cob (rep0 M23) g (proj0 (vec 23 a)) = pt (difM (invC g) (a, a, a)) := by
  unfold pt
  rw [cob_map proj0_equivariant, cob_vt]

/-- `Φ z - z` for the cocycle `z` with primitives `v`. -/
theorem conjT_sub (v : M3) :
    conjT (rep0 M23) g x (pt (difM (invC g) v)) - pt (difM (invC g) v) =
      pt (phi1M (invC g) (cnjC g x) v) := by
  rw [conjT_pt, ZModModule.sub_eq_add, ← pt_xor3]
  rfl

/-! ### Classes -/

theorem pt_mem_Zpar {v : M3} (h : relM (invC g) (difM (invC g) v) = 0) :
    pt (difM (invC g) v) ∈ Zpar (rep0 M23) g := by
  rw [← dif_pt]
  apply dif_mem_Zpar
  rw [dif_pt, rel_pt, h, vec_zero, map_zero]

/-- The class of the cocycle whose primitives are the vectors of the masks `v`; zero when
the tuple does not satisfy the cocycle relation. -/
def cls (v : M3) : H1par (rep0 M23) g :=
  if h : relM (invC g) (difM (invC g) v) = 0 then
    Submodule.Quotient.mk ⟨pt (difM (invC g) v), pt_mem_Zpar g h⟩
  else 0

theorem cls_eq {v : M3} (h : relM (invC g) (difM (invC g) v) = 0) :
    cls g v = Submodule.Quotient.mk ⟨pt (difM (invC g) v), pt_mem_Zpar g h⟩ := by
  unfold cls
  simp only [h, ↓reduceDIte]

/-! ### Linear forms -/

/-- The linear form on tuples given by a triple of masks. -/
def form (μ : M3) : (Fin 3 → P0 𝔽 23) →ₗ[𝔽] 𝔽 :=
  ∑ j : Fin 3, dot 𝔽 23 (vt μ j) ∘ₗ (P0 𝔽 23).subtype ∘ₗ LinearMap.proj j

theorem form_apply (μ : M3) (c : Fin 3 → P0 𝔽 23) :
    form μ c = ∑ j : Fin 3, dot 𝔽 23 (vt μ j) (c j : Fin 23 → 𝔽) := by
  simp [form, LinearMap.sum_apply]

theorem dot_one_of_even {m : ℕ} (h : Nat.mod (popc m 23) 2 = 0) :
    dot 𝔽 23 (one 𝔽 23) (vec 23 m) = 0 := by
  rw [dot_one_vec]
  exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero h)

theorem even3_spec {μ : M3} (h : even3 μ = true) (j : Fin 3) :
    dot 𝔽 23 (one 𝔽 23) (vt μ j) = 0 := by
  simp only [even3, Bool.and_eq_true, nat_beq_iff] at h
  fin_cases j
  · exact dot_one_of_even h.1.1
  · exact dot_one_of_even h.1.2
  · exact dot_one_of_even h.2

/-- The value of an even form on the tuple of a triple of masks. -/
theorem form_pt {μ : M3} (hμ : even3 μ = true) (c : M3) :
    form μ (pt c) = ((pairM μ c : ℕ) : 𝔽) := by
  rw [form_apply, Fin.sum_univ_three]
  show dot 𝔽 23 (vt μ 0) (proj0 (vt c 0) : Fin 23 → 𝔽) +
    dot 𝔽 23 (vt μ 1) (proj0 (vt c 1) : Fin 23 → 𝔽) +
    dot 𝔽 23 (vt μ 2) (proj0 (vt c 2) : Fin 23 → 𝔽) = _
  rw [dot_proj0 (even3_spec hμ 0), dot_proj0 (even3_spec hμ 1), dot_proj0 (even3_spec hμ 2)]
  show dot 𝔽 23 (vec 23 μ.1) (vec 23 c.1) + dot 𝔽 23 (vec 23 μ.2.1) (vec 23 c.2.1) +
    dot 𝔽 23 (vec 23 μ.2.2) (vec 23 c.2.2) = _
  rw [dot_vec, dot_vec, dot_vec, ← Nat.cast_add, ← Nat.cast_add]
  exact (ZMod.natCast_mod _ 2).symm

/-- The value of a form on a coboundary. -/
theorem form_cob (μ : M3) (a : P0 𝔽 23) :
    form μ (cob (rep0 M23) g a) = dot 𝔽 23 (vec 23 (coM (fwdC g) μ)) (a : Fin 23 → 𝔽) := by
  have key : ∀ (γ : M23) (m : ℕ),
      dot 𝔽 23 (vec 23 m) ((rep0 M23 γ a - a : P0 𝔽 23) : Fin 23 → 𝔽) =
        dot 𝔽 23 (vec 23 (Nat.xor (actMask (code (γ : P23)) m) m)) a := by
    intro γ m
    rw [Submodule.coe_sub, rep0_coe, map_sub, dot_permRep_inv, permRep_vec, inv_inv, vec_xor',
      map_add, LinearMap.add_apply, ZModModule.sub_eq_add]
  rw [form_apply, Fin.sum_univ_three]
  simp only [cob_apply]
  show dot 𝔽 23 (vec 23 μ.1) _ + dot 𝔽 23 (vec 23 μ.2.1) _ + dot 𝔽 23 (vec 23 μ.2.2) _ = _
  rw [key, key, key, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add,
    ← vec_xor', ← vec_xor']
  rfl

theorem form_Bpar {μ : M3} (h : coM (fwdC g) μ = 0) {c : Fin 3 → P0 𝔽 23}
    (hc : c ∈ Bpar (rep0 M23) g) : form μ c = 0 := by
  obtain ⟨a, rfl⟩ := hc
  rw [form_cob, h, vec_zero, map_zero, LinearMap.zero_apply]

/-! ### Classes in the Golay Lagrangian -/

theorem comb3_mem (w : M3) (j : Fin 3) : vt (comb3 golayBasis w) j ∈ golay := by
  rw [golay_eq]
  fin_cases j <;> exact vec_comb_mem 23 golayBasis _

theorem proj0_mem_golay₀ {v : Fin 23 → 𝔽} (hv : v ∈ golay) : proj0 v ∈ golay₀ := by
  show (proj0 v : Fin 23 → 𝔽) ∈ golay
  rw [proj0_coe]
  exact golay.sub_mem hv (golay.smul_mem _ one_mem_golay)

/-- A class whose primitives are in the Golay code lies in `W_G`. -/
theorem cls_mem_WG (w : M3) (h : relM (invC g) (difM (invC g) (comb3 golayBasis w)) = 0) :
    cls g (comb3 golayBasis w) ∈ WG g := by
  let v' : Fin 3 → golay₀ := fun j =>
    ⟨proj0 (vt (comb3 golayBasis w) j), proj0_mem_golay₀ (comb3_mem w j)⟩
  have hz : dif (rep0 M23) g (fun j => golay₀.subtype (v' j)) ∈ Zpar (rep0 M23) g := by
    show dif (rep0 M23) g (pt (comb3 golayBasis w)) ∈ _
    rw [dif_pt]
    exact pt_mem_Zpar g h
  have key := mk_dif_mem_range (g := g) golay_lagrangian.subtype_equivariant
    (Submodule.injective_subtype _) v' hz
  have e : (⟨pt (difM (invC g) (comb3 golayBasis w)), pt_mem_Zpar g h⟩ : Zpar (rep0 M23) g) =
      ⟨_, hz⟩ := Subtype.ext (dif_pt g _).symm
  rw [cls_eq g h, e]
  exact key

end codes

/-! ### Fixed classes and classes in the image -/

section families

variable {g : Fin 3 → M23} {x : M23} (hR : IsReal g x)

/-- Classes fixed by conjugation, independent by duality. -/
theorem fix_family {m : ℕ} (v : Fin m → M3) (a : Fin m → ℕ) (μ : Fin m → M3)
    (hrel : ∀ i, relM (invC g) (difM (invC g) (v i)) = 0)
    (hfix : ∀ i, phi1M (invC g) (cnjC g x) (v i) = difM (invC g) (a i, a i, a i))
    (hev : ∀ i, even3 (μ i) = true) (hco : ∀ i, coM (fwdC g) (μ i) = 0)
    (hpair : ∀ i j, pairM (μ j) (difM (invC g) (v i)) = if i = j then 1 else 0) :
    LinearIndependent 𝔽 (fun i => cls g (v i)) ∧
      ∀ i, conjH (rep0 M23) hR (cls g (v i)) = cls g (v i) := by
  let zz : Fin m → Zpar (rep0 M23) g := fun i =>
    ⟨pt (difM (invC g) (v i)), pt_mem_Zpar g (hrel i)⟩
  constructor
  · have e : (fun i => cls g (v i)) =
        fun i => (Submodule.Quotient.mk (zz i) : H1par (rep0 M23) g) :=
      funext fun i => cls_eq g (hrel i)
    rw [e]
    refine linearIndependent_mk (rep0 M23) zz (fun j => form (μ j))
      (fun j c hc => form_Bpar g (hco j) hc) fun i j => ?_
    show form (μ j) (pt (difM (invC g) (v i))) = _
    rw [form_pt (hev j), hpair i j]
    split_ifs <;> simp
  · intro i
    rw [cls_eq g (hrel i), conjH_mk, Submodule.Quotient.eq]
    show conjT (rep0 M23) g x (pt (difM (invC g) (v i))) - pt (difM (invC g) (v i)) ∈
      Bpar (rep0 M23) g
    rw [conjT_sub, hfix i, ← cob_pt]
    exact ⟨_, rfl⟩

/-- Classes `Φ y - y`, independent by duality. -/
theorem ran_family {n : ℕ} (v : Fin n → M3) (μ : Fin n → M3)
    (hrel : ∀ i, relM (invC g) (difM (invC g) (v i)) = 0)
    (hev : ∀ i, even3 (μ i) = true) (hco : ∀ i, coM (fwdC g) (μ i) = 0)
    (hpair : ∀ i j, pairM (μ j) (phi1M (invC g) (cnjC g x) (v i)) = if i = j then 1 else 0) :
    LinearIndependent 𝔽 (fun i => conjH (rep0 M23) hR (cls g (v i)) - cls g (v i)) := by
  let zz : Fin n → Zpar (rep0 M23) g := fun i =>
    ⟨pt (difM (invC g) (v i)), pt_mem_Zpar g (hrel i)⟩
  have e : (fun i => conjH (rep0 M23) hR (cls g (v i)) - cls g (v i)) =
      fun i => (Submodule.Quotient.mk (conjZ (rep0 M23) hR (zz i) - zz i) :
        H1par (rep0 M23) g) :=
    funext fun i => by
      rw [cls_eq g (hrel i)]
      rfl
  rw [e]
  refine linearIndependent_mk (rep0 M23) (fun i => conjZ (rep0 M23) hR (zz i) - zz i)
    (fun j => form (μ j)) (fun j c hc => form_Bpar g (hco j) hc) fun i j => ?_
  show form (μ j)
    (conjT (rep0 M23) g x (pt (difM (invC g) (v i))) - pt (difM (invC g) (v i))) = _
  rw [conjT_sub, form_pt (hev j), hpair i j]
  split_ifs <;> simp

end families

/-! ### Certificates -/

theorem cond_beq (a b : ℕ) : cond (Nat.beq a b) 1 0 = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp [Nat.beq_refl]
  · have h' : Nat.beq a b = false := by
      rw [← Bool.not_eq_true, nat_beq_iff]
      exact h
    simp [h, h']

theorem fixOK_spec {y f u : M3} {p : M3 → M3} {L : List (M3 × ℕ × M3)}
    (h : fixOK y f u p L = true) :
    (∀ i : Fin L.length, relM y (difM y (p (L.getD i dF).1)) = 0) ∧
    (∀ i : Fin L.length, phi1M y u (p (L.getD i dF).1) =
      difM y ((L.getD i dF).2.1, (L.getD i dF).2.1, (L.getD i dF).2.1)) ∧
    (∀ i : Fin L.length, even3 (L.getD i dF).2.2 = true) ∧
    (∀ i : Fin L.length, coM f (L.getD i dF).2.2 = 0) ∧
    (∀ i j : Fin L.length,
      pairM (L.getD j dF).2.2 (difM y (p (L.getD i dF).1)) = if i = j then 1 else 0) := by
  have key := fun i : Fin L.length => all_range h i.isLt
  simp only [Bool.and_eq_true, nat_beq_iff] at key
  refine ⟨fun i => (key i).1.1.1.1, fun i => eq3_spec (key i).1.1.1.2, fun i => (key i).1.1.2,
    fun i => (key i).1.2, fun i j => ?_⟩
  have h1 := all_range (key i).2 j.isLt
  rw [nat_beq_iff, cond_beq] at h1
  rw [h1]
  simp only [Fin.val_inj]

theorem ranOK_spec {y f u : M3} {p : M3 → M3} {L : List (M3 × M3)}
    (h : ranOK y f u p L = true) :
    (∀ i : Fin L.length, relM y (difM y (p (L.getD i dR).1)) = 0) ∧
    (∀ i : Fin L.length, even3 (L.getD i dR).2 = true) ∧
    (∀ i : Fin L.length, coM f (L.getD i dR).2 = 0) ∧
    (∀ i j : Fin L.length,
      pairM (L.getD j dR).2 (phi1M y u (p (L.getD i dR).1)) = if i = j then 1 else 0) := by
  have key := fun i : Fin L.length => all_range h i.isLt
  simp only [Bool.and_eq_true, nat_beq_iff] at key
  refine ⟨fun i => (key i).1.1.1, fun i => (key i).1.1.2, fun i => (key i).1.2, fun i j => ?_⟩
  have h1 := all_range (key i).2 j.isLt
  rw [nat_beq_iff, cond_beq] at h1
  rw [h1]
  simp only [Fin.val_inj]

section certificates

variable {g : Fin 3 → M23} {x : M23} (hR : IsReal g x)

/-- **The fixed space on `H¹par(P0)` from a certificate.** -/
theorem finrank_fixed_of_cert (LF : List (M3 × ℕ × M3)) (LR : List (M3 × M3))
    (hF : fixOK (invC g) (fwdC g) (cnjC g x) id LF = true)
    (hRn : ranOK (invC g) (fwdC g) (cnjC g x) id LR = true)
    (hdim : finrank 𝔽 (H1par (rep0 M23) g) = LF.length + LR.length) :
    finrank 𝔽 (LinearMap.ker (conjH (rep0 M23) hR - 1)) = LF.length ∧
      finrank 𝔽 (LinearMap.range (conjH (rep0 M23) hR - 1)) = LR.length := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fixOK_spec hF
  obtain ⟨r1, r2, r3, r4⟩ := ranOK_spec hRn
  obtain ⟨hu, hu0⟩ := fix_family hR (fun i : Fin LF.length => (LF.getD i dF).1)
    (fun i => (LF.getD i dF).2.1) (fun i => (LF.getD i dF).2.2) f1 f2 f3 f4 f5
  have hw := ran_family hR (fun i : Fin LR.length => (LR.getD i dR).1)
    (fun i => (LR.getD i dR).2) r1 r2 r3 r4
  exact finrank_ker_range (conjH (rep0 M23) hR - 1) hdim _ hu
    (fun i => by
      rw [LinearMap.sub_apply, hu0 i]
      exact sub_self _) _ hw

/-- Conjugation preserves the Golay Lagrangian. -/
theorem conjH_mem_WG {c : H1par (rep0 M23) g} (hc : c ∈ WG g) :
    conjH (rep0 M23) hR c ∈ WG g :=
  conjH_mem_range hR golay_lagrangian.subtype_equivariant hc

/-- Conjugation on the Golay Lagrangian. -/
def conjW : WG g →ₗ[𝔽] WG g :=
  (conjH (rep0 M23) hR).restrict fun _ hc => conjH_mem_WG hR hc

/-- **The fixed space on `W_G` from a certificate**; the primitives are given by their
coordinates in the basis of the Golay code. -/
theorem finrank_fixed_W_of_cert (LF : List (M3 × ℕ × M3)) (LR : List (M3 × M3))
    (hF : fixOK (invC g) (fwdC g) (cnjC g x) (comb3 golayBasis) LF = true)
    (hRn : ranOK (invC g) (fwdC g) (cnjC g x) (comb3 golayBasis) LR = true)
    (hdim : finrank 𝔽 (WG g) = LF.length + LR.length) :
    finrank 𝔽 (LinearMap.ker (conjW hR - 1)) = LF.length ∧
      finrank 𝔽 (LinearMap.range (conjW hR - 1)) = LR.length := by
  have hs := fixOK_spec hF
  have hr := ranOK_spec hRn
  have hfam := fix_family hR
    (fun i : Fin LF.length => comb3 golayBasis (LF.getD i dF).1)
    (fun i => (LF.getD i dF).2.1) (fun i => (LF.getD i dF).2.2) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2
  have hw := ran_family hR (fun i : Fin LR.length => comb3 golayBasis (LR.getD i dR).1)
    (fun i => (LR.getD i dR).2) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  have huS : ∀ i : Fin LF.length, cls g (comb3 golayBasis (LF.getD i dF).1) ∈ WG g :=
    fun i => cls_mem_WG g _ (hs.1 i)
  have hwS : ∀ i : Fin LR.length, cls g (comb3 golayBasis (LR.getD i dR).1) ∈ WG g :=
    fun i => cls_mem_WG g _ (hr.1 i)
  exact finrank_fixed_restrict (conjH (rep0 M23) hR) (WG g) (fun _ hc => conjH_mem_WG hR hc)
    hdim (fun i : Fin LF.length => cls g (comb3 golayBasis (LF.getD i dF).1)) huS hfam.1 hfam.2
    (fun i : Fin LR.length => cls g (comb3 golayBasis (LR.getD i dR).1)) hwS hw

end certificates

/-- An involution `Φ` of a vector space over `𝔽₂` satisfies `(Φ - 1)² = 0`. -/
theorem sub_one_sq {M : Type*} [AddCommGroup M] [Module 𝔽 M] (Φ : M →ₗ[𝔽] M)
    (h : ∀ c, Φ (Φ c) = c) : (Φ - 1) ∘ₗ (Φ - 1) = 0 := by
  refine LinearMap.ext fun c => ?_
  have e : (Φ - 1) ((Φ - 1) c) = (c + c) - (Φ c + Φ c) := by
    have e1 : ∀ v : M, (Φ - 1) v = Φ v - v := fun _ => rfl
    rw [e1, e1, map_sub, h]
    abel
  rw [LinearMap.comp_apply, e, ZModModule.add_self, ZModModule.add_self, sub_zero]
  rfl

/-! ### The three real rows -/

theorem real0 : π 0 = 0 := by decide
theorem real1 : π 1 = 1 := by decide
theorem real4 : π 4 = 4 := by decide

section rows

variable {i : Fin 7} (hi : π i = i)
include hi

/-- `c₀` is a real structure of row `i`. -/
theorem isReal : IsReal (tuple (T i)) (⟨c₀ i, c₀_mem i⟩ : M23) where
  prod := Subtype.ext (g₁_mul_b_mul_c i)
  h0 := Subtype.ext (c₀_g₁ i)
  h1 := Subtype.ext (c₀_b hi)
  h2 := Subtype.ext (c₀_c hi)

/-- **Complex conjugation on `H¹par(P0)`** for a real row. -/
def conjP : H1par (rep0 M23) (tuple (T i)) →ₗ[𝔽] H1par (rep0 M23) (tuple (T i)) :=
  conjH (rep0 M23) (isReal hi)

/-- Conjugation is an involution. -/
theorem conjP_conjP (c : H1par (rep0 M23) (tuple (T i))) : conjP hi (conjP hi c) = c :=
  conjH_conjH (rep0 M23) (isReal hi) (Subtype.ext (c₀_sq hi)) c

/-- Conjugation preserves the Golay Lagrangian. -/
theorem conjP_mem_WG {c : H1par (rep0 M23) (tuple (T i))} (hc : c ∈ WG (tuple (T i))) :
    conjP hi c ∈ WG (tuple (T i)) :=
  conjH_mem_WG (isReal hi) hc

/-- **Complex conjugation on the Golay Lagrangian** for a real row. -/
def conjQ : WG (tuple (T i)) →ₗ[𝔽] WG (tuple (T i)) := conjW (isReal hi)

theorem conjQ_coe (w : WG (tuple (T i))) :
    ((conjQ hi w : WG (tuple (T i))) : H1par (rep0 M23) (tuple (T i))) = conjP hi w := rfl

theorem conjQ_conjQ (w : WG (tuple (T i))) : conjQ hi (conjQ hi w) = w :=
  Subtype.ext (conjP_conjP hi w)

/-- `(Φ - 1)² = 0` on `H¹par(P0)`. -/
theorem conjP_sub_one_sq : (conjP hi - 1) ∘ₗ (conjP hi - 1) = 0 :=
  sub_one_sq _ (conjP_conjP hi)

/-- `(Φ - 1)² = 0` on `W_G`. -/
theorem conjQ_sub_one_sq : (conjQ hi - 1) ∘ₗ (conjQ hi - 1) = 0 :=
  sub_one_sq _ (conjQ_conjQ hi)

end rows

/-- The codes of the inverses of the entries of row `i`. -/
def yRow (i : Fin 7) : M3 := (c1inv, (bL.getD i idPair).2, (cL.getD i idPair).2)

/-- The codes of the entries of row `i`. -/
def fRow (i : Fin 7) : M3 := (c1, (bL.getD i idPair).1, (cL.getD i idPair).1)

/-- The codes of the permutations `c₀ gⱼ⁻¹` of row `i`. -/
def uRow (i : Fin 7) : M3 :=
  (comp (kappaL.getD i idPair).1 c1inv, comp (kappaL.getD i idPair).1 (bL.getD i idPair).2,
    comp (kappaL.getD i idPair).1 (cL.getD i idPair).2)

theorem invC_row (i : Fin 7) : invC (tuple (T i)) = yRow i := by
  show (code g₁⁻¹, code (b i)⁻¹, code (c i)⁻¹) = _
  rw [code_g₁_inv, code_b_inv, code_c_inv]
  rfl

theorem fwdC_row (i : Fin 7) : fwdC (tuple (T i)) = fRow i := by
  show (code g₁, code (b i), code (c i)) = _
  rw [code_g₁, code_b, code_c]
  rfl

theorem cnjC_row (i : Fin 7) : cnjC (tuple (T i)) (⟨c₀ i, c₀_mem i⟩ : M23) = uRow i := by
  show (code (c₀ i * g₁⁻¹), code (c₀ i * (b i)⁻¹), code (c₀ i * (c i)⁻¹)) = _
  rw [code_mul, code_mul, code_mul, code_c₀, code_g₁_inv, code_b_inv, code_c_inv]
  rfl

/-- The dimensions on `H¹par(P0)` for a real row, from a certificate. -/
theorem row_fixed_H {i : Fin 7} (hi : π i = i) (LF : List (M3 × ℕ × M3))
    (LR : List (M3 × M3))
    (hc : fixOK (yRow i) (fRow i) (uRow i) id LF = true ∧
      ranOK (yRow i) (fRow i) (uRow i) id LR = true)
    (hlen : LF.length + LR.length = 8) :
    finrank 𝔽 (LinearMap.ker (conjP hi - 1)) = LF.length ∧
      finrank 𝔽 (LinearMap.range (conjP hi - 1)) = LR.length :=
  finrank_fixed_of_cert (isReal hi) LF LR
    (by rw [invC_row, fwdC_row, cnjC_row]; exact hc.1)
    (by rw [invC_row, fwdC_row, cnjC_row]; exact hc.2)
    (by rw [finrank_H1par_Ni (T_mem i), hlen])

/-- The dimensions on `W_G` for a real row, from a certificate. -/
theorem row_fixed_W {i : Fin 7} (hi : π i = i) (LF : List (M3 × ℕ × M3))
    (LR : List (M3 × M3))
    (hc : fixOK (yRow i) (fRow i) (uRow i) (comb3 golayBasis) LF = true ∧
      ranOK (yRow i) (fRow i) (uRow i) (comb3 golayBasis) LR = true)
    (hlen : LF.length + LR.length = 4) :
    finrank 𝔽 (LinearMap.ker (conjQ hi - 1)) = LF.length ∧
      finrank 𝔽 (LinearMap.range (conjQ hi - 1)) = LR.length :=
  finrank_fixed_W_of_cert (isReal hi) LF LR
    (by rw [invC_row, fwdC_row, cnjC_row]; exact hc.1)
    (by rw [invC_row, fwdC_row, cnjC_row]; exact hc.2)
    (by rw [finrank_WG_Ni (T_mem i), hlen])

/-! ### The certificates -/

theorem certH0 : fixOK (yRow 0) (fRow 0) (uRow 0) id conjFixH0 = true ∧
    ranOK (yRow 0) (fRow 0) (uRow 0) id conjRanH0 = true := by decide +kernel

theorem certH1 : fixOK (yRow 1) (fRow 1) (uRow 1) id conjFixH1 = true ∧
    ranOK (yRow 1) (fRow 1) (uRow 1) id conjRanH1 = true := by decide +kernel

theorem certH4 : fixOK (yRow 4) (fRow 4) (uRow 4) id conjFixH4 = true ∧
    ranOK (yRow 4) (fRow 4) (uRow 4) id conjRanH4 = true := by decide +kernel

theorem certW0 : fixOK (yRow 0) (fRow 0) (uRow 0) (comb3 golayBasis) conjFixW0 = true ∧
    ranOK (yRow 0) (fRow 0) (uRow 0) (comb3 golayBasis) conjRanW0 = true := by decide +kernel

theorem certW1 : fixOK (yRow 1) (fRow 1) (uRow 1) (comb3 golayBasis) conjFixW1 = true ∧
    ranOK (yRow 1) (fRow 1) (uRow 1) (comb3 golayBasis) conjRanW1 = true := by decide +kernel

theorem certW4 : fixOK (yRow 4) (fRow 4) (uRow 4) (comb3 golayBasis) conjFixW4 = true ∧
    ranOK (yRow 4) (fRow 4) (uRow 4) (comb3 golayBasis) conjRanW4 = true := by decide +kernel

/-! ### The results -/

/-- **[GM, Theorem 7.2 (iii)]**: the fixed space of complex conjugation on `H¹par(P0)` has
dimension `5` for row `1` and `4` for the rows `0` and `4`. -/
theorem finrank_fixed_conjP :
    finrank 𝔽 (LinearMap.ker (conjP real1 - 1)) = 5 ∧
      finrank 𝔽 (LinearMap.ker (conjP real0 - 1)) = 4 ∧
      finrank 𝔽 (LinearMap.ker (conjP real4 - 1)) = 4 :=
  ⟨(row_fixed_H real1 conjFixH1 conjRanH1 certH1 rfl).1,
    (row_fixed_H real0 conjFixH0 conjRanH0 certH0 rfl).1,
    (row_fixed_H real4 conjFixH4 conjRanH4 certH4 rfl).1⟩

/-- **[GM, Theorem 7.2 (iii)]**: the fixed space of complex conjugation on the Golay
Lagrangian has dimension `3` for row `1` and `2` for the rows `0` and `4`. -/
theorem finrank_fixed_conjQ :
    finrank 𝔽 (LinearMap.ker (conjQ real1 - 1)) = 3 ∧
      finrank 𝔽 (LinearMap.ker (conjQ real0 - 1)) = 2 ∧
      finrank 𝔽 (LinearMap.ker (conjQ real4 - 1)) = 2 :=
  ⟨(row_fixed_W real1 conjFixW1 conjRanW1 certW1 rfl).1,
    (row_fixed_W real0 conjFixW0 conjRanW0 certW0 rfl).1,
    (row_fixed_W real4 conjFixW4 conjRanW4 certW4 rfl).1⟩

/-- **[GM, Result B (ii)]**: for row `1`, the class of the triple of [HJLPPZ26], complex
conjugation acts on the Golay Lagrangian as a transvection: `Φ - 1` has rank one and
square zero. -/
theorem conjQ_transvection :
    finrank 𝔽 (LinearMap.range (conjQ real1 - 1)) = 1 ∧
      (conjQ real1 - 1) ∘ₗ (conjQ real1 - 1) = 0 :=
  ⟨(row_fixed_W real1 conjFixW1 conjRanW1 certW1 rfl).2, conjQ_sub_one_sq real1⟩

/-- The ranks of `Φ - 1`: `3, 4, 4` on `H¹par(P0)` and `1, 2, 2` on `W_G`, for the rows
`1, 0, 4`. -/
theorem finrank_range_conj :
    (finrank 𝔽 (LinearMap.range (conjP real1 - 1)) = 3 ∧
      finrank 𝔽 (LinearMap.range (conjP real0 - 1)) = 4 ∧
      finrank 𝔽 (LinearMap.range (conjP real4 - 1)) = 4) ∧
    (finrank 𝔽 (LinearMap.range (conjQ real1 - 1)) = 1 ∧
      finrank 𝔽 (LinearMap.range (conjQ real0 - 1)) = 2 ∧
      finrank 𝔽 (LinearMap.range (conjQ real4 - 1)) = 2) :=
  ⟨⟨(row_fixed_H real1 conjFixH1 conjRanH1 certH1 rfl).2,
      (row_fixed_H real0 conjFixH0 conjRanH0 certH0 rfl).2,
      (row_fixed_H real4 conjFixH4 conjRanH4 certH4 rfl).2⟩,
    ⟨(row_fixed_W real1 conjFixW1 conjRanW1 certW1 rfl).2,
      (row_fixed_W real0 conjFixW0 conjRanW0 certW0 rfl).2,
      (row_fixed_W real4 conjFixW4 conjRanW4 certW4 rfl).2⟩⟩

end Mathieu
