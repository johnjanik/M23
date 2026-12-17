/-
Invariants of degree at most five [GM, Proposition 8.1 (ii)].

* `M₂₃`-invariant polynomials of total degree at most `4` are symmetric
  (`isSymmetric_of_totalDegree_le_four`): `M₂₃` is `4`-transitive, so on a monomial with at most
  four variables every permutation of `Sym(23)` agrees with an element of `M₂₃`.
* `M₂₃` has two orbits on five-subsets: those contained in a heptad (`5313` of them) and the others
  (`28336`) (`orbit_five_iff`, `card_fiveSet`, `card_not_fiveSet`).  A five-subset is moved by
  `4`-transitivity to `{0, 1, 2, 3, a}`, and the pointwise stabilizer of `{0, 1, 2, 3}` is
  transitive on the three other points of the heptad through `0, 1, 2, 3` and on the sixteen
  points outside it (listed elements of `M₂₃`, `M23.Data.Invariants`).
* In degree `5` the invariants are spanned by the symmetric polynomials and `J₅`
  (`exists_isSymmetric_sub_J5`).
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import M23.Invariants
import M23.FourTransitive
import M23.Data.Invariants

namespace Mathieu

open M23.Kit M23.Data MvPolynomial

/-! ### Monomials and permutations -/

theorem expo_mapDomain (U : Finset (Fin 23)) (σ : P23) :
    (expo U).mapDomain σ = expo (U.image σ) := by
  show Finsupp.mapDomain.addMonoidHom σ (∑ i ∈ U, Finsupp.single i 1) = _
  rw [map_sum]
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  rw [expo, Finset.sum_image (fun i _ j _ h => σ.injective h)]

theorem degree_mapDomain (σ : P23) (m : Fin 23 →₀ ℕ) :
    Finsupp.degree (m.mapDomain σ) = Finsupp.degree m :=
  Finsupp.sum_mapDomain_index (f := σ) (s := m) (h := fun _ e => e) (fun _ => rfl)
    (fun _ _ _ => rfl)

theorem degree_def (m : Fin 23 →₀ ℕ) : Finsupp.degree m = ∑ i ∈ m.support, m i := rfl

theorem card_support_le_degree (m : Fin 23 →₀ ℕ) : m.support.card ≤ Finsupp.degree m := by
  rw [degree_def, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

theorem degree_expo (U : Finset (Fin 23)) : Finsupp.degree (expo U) = U.card := by
  rw [Finsupp.degree_eq_sum]
  simp only [expo_apply]
  rw [Finset.sum_boole]
  simp

/-- A monomial with as many variables as its degree is squarefree. -/
theorem eq_expo_of_card {m : Fin 23 →₀ ℕ} (h : Finsupp.degree m = m.support.card) :
    m = expo m.support := by
  rw [degree_def, Finset.card_eq_sum_ones] at h
  have h1 := (Finset.sum_eq_sum_iff_of_le (fun i hi =>
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))).mp h.symm
  ext i
  rw [expo_apply]
  by_cases hi : i ∈ m.support
  · simp only [hi, ite_true]
    exact (h1 i hi).symm
  · simp only [hi, ite_false]
    exact Finsupp.notMem_support_iff.mp hi

theorem coeff_sumProd_any (F : Finset (Finset (Fin 23))) (m : Fin 23 →₀ ℕ) :
    (sumProd F).coeff m = ∑ U ∈ F, if expo U = m then 1 else 0 := by
  simp only [sumProd, prod_X_eq, coeff_sum, coeff_monomial]

/-- A polynomial fixed by `M₂₃` has the same coefficient at `m` and at `σ m` when `σ` agrees with
an element of `M₂₃` on the variables of `m`. -/
theorem coeff_eq_of_agree {p : MvPolynomial (Fin 23) ℚ} (hinv : ∀ g ∈ M23, rename g p = p)
    {σ g : P23} {m : Fin 23 →₀ ℕ} (hg : g ∈ M23) (hag : ∀ i ∈ m.support, g i = σ i) :
    p.coeff (m.mapDomain σ) = p.coeff m := by
  rw [← Finsupp.mapDomain_congr hag]
  conv_lhs => rw [← hinv g hg]
  exact coeff_rename_mapDomain g g.injective p m

theorem coeff_image_eq {p : MvPolynomial (Fin 23) ℚ} (hinv : ∀ g ∈ M23, rename g p = p)
    {g : P23} (hg : g ∈ M23) (S : Finset (Fin 23)) :
    p.coeff (expo (S.image g)) = p.coeff (expo S) := by
  rw [← expo_mapDomain]
  conv_lhs => rw [← hinv g hg]
  exact coeff_rename_mapDomain g g.injective p (expo S)

/-! ### Four points -/

/-- The points `0, 1, 2, 3`. -/
def T0 : Finset (Fin 23) := Finset.univ.filter fun i => i.val < 4

theorem mem_T0 {i : Fin 23} : i ∈ T0 ↔ i.val < 4 := by simp [T0]

theorem card_T0 : T0.card = 4 := by decide

/-- On at most four points, every permutation agrees with an element of `M₂₃`. -/
theorem exists_agree (σ : P23) {A : Finset (Fin 23)} (hA : A.card ≤ 4) :
    ∃ g ∈ M23, ∀ i ∈ A, g i = σ i := by
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA (by simp)
  obtain ⟨g₁, hg₁, e₁⟩ := exists_mem_apply (B.orderEmbOfFin hB).toEmbedding
  obtain ⟨g₂, hg₂, e₂⟩ := exists_mem_apply ((B.orderEmbOfFin hB).toEmbedding.trans σ.toEmbedding)
  refine ⟨g₂ * g₁⁻¹, M23.mul_mem hg₂ (M23.inv_mem hg₁), fun i hi => ?_⟩
  have hiB : i ∈ Set.range (B.orderEmbOfFin hB) := by
    rw [Finset.range_orderEmbOfFin]
    exact hAB hi
  obtain ⟨j, rfl⟩ := hiB
  have h1 : g₁⁻¹ (B.orderEmbOfFin hB j) = ⟨j.val, by omega⟩ := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (e₁ j).symm
  rw [Equiv.Perm.mul_apply, h1, e₂ j]
  rfl

/-- `M₂₃` maps any four points onto `0, 1, 2, 3`. -/
theorem exists_to_T0 {T : Finset (Fin 23)} (hT : T.card = 4) : ∃ g ∈ M23, T.image g = T0 := by
  obtain ⟨g, hg, e⟩ := exists_mem_apply (T.orderEmbOfFin hT).toEmbedding
  refine ⟨g⁻¹, M23.inv_mem hg, ?_⟩
  have hT' : T = T0.image g := by
    ext a
    constructor
    · intro ha
      have hr : a ∈ Set.range (T.orderEmbOfFin hT) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      obtain ⟨j, rfl⟩ := hr
      exact Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, mem_T0.mpr j.isLt, e j⟩
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have hb4 : b.val < 4 := mem_T0.mp hb
      have h2 := e ⟨b.val, hb4⟩
      have hbeq : (⟨b.val, by omega⟩ : Fin 23) = b := Fin.ext rfl
      rw [hbeq] at h2
      rw [h2]
      exact Finset.orderEmbOfFin_mem T hT _
  rw [hT', Finset.image_image]
  convert Finset.image_id (s := T0)
  funext i
  simp

/-! ### Two orbits on five-subsets -/

/-- The checks on a listed element: it lies in `M₂₃`, fixes `0, 1, 2, 3` and sends `b` to the
listed point. -/
def witOK (b : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  isInvPair e.2.1 e.2.2 && sift chain e.2.1 && Nat.beq (ap e.2.1 b) e.1 &&
    (List.range 4).all (fun i => Nat.beq (ap e.2.1 i) i)

theorem inside_check : insideWit.map Prod.fst = [4, 10, 16] ∧ insideWit.all (witOK 4) = true := by
  decide +kernel

theorem outside_check :
    outsideWit.map Prod.fst = [5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22] ∧
      outsideWit.all (witOK 5) = true := by
  decide +kernel

theorem exists_wit {L : List (ℕ × ℕ × ℕ)} {b : ℕ} (hL : L.all (witOK b) = true) {q : ℕ}
    (hq : q ∈ L.map Prod.fst) :
    ∃ w ∈ M23, (∀ i ∈ T0, w i = i) ∧ ∀ i : Fin 23, i.val = b → (w i).val = q := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  have h := List.all_eq_true.mp hL e he
  simp only [witOK, Bool.and_eq_true, nat_beq_iff, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hinv, hsift⟩, hb⟩, hfix⟩ := h
  refine ⟨ofPair e.2.1 e.2.2 hinv, by rw [mem_M23_iff, code_ofPair]; exact hsift, ?_, ?_⟩
  · intro i hi
    apply Fin.ext
    rw [← ap_code_fin, code_ofPair]
    exact hfix i (mem_T0.mp hi)
  · intro i hi
    rw [← ap_code_fin, code_ofPair, hi]
    exact hb

theorem heptad0_check : comb golayBasis heptad0Comb = heptad0Mask ∧ popc heptad0Mask 23 = 7 := by
  decide +kernel

/-- The heptad through `0, 1, 2, 3`. -/
def H0 : Finset (Fin 23) := supp (vec 23 heptad0Mask)

theorem isHeptad_H0 : IsHeptad H0 := by
  have h := isHeptad_comb (x := heptad0Comb) (by rw [heptad0_check.1]; exact heptad0_check.2)
  rwa [heptad0_check.1] at h

theorem T0_sub_H0 : T0 ⊆ H0 := by decide

theorem inside_points : ∀ i : Fin 23, i ∈ H0 → i ∉ T0 → i.val ∈ [4, 10, 16] := by decide

theorem outside_points : ∀ i : Fin 23, i ∉ H0 →
    i.val ∈ [5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22] := by
  decide

/-- The two representatives `{0, 1, 2, 3, 4}` (in a heptad) and `{0, 1, 2, 3, 5}` (not). -/
def Sin : Finset (Fin 23) := insert 4 T0
def Sout : Finset (Fin 23) := insert 5 T0

theorem image_T0_of_fix {w : P23} (hw : ∀ i ∈ T0, w i = i) : T0.image ⇑(w⁻¹) = T0 := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have : w⁻¹ b = b := by rw [Equiv.Perm.inv_eq_iff_eq, hw b hb]
    rwa [this]
  · intro ha
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hw a ha]

theorem InHeptad.of_image {T : Finset (Fin 23)} {g : P23} (hg : g ∈ M23)
    (h : InHeptad (T.image g)) : InHeptad T := by
  have h2 := h.image (M23.inv_mem hg)
  rwa [Finset.image_image, show (⇑(g⁻¹) ∘ ⇑g) = id from funext fun i => by simp,
    Finset.image_id] at h2

/-- Every five-subset is moved by `M₂₃` to `{0, 1, 2, 3, 4}` if it lies in a heptad, and to
`{0, 1, 2, 3, 5}` otherwise. -/
theorem exists_to_rep {S : Finset (Fin 23)} (hS : S.card = 5) :
    ∃ g ∈ M23, (InHeptad S ∧ S.image g = Sin) ∨ (¬ InHeptad S ∧ S.image g = Sout) := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
  have hd : (S \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hTS, hS, hT]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd
  have haS : a ∈ S := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
  have haT : a ∉ T := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
  have hSeq : S = insert a T := by
    ext x
    constructor
    · intro hx
      by_cases hxT : x ∈ T
      · exact Finset.mem_insert_of_mem hxT
      · have : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
        rw [ha, Finset.mem_singleton] at this
        exact this ▸ Finset.mem_insert_self a T
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haS
      · exact hTS hx
  obtain ⟨g₁, hg₁, e₁⟩ := exists_to_T0 hT
  have ha' : g₁ a ∉ T0 := by
    intro h
    rw [← e₁] at h
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h
    exact haT (g₁.injective hba ▸ hb)
  have himg : S.image g₁ = insert (g₁ a) T0 := by rw [hSeq, Finset.image_insert, e₁]
  -- moving `g₁ a` to the base point with an element fixing `0, 1, 2, 3`
  have finish : ∀ (b : Fin 23) (L : List (ℕ × ℕ × ℕ)), L.all (witOK b.val) = true →
      (g₁ a).val ∈ L.map Prod.fst → ∃ g ∈ M23, S.image g = insert b T0 := by
    intro b L hL hq
    obtain ⟨w, hw, hfix, hwb⟩ := exists_wit hL hq
    have hwa : w b = g₁ a := Fin.ext (hwb b rfl)
    refine ⟨w⁻¹ * g₁, M23.mul_mem (M23.inv_mem hw) hg₁, ?_⟩
    rw [Equiv.Perm.coe_mul, ← Finset.image_image, himg, Finset.image_insert, image_T0_of_fix hfix]
    congr 1
    rw [Equiv.Perm.inv_eq_iff_eq, hwa]
  by_cases hin : InHeptad S
  · have hin' : InHeptad (insert (g₁ a) T0) := himg ▸ hin.image hg₁
    obtain ⟨H, hH, hsub⟩ := hin'
    obtain ⟨H', -, huniq⟩ := steiner T0 card_T0
    have h1 : H = H' := huniq H ⟨hH, (Finset.subset_insert _ _).trans hsub⟩
    have h2 : H0 = H' := huniq H0 ⟨isHeptad_H0, T0_sub_H0⟩
    have haH0 : g₁ a ∈ H0 := by
      rw [h2, ← h1]
      exact hsub (Finset.mem_insert_self _ _)
    have hq := inside_points _ haH0 ha'
    rw [← inside_check.1] at hq
    obtain ⟨g, hg, e⟩ := finish 4 insideWit inside_check.2 hq
    exact ⟨g, hg, Or.inl ⟨hin, e⟩⟩
  · have haH0 : g₁ a ∉ H0 := by
      intro h
      apply hin
      apply InHeptad.of_image hg₁
      rw [himg]
      exact ⟨H0, isHeptad_H0, Finset.insert_subset h T0_sub_H0⟩
    have hq := outside_points _ haH0
    rw [← outside_check.1] at hq
    obtain ⟨g, hg, e⟩ := finish 5 outsideWit outside_check.2 hq
    exact ⟨g, hg, Or.inr ⟨hin, e⟩⟩

theorem inHeptad_Sin : InHeptad Sin := by
  refine ⟨H0, isHeptad_H0, Finset.insert_subset ?_ T0_sub_H0⟩
  decide

theorem not_inHeptad_Sout : ¬ InHeptad Sout := by
  rintro ⟨H, hH, hsub⟩
  obtain ⟨H', -, huniq⟩ := steiner T0 card_T0
  have h1 : H = H' := huniq H ⟨hH, (Finset.subset_insert _ _).trans hsub⟩
  have h2 : H0 = H' := huniq H0 ⟨isHeptad_H0, T0_sub_H0⟩
  have h5 : (5 : Fin 23) ∈ H0 := by
    rw [h2, ← h1]
    exact hsub (Finset.mem_insert_self _ _)
  exact absurd h5 (by decide)

/-- **Two orbits on five-subsets [GM, Proposition 8.1 (ii)]**: two five-subsets lie in the same
orbit of `M₂₃` exactly when both or neither lie in a heptad. -/
theorem orbit_five_iff {S S' : Finset (Fin 23)} (hS : S.card = 5) (hS' : S'.card = 5) :
    (∃ g ∈ M23, S.image g = S') ↔ (InHeptad S ↔ InHeptad S') := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun h => h.image hg, fun h => h.of_image hg⟩
  · intro hiff
    obtain ⟨g₁, hg₁, h₁⟩ := exists_to_rep hS
    obtain ⟨g₂, hg₂, h₂⟩ := exists_to_rep hS'
    have key : S.image g₁ = S'.image g₂ := by
      rcases h₁ with ⟨hi, e⟩ | ⟨hi, e⟩ <;> rcases h₂ with ⟨hi', e'⟩ | ⟨hi', e'⟩
      · rw [e, e']
      · exact absurd (hiff.mp hi) hi'
      · exact absurd (hiff.mpr hi') hi
      · rw [e, e']
    refine ⟨g₂⁻¹ * g₁, M23.mul_mem (M23.inv_mem hg₂) hg₁, ?_⟩
    rw [Equiv.Perm.coe_mul, ← Finset.image_image, key, Finset.image_image,
      show (⇑(g₂⁻¹) ∘ ⇑g₂) = id from funext fun i => by simp, Finset.image_id]

/-! ### Counting -/

theorem coe_heptadSet : (heptadSet : Set (Finset (Fin 23))) = {s | IsHeptad s} := by
  ext s
  simp [mem_heptadSet]

theorem card_heptadSet : heptadSet.card = 253 := by
  rw [← Set.ncard_coe_finset, coe_heptadSet, ncard_heptads]

theorem fiveSet_eq_biUnion : fiveSet = heptadSet.biUnion (fun H => H.powersetCard 5) := by
  ext T
  simp only [mem_fiveSet, Finset.mem_biUnion, Finset.mem_powersetCard, mem_heptadSet]
  constructor
  · rintro ⟨h5, H, hH, hsub⟩
    exact ⟨H, hH, hsub, h5⟩
  · rintro ⟨H, hH, hsub, h5⟩
    exact ⟨h5, H, hH, hsub⟩

/-- **There are `5313 = 253 · 21` five-subsets contained in heptads.** -/
theorem card_fiveSet : fiveSet.card = 5313 := by
  rw [fiveSet_eq_biUnion, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun H hH => by
      rw [Finset.card_powersetCard, (mem_heptadSet.mp hH).card])]
    rw [Finset.sum_const, card_heptadSet]
    rfl
  · intro H hH H' hH' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT hT'
    rw [Finset.mem_powersetCard] at hT hT'
    have h3 := heptad_inter (mem_heptadSet.mp hH) (mem_heptadSet.mp hH') hne
    have h5 : T.card ≤ (H ∩ H').card := Finset.card_le_card (Finset.subset_inter hT.1 hT'.1)
    omega

/-- **The other orbit has `28336` five-subsets.** -/
theorem card_not_fiveSet :
    ((Finset.univ.powersetCard 5).filter (fun T : Finset (Fin 23) => T ∉ fiveSet)).card =
      28336 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.powersetCard 5)
    (fun T : Finset (Fin 23) => T ∈ fiveSet)
  have h1 : (Finset.univ.powersetCard 5).filter (fun T : Finset (Fin 23) => T ∈ fiveSet) =
      fiveSet := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨(mem_fiveSet.mp h).1, h⟩⟩
  rw [h1, card_fiveSet, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  have h2 : Nat.choose 23 5 = 33649 := by decide
  omega

/-! ### Invariants -/

/-- **Invariants of degree at most four are symmetric [GM, Proposition 8.1 (ii)].** -/
theorem isSymmetric_of_totalDegree_le_four {p : MvPolynomial (Fin 23) ℚ}
    (hp : MvPolynomial.totalDegree p ≤ 4) (hinv : ∀ g ∈ M23, rename g p = p) :
    MvPolynomial.IsSymmetric p := by
  intro σ
  apply MvPolynomial.ext
  intro n
  set m := n.mapDomain ⇑(σ⁻¹) with hm
  have hn : n = m.mapDomain σ := by
    rw [hm, ← Finsupp.mapDomain_comp, show (⇑σ ∘ ⇑(σ⁻¹)) = id from funext fun i => by simp,
      Finsupp.mapDomain_id]
  rw [hn, coeff_rename_mapDomain σ σ.injective p m]
  by_cases hc : m.support.card ≤ 4
  · obtain ⟨g, hg, hag⟩ := exists_agree σ hc
    exact (coeff_eq_of_agree hinv hg hag).symm
  · have hd : p.totalDegree < ∑ i ∈ m.support, m i := by
      have := card_support_le_degree m
      rw [degree_def] at this
      omega
    have hd' : p.totalDegree < ∑ i ∈ (m.mapDomain σ).support, (m.mapDomain σ) i := by
      rw [← degree_def, degree_mapDomain, degree_def]
      exact hd
    rw [coeff_eq_zero_of_totalDegree_lt hd, coeff_eq_zero_of_totalDegree_lt hd']

/-- **Invariants of degree five [GM, Proposition 8.1 (ii)]**: a homogeneous `M₂₃`-invariant of
degree `5` is a symmetric polynomial plus a multiple of `J₅`. -/
theorem exists_isSymmetric_sub_J5 {p : MvPolynomial (Fin 23) ℚ}
    (hp : MvPolynomial.IsHomogeneous p 5) (hinv : ∀ g ∈ M23, rename g p = p) :
    ∃ c : ℚ, MvPolynomial.IsSymmetric (p - C c * J5) := by
  classical
  set a := p.coeff (expo Sin)
  set b := p.coeff (expo Sout)
  refine ⟨a - b, ?_⟩
  set q := p - C (a - b) * J5 with hq
  have hJ : ∀ g ∈ M23, rename g J5 = J5 := fun g hg => (rename_J5_iff g).mpr hg
  have hqinv : ∀ g ∈ M23, rename g q = q := by
    intro g hg
    rw [hq, map_sub, map_mul, rename_C, hinv g hg, hJ g hg]
  have hJ5 : ∀ S : Finset (Fin 23), S.card = 5 →
      J5.coeff (expo S) = if InHeptad S then 1 else 0 := by
    intro S hS
    rw [J5, coeff_sumProd]
    by_cases h : InHeptad S
    · simp only [mem_fiveSet.mpr ⟨hS, h⟩, h, ite_true]
    · have hm : S ∉ fiveSet := fun hm => h (mem_fiveSet.mp hm).2
      simp only [hm, h, ite_false]
  have hfive : ∀ S : Finset (Fin 23), S.card = 5 → q.coeff (expo S) = b := by
    intro S hS
    rw [hq, coeff_sub, coeff_C_mul, hJ5 S hS]
    obtain ⟨g, hg, h | h⟩ := exists_to_rep hS
    · simp only [h.1, ite_true]
      rw [← coeff_image_eq hinv hg S, h.2]
      ring
    · simp only [h.1, ite_false]
      rw [← coeff_image_eq hinv hg S, h.2]
      ring
  have hzero : ∀ m : Fin 23 →₀ ℕ, Finsupp.degree m ≠ 5 → q.coeff m = 0 := by
    intro m hm
    rw [hq, coeff_sub, coeff_C_mul, MvPolynomial.IsHomogeneous.coeff_eq_zero hp hm, J5,
      coeff_sumProd_any]
    rw [Finset.sum_eq_zero (fun U hU => ?_), mul_zero, sub_zero]
    have hne : expo U ≠ m := by
      intro he
      apply hm
      rw [← he, degree_expo, (mem_fiveSet.mp hU).1]
    simp only [hne, ite_false]
  intro σ
  apply MvPolynomial.ext
  intro n
  set m := n.mapDomain ⇑(σ⁻¹) with hm
  have hn : n = m.mapDomain σ := by
    rw [hm, ← Finsupp.mapDomain_comp, show (⇑σ ∘ ⇑(σ⁻¹)) = id from funext fun i => by simp,
      Finsupp.mapDomain_id]
  rw [hn, coeff_rename_mapDomain σ σ.injective q m]
  by_cases hc : m.support.card ≤ 4
  · obtain ⟨g, hg, hag⟩ := exists_agree σ hc
    exact (coeff_eq_of_agree hqinv hg hag).symm
  · by_cases hd : Finsupp.degree m = 5
    · have hcard : m.support.card = 5 := by
        have := card_support_le_degree m
        omega
      have hsq : m = expo m.support := eq_expo_of_card (by rw [hd, hcard])
      rw [hsq, expo_mapDomain, hfive _ hcard,
        hfive _ (by rw [Finset.card_image_of_injective _ σ.injective, hcard])]
    · rw [hzero m hd, hzero _ (by rw [degree_mapDomain]; exact hd)]

end Mathieu
