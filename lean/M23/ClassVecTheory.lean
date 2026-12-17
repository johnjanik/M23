/-
Counting Nielsen classes by a search over `M₂₃`, for any two fixed entries.

Fix `y`, `z` in `M₂₃`.  For `h ∈ M₂₃` let `c = h z h⁻¹` and `tri h = ((y c)⁻¹, y, c)`.

* Every triple of `Ni(C₁, [y], [z])` is conjugate to some `tri h` (`exists_triV`).
* When `tri h₀` generates `M₂₃`, exactly `|C(y)| · |C(z)|` elements `h` give a triple conjugate
  to it: the products `a h₀ w` with `a ∈ C(y)`, `w ∈ C(z)`, distinct because the centralizer of
  `M₂₃` is trivial (`triV_fiber`).  Hence the number of `h` whose triple lies in the Nielsen
  class, and satisfies any property of classes, is `|C(y)| · |C(z)|` times the number of such
  classes (`ncard_search`).
* If the class `C₁` is determined by a cycle type of elements of order not dividing `253`, the
  triple of `h` lies in `Ni(C₁, [y], [z])` exactly when `y c` has that cycle type and `⟨y, c⟩` is
  transitive on the 23 points (`triV_mem_Ni_iff`, from `eq_M23_of_transitive`).
-/
import M23.ClassVectors
import M23.Normalizer
import M23.Tschirnhaus

namespace Mathieu

open M23.Kit Nielsen Nielsen.Triple

variable (y z : M23)

/-- The triple `((y c)⁻¹, y, c)` with `c = h z h⁻¹`. -/
def triV (h : M23) : Triple M23 := ⟨(y * (h * z * h⁻¹))⁻¹, y, h * z * h⁻¹⟩

theorem prod_triV (h : M23) : (triV y z h).prod = 1 := by
  show (y * (h * z * h⁻¹))⁻¹ * y * (h * z * h⁻¹) = 1
  group

variable {y z}

/-- Every triple of the Nielsen class is conjugate to the triple of some `h`. -/
theorem exists_triV {C₁ : ConjClasses M23} {t : Triple M23}
    (ht : t ∈ Ni C₁ (ConjClasses.mk y) (ConjClasses.mk z)) :
    ∃ h, cls (triV y z h) = cls t := by
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (ht.2.1 : ConjClasses.mk t.b = ConjClasses.mk y))
  have ht' := conj_mem_Ni u ht
  obtain ⟨v, hv⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (ht'.2.2.1.symm : ConjClasses.mk z = ConjClasses.mk (conj u t).c))
  have hb : (conj u t).b = y := hu
  have hp : (conj u t).a * (conj u t).b * (conj u t).c = 1 := ht'.2.2.2.1
  have e : triV y z v = conj u t := by
    refine Triple.ext ?_ hb.symm hv
    show (y * (v * z * v⁻¹))⁻¹ = (conj u t).a
    rw [hv, ← hb]
    exact (eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hp)).symm
  exact ⟨v, by rw [e, cls_conj]⟩

/-- An element of `M₂₃` commuting with two generators of `M₂₃` is the identity. -/
theorem eq_one_of_commute_generators {a b d : M23}
    (hgen : Subgroup.closure ({(a * b)⁻¹, a, b} : Set M23) = ⊤)
    (ha : d * a = a * d) (hb : d * b = b * d) : d = 1 := by
  have hall : ∀ x : M23, d * x = x * d := by
    intro x
    have hx : x ∈ Subgroup.closure ({(a * b)⁻¹, a, b} : Set M23) := by rw [hgen]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have hab : d * (a * b) = (a * b) * d := by
          rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
        calc d * (a * b)⁻¹ = (a * b)⁻¹ * ((a * b) * d) * (a * b)⁻¹ := by group
          _ = (a * b)⁻¹ * (d * (a * b)) * (a * b)⁻¹ := by rw [hab]
          _ = (a * b)⁻¹ * d := by group
      · exact ha
      · exact hb
    | one => simp
    | mul x w _ _ hx hw => rw [← mul_assoc, hx, mul_assoc, hw, mul_assoc]
    | inv x _ hx =>
      calc d * x⁻¹ = x⁻¹ * (x * d) * x⁻¹ := by group
        _ = x⁻¹ * (d * x) * x⁻¹ := by rw [hx]
        _ = x⁻¹ * d := by group
  have hc : (d : P23) ∈ Subgroup.centralizer (M23 : Set P23) := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact (congrArg Subtype.val (hall ⟨g, hg⟩)).symm
  rw [centralizer_M23, Subgroup.mem_bot] at hc
  exact Subtype.ext hc

/-- **The fibers**: when the triple of `h₀` generates, exactly `|C(y)| · |C(z)|` elements `h`
give a triple conjugate to it. -/
theorem triV_fiber {h₀ : M23}
    (hgen : Subgroup.closure ({(triV y z h₀).a, (triV y z h₀).b, (triV y z h₀).c} : Set M23) = ⊤) :
    {h : M23 | cls (triV y z h) = cls (triV y z h₀)}.ncard =
      Nat.card (Subgroup.centralizer ({y} : Set M23)) *
        Nat.card (Subgroup.centralizer ({z} : Set M23)) := by
  let ψ : Subgroup.centralizer ({y} : Set M23) × Subgroup.centralizer ({z} : Set M23) → M23 :=
    fun p => p.1 * h₀ * p.2
  have hset : {h : M23 | cls (triV y z h) = cls (triV y z h₀)} = Set.range ψ := by
    ext h
    constructor
    · intro e
      obtain ⟨g, hg⟩ := cls_eq_iff.mp e
      have hb : g * y * g⁻¹ = y := congrArg Triple.b hg
      have hc : g * (h * z * h⁻¹) * g⁻¹ = h₀ * z * h₀⁻¹ := congrArg Triple.c hg
      have hgy : g⁻¹ ∈ Subgroup.centralizer ({y} : Set M23) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        show g⁻¹ * y = y * g⁻¹
        calc g⁻¹ * y = g⁻¹ * (g * y * g⁻¹) := by rw [hb]
          _ = y * g⁻¹ := by group
      have hw : h₀⁻¹ * g * h ∈ Subgroup.centralizer ({z} : Set M23) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        show h₀⁻¹ * g * h * z = z * (h₀⁻¹ * g * h)
        calc h₀⁻¹ * g * h * z = h₀⁻¹ * (g * (h * z * h⁻¹) * g⁻¹) * (g * h) := by group
          _ = h₀⁻¹ * (h₀ * z * h₀⁻¹) * (g * h) := by rw [hc]
          _ = z * (h₀⁻¹ * g * h) := by group
      exact ⟨(⟨g⁻¹, hgy⟩, ⟨h₀⁻¹ * g * h, hw⟩), show g⁻¹ * h₀ * (h₀⁻¹ * g * h) = h by group⟩
    · rintro ⟨⟨⟨a, ha⟩, ⟨w, hw⟩⟩, rfl⟩
      rw [Subgroup.mem_centralizer_singleton_iff] at ha hw
      replace ha : a * y = y * a := ha.eq
      replace hw : w * z = z * w := hw.eq
      refine cls_eq_iff.mpr ⟨a⁻¹, Triple.ext ?_ ?_ ?_⟩
      · show a⁻¹ * (y * (a * h₀ * w * z * (a * h₀ * w)⁻¹))⁻¹ * a⁻¹⁻¹ = (y * (h₀ * z * h₀⁻¹))⁻¹
        have hwz : w * z * w⁻¹ = z := by rw [hw]; group
        have hay : a⁻¹ * y * a = y := by
          calc a⁻¹ * y * a = a⁻¹ * (y * a) := by group
            _ = a⁻¹ * (a * y) := by rw [ha]
            _ = y := by group
        calc a⁻¹ * (y * (a * h₀ * w * z * (a * h₀ * w)⁻¹))⁻¹ * a⁻¹⁻¹
            = ((a⁻¹ * y * a) * (h₀ * (w * z * w⁻¹) * h₀⁻¹))⁻¹ := by group
          _ = (y * (h₀ * z * h₀⁻¹))⁻¹ := by rw [hwz, hay]
      · show a⁻¹ * y * a⁻¹⁻¹ = y
        calc a⁻¹ * y * a⁻¹⁻¹ = a⁻¹ * (y * a) := by group
          _ = a⁻¹ * (a * y) := by rw [ha]
          _ = y := by group
      · show a⁻¹ * (a * h₀ * w * z * (a * h₀ * w)⁻¹) * a⁻¹⁻¹ = h₀ * z * h₀⁻¹
        have hwz : w * z * w⁻¹ = z := by rw [hw]; group
        calc a⁻¹ * (a * h₀ * w * z * (a * h₀ * w)⁻¹) * a⁻¹⁻¹ = h₀ * (w * z * w⁻¹) * h₀⁻¹ := by
              group
          _ = h₀ * z * h₀⁻¹ := by rw [hwz]
  have hinj : Function.Injective ψ := by
    rintro ⟨⟨a, ha⟩, ⟨w, hw⟩⟩ ⟨⟨a', ha'⟩, ⟨w', hw'⟩⟩ e
    have e' : a * h₀ * w = a' * h₀ * w' := e
    rw [Subgroup.mem_centralizer_singleton_iff] at ha ha' hw hw'
    replace ha : a * y = y * a := ha.eq
    replace ha' : a' * y = y * a' := ha'.eq
    replace hw : w * z = z * w := hw.eq
    replace hw' : w' * z = z * w' := hw'.eq
    -- `d = a'⁻¹ a` commutes with `y` and with `c₀ = h₀ z h₀⁻¹`
    have hd : a'⁻¹ * a = h₀ * (w' * w⁻¹) * h₀⁻¹ := by
      calc a'⁻¹ * a = a'⁻¹ * (a * h₀ * w) * w⁻¹ * h₀⁻¹ := by group
        _ = a'⁻¹ * (a' * h₀ * w') * w⁻¹ * h₀⁻¹ := by rw [e']
        _ = h₀ * (w' * w⁻¹) * h₀⁻¹ := by group
    have hdy : (a'⁻¹ * a) * y = y * (a'⁻¹ * a) := by
      have h1 : a'⁻¹ * y = y * a'⁻¹ := by
        calc a'⁻¹ * y = a'⁻¹ * (y * a') * a'⁻¹ := by group
          _ = a'⁻¹ * (a' * y) * a'⁻¹ := by rw [ha']
          _ = y * a'⁻¹ := by group
      calc (a'⁻¹ * a) * y = a'⁻¹ * (a * y) := by group
        _ = a'⁻¹ * (y * a) := by rw [ha]
        _ = (a'⁻¹ * y) * a := by group
        _ = (y * a'⁻¹) * a := by rw [h1]
        _ = y * (a'⁻¹ * a) := by group
    have hwz : (w' * w⁻¹) * z = z * (w' * w⁻¹) := by
      have h1 : w⁻¹ * z = z * w⁻¹ := by
        calc w⁻¹ * z = w⁻¹ * (z * w) * w⁻¹ := by group
          _ = w⁻¹ * (w * z) * w⁻¹ := by rw [hw]
          _ = z * w⁻¹ := by group
      calc (w' * w⁻¹) * z = w' * (w⁻¹ * z) := by group
        _ = w' * (z * w⁻¹) := by rw [h1]
        _ = (w' * z) * w⁻¹ := by group
        _ = (z * w') * w⁻¹ := by rw [hw']
        _ = z * (w' * w⁻¹) := by group
    have hdc : (a'⁻¹ * a) * (h₀ * z * h₀⁻¹) = (h₀ * z * h₀⁻¹) * (a'⁻¹ * a) := by
      rw [hd]
      calc h₀ * (w' * w⁻¹) * h₀⁻¹ * (h₀ * z * h₀⁻¹) = h₀ * ((w' * w⁻¹) * z) * h₀⁻¹ := by group
        _ = h₀ * (z * (w' * w⁻¹)) * h₀⁻¹ := by rw [hwz]
        _ = h₀ * z * h₀⁻¹ * (h₀ * (w' * w⁻¹) * h₀⁻¹) := by group
    have h1 := eq_one_of_commute_generators hgen hdy hdc
    have haa : a' = a := by
      have := inv_mul_eq_one.mp h1
      exact this
    subst haa
    have hww : w = w' := mul_left_cancel e'
    subst hww
    rfl
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_prod]

/-- **The count**: the elements `h` whose triple lies in the Nielsen class and has the property
`P` of classes are `|C(y)| · |C(z)|` times the classes of the Nielsen class with `P`. -/
theorem ncard_search (C₁ : ConjClasses M23) (P : Cls M23 → Prop) :
    {h : M23 | triV y z h ∈ Ni C₁ (ConjClasses.mk y) (ConjClasses.mk z) ∧ P (cls (triV y z h))}.ncard =
      Nat.card (Subgroup.centralizer ({y} : Set M23)) *
        Nat.card (Subgroup.centralizer ({z} : Set M23)) *
          {x | x ∈ NiIn C₁ (ConjClasses.mk y) (ConjClasses.mk z) ∧ P x}.ncard := by
  refine ncard_eq_mul_of_fibers (fun h : M23 => cls (triV y z h))
    {h : M23 | triV y z h ∈ Ni C₁ (ConjClasses.mk y) (ConjClasses.mk z) ∧ P (cls (triV y z h))}
    {x | x ∈ NiIn C₁ (ConjClasses.mk y) (ConjClasses.mk z) ∧ P x}
    (fun h hh => ⟨⟨triV y z h, hh.1, rfl⟩, hh.2⟩) _ ?_
  rintro x ⟨⟨t, ht, rfl⟩, hP⟩
  obtain ⟨h₀, e⟩ := exists_triV ht
  have h0 : triV y z h₀ ∈ Ni C₁ (ConjClasses.mk y) (ConjClasses.mk z) :=
    cls_mem_NiIn.mp (by rw [e]; exact ⟨t, ht, rfl⟩)
  rw [← triV_fiber h0.2.2.2.2, ← e]
  congr 1
  ext h
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, e'⟩
    exact e'
  · intro e'
    refine ⟨⟨cls_mem_NiIn.mp (by rw [e']; exact ⟨_, h0, rfl⟩), ?_⟩, e'⟩
    rw [e', e]
    exact hP

/-- **Membership by cycle type and transitivity.**  If the class `C₁` consists of the elements
of `M₂₃` of cycle type `T`, and no permutation of cycle type `T` has order dividing `253`, the
triple of `h` lies in `Ni(C₁, [y], [z])` exactly when `y c` has cycle type `T` and `⟨y, c⟩` is
transitive. -/
theorem triV_mem_Ni_iff {C₁ : ConjClasses M23} {T : Multiset ℕ}
    (hC : ∀ a : M23, ConjClasses.mk a = C₁ ↔ (a : P23).cycleType = T)
    (hT : ∀ x : P23, x.cycleType = T → x ^ 253 ≠ 1) (h : M23) :
    triV y z h ∈ Ni C₁ (ConjClasses.mk y) (ConjClasses.mk z) ↔
      ((y : P23) * (h * z * h⁻¹ : M23)).cycleType = T ∧
        ∀ j : Fin 23, ∃ g ∈ Subgroup.closure ({(y : P23), ((h * z * h⁻¹ : M23) : P23)} : Set P23),
          g 0 = j := by
  set c : M23 := h * z * h⁻¹
  have hcyc : (((y * c)⁻¹ : M23) : P23).cycleType = ((y : P23) * c).cycleType := by
    show ((y : P23) * c)⁻¹.cycleType = _
    exact Equiv.Perm.cycleType_inv _
  -- the subgroup generated by the entries, in `Sym(23)`
  have hsub : Subgroup.closure ({(((y * c)⁻¹ : M23) : P23), (y : P23), (c : P23)} : Set P23) =
      Subgroup.closure ({(y : P23), (c : P23)} : Set P23) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  have hle : Subgroup.closure ({(y : P23), (c : P23)} : Set P23) ≤ M23 := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [y.2, c.2]
  constructor
  · rintro ⟨h1, -, -, -, h5⟩
    refine ⟨by rw [← hcyc]; exact (hC _).mp h1, fun j => ?_⟩
    obtain ⟨g, hg, hgj⟩ := exists_mem_M23_apply_zero j
    refine ⟨g, ?_, hgj⟩
    rw [← hsub]
    have h5' : Subgroup.closure ({(y * c)⁻¹, y, c} : Set M23) = ⊤ := h5
    have hg' : (⟨g, hg⟩ : M23) ∈ Subgroup.closure ({(y * c)⁻¹, y, c} : Set M23) := by
      rw [h5']; trivial
    have := Subgroup.mem_map_of_mem M23.subtype hg'
    rw [MonoidHom.map_closure] at this
    simpa [Set.image_insert_eq, Set.image_singleton] using this
  · rintro ⟨h1, h2⟩
    have ha : ConjClasses.mk ((y * c)⁻¹ : M23) = C₁ := (hC _).mpr (by rw [hcyc]; exact h1)
    refine ⟨ha, rfl, Nielsen.mk_conj h z, prod_triV y z h, ?_⟩
    apply closure_eq_top_of
    show M23 ≤ Subgroup.closure {(((y * c)⁻¹ : M23) : P23), (y : P23), (c : P23)}
    rw [hsub]
    have hx : (((y * c)⁻¹ : M23) : P23) ∈ Subgroup.closure ({(y : P23), (c : P23)} : Set P23) := by
      rw [← hsub]; exact Subgroup.subset_closure (by simp)
    exact (eq_M23_of_transitive hle h2 hx (hT _ (by rw [hcyc]; exact h1))).ge

end Mathieu
