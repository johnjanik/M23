/-
Nielsen classes of triples and the braid moves on them.

Everything here is for an arbitrary group `G`; no computation is involved.

* `Ni C₁ C₂ C₃` is the set of generating triples `(a, b, c)` with `a * b * c = 1`,
  `a ∈ C₁`, `b ∈ C₂`, `c ∈ C₃`; `NiIn C₁ C₂ C₃` is its image in the set `Cls G` of
  triples up to simultaneous conjugation (the inner Nielsen class).
* `Q₁`, `Q₂` are the braid moves of [Janik26, Section 4], and `q₁`, `q₂` the maps they
  induce on `Cls G`.  A braid orbit is a class of the equivalence relation they generate.
* For three branch points the squares `Q₁²`, `Q₂²` are simultaneous conjugations
  (`Q₁_Q₁`, `Q₂_Q₂`).  Hence `q₁`, `q₂` are involutions on classes of product one, every
  braid orbit is `{x, q₁ x, q₂ x, q₁ q₂ x, q₂ q₁ x, q₁ q₂ q₁ x}` (`braidOrbit_eq`), and
  when the three conjugacy classes are distinct an orbit contains exactly one class of
  each of the six orderings (`braidOrbit_inter`, `ncard_braidOrbit`).  This is the general
  form of [Janik26, Proposition 4.1].
* `mirror` is the tuple of the complex conjugate cover ([Janik26, Lemma 4.2]) and `kappa`
  is the member of its braid orbit in the original ordering (`Q₁_Q₂_mirror`).
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace Nielsen

variable {G : Type*} [Group G]

/-- A triple of group elements. -/
@[ext] structure Triple (G : Type*) where
  a : G
  b : G
  c : G

namespace Triple

/-- The product of the three entries. -/
def prod (t : Triple G) : G := t.a * t.b * t.c

/-- Simultaneous conjugation. -/
def conj (h : G) (t : Triple G) : Triple G := ⟨h * t.a * h⁻¹, h * t.b * h⁻¹, h * t.c * h⁻¹⟩

/-- The braid move `Q₁ (a, b, c) = (a b a⁻¹, a, c)`. -/
def Q₁ (t : Triple G) : Triple G := ⟨t.a * t.b * t.a⁻¹, t.a, t.c⟩

/-- The braid move `Q₂ (a, b, c) = (a, b c b⁻¹, b)`. -/
def Q₂ (t : Triple G) : Triple G := ⟨t.a, t.b * t.c * t.b⁻¹, t.b⟩

/-- The tuple of the complex conjugate cover: `(c⁻¹, b⁻¹, a⁻¹)`. -/
def mirror (t : Triple G) : Triple G := ⟨t.c⁻¹, t.b⁻¹, t.a⁻¹⟩

/-- The same tuple moved back to the original ordering: `(a⁻¹, c⁻¹, b⁻¹)`. -/
def kappa (t : Triple G) : Triple G := ⟨t.a⁻¹, t.c⁻¹, t.b⁻¹⟩

@[simp] theorem conj_one (t : Triple G) : conj 1 t = t := by
  ext <;> simp [conj]

theorem conj_conj (h k : G) (t : Triple G) : conj h (conj k t) = conj (h * k) t := by
  ext <;> simp [conj, mul_assoc]

theorem prod_conj (h : G) (t : Triple G) : (conj h t).prod = h * t.prod * h⁻¹ := by
  simp [prod, conj, mul_assoc]

theorem prod_conj_eq_one {h : G} {t : Triple G} : (conj h t).prod = 1 ↔ t.prod = 1 := by
  rw [prod_conj]
  constructor
  · intro H
    have := congrArg (fun x => h⁻¹ * x * h) H
    simpa [mul_assoc] using this
  · intro H
    simp [H]

theorem prod_Q₁ (t : Triple G) : (Q₁ t).prod = t.prod := by
  simp [prod, Q₁, mul_assoc]

theorem prod_Q₂ (t : Triple G) : (Q₂ t).prod = t.prod := by
  simp [prod, Q₂, mul_assoc]

theorem Q₁_conj (h : G) (t : Triple G) : Q₁ (conj h t) = conj h (Q₁ t) := by
  ext <;> simp [Q₁, conj, mul_assoc]

theorem Q₂_conj (h : G) (t : Triple G) : Q₂ (conj h t) = conj h (Q₂ t) := by
  ext <;> simp [Q₂, conj, mul_assoc]

theorem kappa_conj (h : G) (t : Triple G) : kappa (conj h t) = conj h (kappa t) := by
  ext <;> simp [kappa, conj, mul_assoc]

@[simp] theorem kappa_kappa (t : Triple G) : kappa (kappa t) = t := by
  ext <;> simp [kappa]

theorem prod_kappa {t : Triple G} (h : t.prod = 1) : (kappa t).prod = 1 := by
  have h1 : t.b * t.c * t.a = 1 := by
    have : t.a⁻¹ * (t.a * t.b * t.c) * t.a = 1 := by
      rw [show t.a * t.b * t.c = 1 from h]; simp
    simpa [mul_assoc] using this
  have : (t.b * t.c * t.a)⁻¹ = 1 := by rw [h1, inv_one]
  simpa [prod, kappa, mul_assoc] using this

/-- The braid relation. -/
theorem braid (t : Triple G) : Q₁ (Q₂ (Q₁ t)) = Q₂ (Q₁ (Q₂ t)) := by
  ext <;> simp [Q₁, Q₂, mul_assoc]

/-- For three branch points the square of `Q₁` is a simultaneous conjugation. -/
theorem Q₁_Q₁ {t : Triple G} (h : t.prod = 1) : Q₁ (Q₁ t) = conj (t.a * t.b) t := by
  have hc : t.c = (t.a * t.b)⁻¹ := eq_inv_of_mul_eq_one_right h
  ext
  · simp [Q₁, conj, mul_assoc]
  · simp [Q₁, conj, mul_assoc]
  · simp only [Q₁, conj]
    rw [hc]
    simp

/-- For three branch points the square of `Q₂` is a simultaneous conjugation. -/
theorem Q₂_Q₂ {t : Triple G} (h : t.prod = 1) : Q₂ (Q₂ t) = conj (t.b * t.c) t := by
  have ha : t.a = (t.b * t.c)⁻¹ := by
    have : t.a * (t.b * t.c) = 1 := by rw [← mul_assoc]; exact h
    exact eq_inv_of_mul_eq_one_left this
  ext
  · simp only [Q₂, conj]
    rw [ha]
    simp
  · simp [Q₂, conj, mul_assoc]
  · simp [Q₂, conj, mul_assoc]

/-- For three branch points `Q₁ Q₂` rotates the triple. -/
theorem Q₁_Q₂ {t : Triple G} (h : t.prod = 1) : Q₁ (Q₂ t) = ⟨t.c, t.a, t.b⟩ := by
  have hc : t.c = (t.a * t.b)⁻¹ := eq_inv_of_mul_eq_one_right h
  ext
  · simp only [Q₁, Q₂]
    rw [hc]
    simp
  · rfl
  · rfl

/-- [Janik26, Lemma 4.2], the combinatorial step: the braid move `Q₁ Q₂` carries the tuple
of the conjugate cover to the original ordering. -/
theorem Q₁_Q₂_mirror {t : Triple G} (h : t.prod = 1) : Q₁ (Q₂ (mirror t)) = kappa t := by
  have h1 : (mirror t).prod = 1 := by
    have : (t.a * t.b * t.c)⁻¹ = 1 := by rw [show t.a * t.b * t.c = 1 from h, inv_one]
    simpa [prod, mirror, mul_assoc] using this
  rw [Q₁_Q₂ h1]
  rfl

end Triple

open Triple

/-! ### Classes of triples -/

/-- Two triples are equivalent when they are simultaneously conjugate. -/
def inner (G : Type*) [Group G] : Setoid (Triple G) where
  r t t' := ∃ h : G, conj h t = t'
  iseqv :=
    { refl := fun t => ⟨1, conj_one t⟩
      symm := by
        rintro t t' ⟨h, rfl⟩
        exact ⟨h⁻¹, by rw [conj_conj]; simp⟩
      trans := by
        rintro t t' t'' ⟨h, rfl⟩ ⟨k, rfl⟩
        exact ⟨k * h, by rw [conj_conj]⟩ }

/-- Triples up to simultaneous conjugation. -/
abbrev Cls (G : Type*) [Group G] := Quotient (inner G)

/-- The class of a triple. -/
abbrev cls (t : Triple G) : Cls G := Quotient.mk (inner G) t

theorem cls_eq_iff {t t' : Triple G} : cls t = cls t' ↔ ∃ h : G, conj h t = t' :=
  Quotient.eq

theorem cls_conj (h : G) (t : Triple G) : cls (conj h t) = cls t :=
  (cls_eq_iff.mpr ⟨h, rfl⟩).symm

/-- The map induced by `Q₁` on classes. -/
def q₁ : Cls G → Cls G :=
  Quotient.map Q₁ (by rintro t t' ⟨h, rfl⟩; exact ⟨h, (Q₁_conj h t).symm⟩)

/-- The map induced by `Q₂` on classes. -/
def q₂ : Cls G → Cls G :=
  Quotient.map Q₂ (by rintro t t' ⟨h, rfl⟩; exact ⟨h, (Q₂_conj h t).symm⟩)

/-- The map induced by `kappa` on classes. -/
def kappaCls : Cls G → Cls G :=
  Quotient.map kappa (by rintro t t' ⟨h, rfl⟩; exact ⟨h, (kappa_conj h t).symm⟩)

@[simp] theorem q₁_cls (t : Triple G) : q₁ (cls t) = cls (Q₁ t) := rfl
@[simp] theorem q₂_cls (t : Triple G) : q₂ (cls t) = cls (Q₂ t) := rfl
@[simp] theorem kappaCls_cls (t : Triple G) : kappaCls (cls t) = cls (kappa t) := rfl

theorem kappaCls_kappaCls (x : Cls G) : kappaCls (kappaCls x) = x := by
  induction x using Quotient.inductionOn with
  | h t => simp

/-- A class of triples with product one. -/
def ProdOne : Cls G → Prop :=
  Quotient.lift (fun t : Triple G => t.prod = 1) (by
    rintro t t' ⟨h, rfl⟩
    exact propext prod_conj_eq_one.symm)

@[simp] theorem prodOne_cls (t : Triple G) : ProdOne (cls t) ↔ t.prod = 1 := Iff.rfl

theorem prodOne_q₁ (x : Cls G) : ProdOne (q₁ x) ↔ ProdOne x := by
  induction x using Quotient.inductionOn with
  | h t => simp [prod_Q₁]

theorem prodOne_q₂ (x : Cls G) : ProdOne (q₂ x) ↔ ProdOne x := by
  induction x using Quotient.inductionOn with
  | h t => simp [prod_Q₂]

theorem q₁_q₁ {x : Cls G} (hx : ProdOne x) : q₁ (q₁ x) = x := by
  induction x using Quotient.inductionOn with
  | h t =>
    rw [prodOne_cls] at hx
    rw [q₁_cls, q₁_cls, Q₁_Q₁ hx, cls_conj]

theorem q₂_q₂ {x : Cls G} (hx : ProdOne x) : q₂ (q₂ x) = x := by
  induction x using Quotient.inductionOn with
  | h t =>
    rw [prodOne_cls] at hx
    rw [q₂_cls, q₂_cls, Q₂_Q₂ hx, cls_conj]

theorem q_braid (x : Cls G) : q₁ (q₂ (q₁ x)) = q₂ (q₁ (q₂ x)) := by
  induction x using Quotient.inductionOn with
  | h t => simp [braid]

/-! ### Braid orbits -/

/-- One braid move. -/
def Step (x y : Cls G) : Prop := y = q₁ x ∨ y = q₂ x

/-- The braid orbit of a class: its class under the equivalence relation generated by the
braid moves. -/
def braidOrbit (x : Cls G) : Set (Cls G) := {y | Relation.EqvGen Step x y}

/-- The six classes obtained from `x` by braid words. -/
def six (x : Cls G) : Set (Cls G) :=
  {x, q₁ x, q₂ x, q₁ (q₂ x), q₂ (q₁ x), q₁ (q₂ (q₁ x))}

theorem prodOne_of_mem_six {x y : Cls G} (hx : ProdOne x) (hy : y ∈ six x) : ProdOne y := by
  simp only [six, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact hx
      | (simp only [prodOne_q₁, prodOne_q₂]; exact hx)

theorem q₁_mem_six {x y : Cls G} (hx : ProdOne x) (hy : y ∈ six x) : q₁ y ∈ six x := by
  simp only [six, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (q₁_q₁ hx)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (q₁_q₁ ((prodOne_q₂ _).mpr hx))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (q₁_q₁ ((prodOne_q₂ _).mpr ((prodOne_q₁ _).mpr hx)))))))

theorem q₂_mem_six {x y : Cls G} (hx : ProdOne x) (hy : y ∈ six x) : q₂ y ∈ six x := by
  simp only [six, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (q₂_q₂ hx)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (q_braid _).symm))))
  · exact Or.inr (Or.inl (q₂_q₂ ((prodOne_q₁ _).mpr hx)))
  · rw [q_braid, q₂_q₂ ((prodOne_q₁ _).mpr ((prodOne_q₂ _).mpr hx))]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem six_subset_braidOrbit (x : Cls G) : six x ⊆ braidOrbit x := by
  have s1 : ∀ y : Cls G, Relation.EqvGen Step y (q₁ y) :=
    fun y => Relation.EqvGen.rel y (q₁ y) (Or.inl rfl)
  have s2 : ∀ y : Cls G, Relation.EqvGen Step y (q₂ y) :=
    fun y => Relation.EqvGen.rel y (q₂ y) (Or.inr rfl)
  intro y hy
  simp only [six, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact s1 _
  · exact s2 _
  · exact (s2 _).trans _ _ _ (s1 _)
  · exact (s1 _).trans _ _ _ (s2 _)
  · exact ((s1 _).trans _ _ _ (s2 _)).trans _ _ _ (s1 _)

/-- The braid orbit of a class with product one consists of at most six classes. -/
theorem braidOrbit_eq {x : Cls G} (hx : ProdOne x) : braidOrbit x = six x := by
  apply Set.Subset.antisymm _ (six_subset_braidOrbit x)
  have key : ∀ y z, Relation.EqvGen Step y z → (y ∈ six x ↔ z ∈ six x) := by
    intro y z h
    induction h with
    | rel y z h =>
      rcases h with rfl | rfl
      · refine ⟨q₁_mem_six hx, fun hz => ?_⟩
        have hy : ProdOne y := (prodOne_q₁ y).mp (prodOne_of_mem_six hx hz)
        rw [← q₁_q₁ hy]
        exact q₁_mem_six hx hz
      · refine ⟨q₂_mem_six hx, fun hz => ?_⟩
        have hy : ProdOne y := (prodOne_q₂ y).mp (prodOne_of_mem_six hx hz)
        rw [← q₂_q₂ hy]
        exact q₂_mem_six hx hz
    | refl y => exact Iff.rfl
    | symm y z _ ih => exact ih.symm
    | trans y z w _ _ ih1 ih2 => exact ih1.trans ih2
  intro y hy
  exact (key x y hy).mp (by simp [six])

/-! ### Nielsen classes -/

/-- The Nielsen class of three conjugacy classes: generating triples with product one and
entries in the given classes, in order. -/
def Ni (C₁ C₂ C₃ : ConjClasses G) : Set (Triple G) :=
  {t | ConjClasses.mk t.a = C₁ ∧ ConjClasses.mk t.b = C₂ ∧ ConjClasses.mk t.c = C₃ ∧
    t.prod = 1 ∧ Subgroup.closure {t.a, t.b, t.c} = ⊤}

/-- The inner Nielsen class: the Nielsen class up to simultaneous conjugation. -/
def NiIn (C₁ C₂ C₃ : ConjClasses G) : Set (Cls G) := cls '' Ni C₁ C₂ C₃

theorem mk_conj (h x : G) : ConjClasses.mk (h * x * h⁻¹) = ConjClasses.mk x :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h⁻¹, by group⟩)

theorem closure_conj (h : G) (t : Triple G) (ht : Subgroup.closure {t.a, t.b, t.c} = ⊤) :
    Subgroup.closure {(conj h t).a, (conj h t).b, (conj h t).c} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : h⁻¹ * x * h ∈ Subgroup.closure {t.a, t.b, t.c} := by rw [ht]; trivial
  have key : ∀ y ∈ Subgroup.closure {t.a, t.b, t.c},
      h * y * h⁻¹ ∈ Subgroup.closure {(conj h t).a, (conj h t).b, (conj h t).c} := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [conj]
    | one => simp
    | mul y z _ _ hy hz =>
      have := Subgroup.mul_mem _ hy hz
      simpa [mul_assoc] using this
    | inv y _ hy =>
      have := Subgroup.inv_mem _ hy
      simpa [mul_assoc] using this
  have := key _ hx
  simpa [mul_assoc] using this

theorem conj_mem_Ni {C₁ C₂ C₃ : ConjClasses G} (h : G) {t : Triple G} (ht : t ∈ Ni C₁ C₂ C₃) :
    conj h t ∈ Ni C₁ C₂ C₃ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  refine ⟨?_, ?_, ?_, prod_conj_eq_one.mpr h4, closure_conj h t h5⟩
  · rw [← h1]; exact mk_conj h t.a
  · rw [← h2]; exact mk_conj h t.b
  · rw [← h3]; exact mk_conj h t.c

theorem cls_mem_NiIn {C₁ C₂ C₃ : ConjClasses G} {t : Triple G} :
    cls t ∈ NiIn C₁ C₂ C₃ ↔ t ∈ Ni C₁ C₂ C₃ := by
  constructor
  · rintro ⟨t', ht', h⟩
    obtain ⟨k, rfl⟩ := cls_eq_iff.mp h
    exact conj_mem_Ni k ht'
  · exact fun ht => ⟨t, ht, rfl⟩

theorem prodOne_of_mem_NiIn {C₁ C₂ C₃ : ConjClasses G} {x : Cls G} (hx : x ∈ NiIn C₁ C₂ C₃) :
    ProdOne x := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact ht.2.2.2.1

theorem Q₁_mem_Ni {C₁ C₂ C₃ : ConjClasses G} {t : Triple G} (ht : t ∈ Ni C₁ C₂ C₃) :
    Q₁ t ∈ Ni C₂ C₁ C₃ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  refine ⟨?_, h1, h3, by rw [prod_Q₁]; exact h4, ?_⟩
  · rw [← h2]; exact mk_conj t.a t.b
  · rw [eq_top_iff, ← h5, Subgroup.closure_le]
    have ha : t.a ∈ Subgroup.closure {(Q₁ t).a, (Q₁ t).b, (Q₁ t).c} :=
      Subgroup.subset_closure (by simp [Q₁])
    have hb : t.a * t.b * t.a⁻¹ ∈ Subgroup.closure {(Q₁ t).a, (Q₁ t).b, (Q₁ t).c} :=
      Subgroup.subset_closure (by simp [Q₁])
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hb) ha
      simpa [mul_assoc] using this
    · exact Subgroup.subset_closure (by simp [Q₁])

theorem Q₂_mem_Ni {C₁ C₂ C₃ : ConjClasses G} {t : Triple G} (ht : t ∈ Ni C₁ C₂ C₃) :
    Q₂ t ∈ Ni C₁ C₃ C₂ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  refine ⟨h1, ?_, h2, by rw [prod_Q₂]; exact h4, ?_⟩
  · rw [← h3]; exact mk_conj t.b t.c
  · rw [eq_top_iff, ← h5, Subgroup.closure_le]
    have hb : t.b ∈ Subgroup.closure {(Q₂ t).a, (Q₂ t).b, (Q₂ t).c} :=
      Subgroup.subset_closure (by simp [Q₂])
    have hc : t.b * t.c * t.b⁻¹ ∈ Subgroup.closure {(Q₂ t).a, (Q₂ t).b, (Q₂ t).c} :=
      Subgroup.subset_closure (by simp [Q₂])
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Subgroup.subset_closure (by simp [Q₂])
    · exact hb
    · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) hc) hb
      simpa [mul_assoc] using this

theorem q₁_mem_NiIn {C₁ C₂ C₃ : ConjClasses G} {x : Cls G} (hx : x ∈ NiIn C₁ C₂ C₃) :
    q₁ x ∈ NiIn C₂ C₁ C₃ := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨Q₁ t, Q₁_mem_Ni ht, rfl⟩

theorem q₂_mem_NiIn {C₁ C₂ C₃ : ConjClasses G} {x : Cls G} (hx : x ∈ NiIn C₁ C₂ C₃) :
    q₂ x ∈ NiIn C₁ C₃ C₂ := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨Q₂ t, Q₂_mem_Ni ht, rfl⟩

/-- The conjugacy classes of the entries of a class of triples are determined by the
inner Nielsen class it lies in. -/
theorem classes_unique {C₁ C₂ C₃ D₁ D₂ D₃ : ConjClasses G} {x : Cls G}
    (hC : x ∈ NiIn C₁ C₂ C₃) (hD : x ∈ NiIn D₁ D₂ D₃) : C₁ = D₁ ∧ C₂ = D₂ ∧ C₃ = D₃ := by
  obtain ⟨t, ht, rfl⟩ := hC
  have ht' := cls_mem_NiIn.mp hD
  exact ⟨ht.1.symm.trans ht'.1, ht.2.1.symm.trans ht'.2.1, ht.2.2.1.symm.trans ht'.2.2.1⟩

/-- **Three branch points, distinct classes.**  A braid orbit meets the inner Nielsen
class of a given ordering in exactly one class.  This is the general form of
[Janik26, Proposition 4.1]. -/
theorem braidOrbit_inter {C₁ C₂ C₃ : ConjClasses G} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃)
    (h23 : C₂ ≠ C₃) {x : Cls G} (hx : x ∈ NiIn C₁ C₂ C₃) :
    braidOrbit x ∩ NiIn C₁ C₂ C₃ = {x} := by
  rw [braidOrbit_eq (prodOne_of_mem_NiIn hx)]
  ext y
  simp only [Set.mem_inter_iff, six, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy | hy | hy | hy | hy | hy, hy'⟩
    · exact hy
    · rw [hy] at hy'
      exact absurd (classes_unique (q₁_mem_NiIn hx) hy').1.symm h12
    · rw [hy] at hy'
      exact absurd (classes_unique (q₂_mem_NiIn hx) hy').2.1.symm h23
    · rw [hy] at hy'
      exact absurd (classes_unique (q₁_mem_NiIn (q₂_mem_NiIn hx)) hy').1.symm h13
    · rw [hy] at hy'
      exact absurd (classes_unique (q₂_mem_NiIn (q₁_mem_NiIn hx)) hy').1.symm h12
    · rw [hy] at hy'
      exact absurd (classes_unique (q₁_mem_NiIn (q₂_mem_NiIn (q₁_mem_NiIn hx))) hy').1.symm h13
  · rintro rfl
    exact ⟨Or.inl rfl, hx⟩

/-- **Three branch points, distinct classes.**  Every braid orbit has exactly six
elements, one for each ordering of the three classes. -/
theorem ncard_braidOrbit {C₁ C₂ C₃ : ConjClasses G} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃)
    (h23 : C₂ ≠ C₃) {x : Cls G} (hx : x ∈ NiIn C₁ C₂ C₃) : (braidOrbit x).ncard = 6 := by
  rw [braidOrbit_eq (prodOne_of_mem_NiIn hx), six]
  have m0 := hx
  have m1 := q₁_mem_NiIn hx
  have m2 := q₂_mem_NiIn hx
  have m3 := q₁_mem_NiIn m2
  have m4 := q₂_mem_NiIn m1
  have m5 := q₁_mem_NiIn m4
  have ne : ∀ {D₁ D₂ D₃ E₁ E₂ E₃ : ConjClasses G} {y z : Cls G}, y ∈ NiIn D₁ D₂ D₃ →
      z ∈ NiIn E₁ E₂ E₃ → (D₁ ≠ E₁ ∨ D₂ ≠ E₂ ∨ D₃ ≠ E₃) → y ≠ z := by
    intro D₁ D₂ D₃ E₁ E₂ E₃ y z hy hz hne heq
    subst heq
    obtain ⟨e1, e2, e3⟩ := classes_unique hy hz
    rcases hne with h | h | h
    · exact h e1
    · exact h e2
    · exact h e3
  have d01 := ne m0 m1 (Or.inl h12)
  have d02 := ne m0 m2 (Or.inr (Or.inl h23))
  have d03 := ne m0 m3 (Or.inl h13)
  have d04 := ne m0 m4 (Or.inl h12)
  have d05 := ne m0 m5 (Or.inl h13)
  have d12 := ne m1 m2 (Or.inl h12.symm)
  have d13 := ne m1 m3 (Or.inl h23)
  have d14 := ne m1 m4 (Or.inr (Or.inl h13))
  have d15 := ne m1 m5 (Or.inl h23)
  have d23 := ne m2 m3 (Or.inl h13)
  have d24 := ne m2 m4 (Or.inl h12)
  have d25 := ne m2 m5 (Or.inl h13)
  have d34 := ne m3 m4 (Or.inl h23.symm)
  have d35 := ne m3 m5 (Or.inr (Or.inl h12))
  have d45 := ne m4 m5 (Or.inl h23)
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simpa using d45
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨d34, d35⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨d23, d24, d25⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨d12, d13, d14, d15⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨d01, d02, d03, d04, d05⟩

/-! ### Orbits and orderings -/

theorem mem_braidOrbit_self (x : Cls G) : x ∈ braidOrbit x := Relation.EqvGen.refl x

theorem braidOrbit_eq_of_mem {x y : Cls G} (h : y ∈ braidOrbit x) :
    braidOrbit y = braidOrbit x := by
  ext z
  exact ⟨fun hz => Relation.EqvGen.trans _ _ _ h hz,
    fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hz⟩

theorem braidOrbit_q₁ (x : Cls G) : braidOrbit (q₁ x) = braidOrbit x :=
  braidOrbit_eq_of_mem (Relation.EqvGen.rel x (q₁ x) (Or.inl rfl))

theorem braidOrbit_q₂ (x : Cls G) : braidOrbit (q₂ x) = braidOrbit x :=
  braidOrbit_eq_of_mem (Relation.EqvGen.rel x (q₂ x) (Or.inr rfl))

/-- [Janik26, Lemma 4.2], combinatorial part: the braid orbit of the tuple of the complex
conjugate cover is the braid orbit of `kappa`. -/
theorem braidOrbit_mirror {t : Triple G} (h : t.prod = 1) :
    braidOrbit (cls (mirror t)) = braidOrbit (kappaCls (cls t)) := by
  rw [kappaCls_cls, ← Q₁_Q₂_mirror h, ← q₁_cls, ← q₂_cls, braidOrbit_q₁, braidOrbit_q₂]

/-- Distinct classes of one ordering lie in distinct braid orbits. -/
theorem braidOrbit_injOn {C₁ C₂ C₃ : ConjClasses G} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃)
    (h23 : C₂ ≠ C₃) : Set.InjOn braidOrbit (NiIn C₁ C₂ C₃) := by
  intro x hx y hy hxy
  have h : y ∈ braidOrbit x ∩ NiIn C₁ C₂ C₃ := by
    refine ⟨?_, hy⟩
    rw [hxy]
    exact mem_braidOrbit_self y
  rw [braidOrbit_inter h12 h13 h23 hx] at h
  exact (Set.mem_singleton_iff.mp h).symm

/-- A braid orbit meets each of the six orderings in exactly one class. -/
theorem braidOrbit_inter_all {C₁ C₂ C₃ : ConjClasses G} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃)
    (h23 : C₂ ≠ C₃) {x : Cls G} (hx : x ∈ NiIn C₁ C₂ C₃) :
    braidOrbit x ∩ NiIn C₁ C₂ C₃ = {x} ∧
    braidOrbit x ∩ NiIn C₂ C₁ C₃ = {q₁ x} ∧
    braidOrbit x ∩ NiIn C₁ C₃ C₂ = {q₂ x} ∧
    braidOrbit x ∩ NiIn C₃ C₁ C₂ = {q₁ (q₂ x)} ∧
    braidOrbit x ∩ NiIn C₂ C₃ C₁ = {q₂ (q₁ x)} ∧
    braidOrbit x ∩ NiIn C₃ C₂ C₁ = {q₁ (q₂ (q₁ x))} := by
  have m1 := q₁_mem_NiIn hx
  have m2 := q₂_mem_NiIn hx
  have m3 := q₁_mem_NiIn m2
  have m4 := q₂_mem_NiIn m1
  have m5 := q₁_mem_NiIn m4
  have e1 : braidOrbit (q₁ x) = braidOrbit x := braidOrbit_q₁ x
  have e2 : braidOrbit (q₂ x) = braidOrbit x := braidOrbit_q₂ x
  have e3 : braidOrbit (q₁ (q₂ x)) = braidOrbit x := (braidOrbit_q₁ _).trans e2
  have e4 : braidOrbit (q₂ (q₁ x)) = braidOrbit x := (braidOrbit_q₂ _).trans e1
  have e5 : braidOrbit (q₁ (q₂ (q₁ x))) = braidOrbit x := (braidOrbit_q₁ _).trans e4
  refine ⟨braidOrbit_inter h12 h13 h23 hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e1]
    exact braidOrbit_inter h12.symm h23 h13 m1
  · rw [← e2]
    exact braidOrbit_inter h13 h12 h23.symm m2
  · rw [← e3]
    exact braidOrbit_inter h13.symm h23.symm h12 m3
  · rw [← e4]
    exact braidOrbit_inter h23 h12.symm h13.symm m4
  · rw [← e5]
    exact braidOrbit_inter h23.symm h13.symm h12.symm m5

theorem q₁_image_NiIn (C₁ C₂ C₃ : ConjClasses G) : q₁ '' NiIn C₁ C₂ C₃ = NiIn C₂ C₁ C₃ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact q₁_mem_NiIn hx
  · intro hy
    exact ⟨q₁ y, q₁_mem_NiIn hy, q₁_q₁ (prodOne_of_mem_NiIn hy)⟩

theorem q₂_image_NiIn (C₁ C₂ C₃ : ConjClasses G) : q₂ '' NiIn C₁ C₂ C₃ = NiIn C₁ C₃ C₂ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact q₂_mem_NiIn hx
  · intro hy
    exact ⟨q₂ y, q₂_mem_NiIn hy, q₂_q₂ (prodOne_of_mem_NiIn hy)⟩

/-- Exchanging the first two classes does not change the number of classes of triples. -/
theorem ncard_NiIn_swap₁₂ (C₁ C₂ C₃ : ConjClasses G) :
    (NiIn C₂ C₁ C₃).ncard = (NiIn C₁ C₂ C₃).ncard := by
  rw [← q₁_image_NiIn]
  apply Set.InjOn.ncard_image
  intro x hx y hy hxy
  rw [← q₁_q₁ (prodOne_of_mem_NiIn hx), hxy, q₁_q₁ (prodOne_of_mem_NiIn hy)]

/-- Exchanging the last two classes does not change the number of classes of triples. -/
theorem ncard_NiIn_swap₂₃ (C₁ C₂ C₃ : ConjClasses G) :
    (NiIn C₁ C₃ C₂).ncard = (NiIn C₁ C₂ C₃).ncard := by
  rw [← q₂_image_NiIn]
  apply Set.InjOn.ncard_image
  intro x hx y hy hxy
  rw [← q₂_q₂ (prodOne_of_mem_NiIn hx), hxy, q₂_q₂ (prodOne_of_mem_NiIn hy)]

/-- The classes of triples that realize the three conjugacy classes in some order. -/
def NiInAll (C₁ C₂ C₃ : ConjClasses G) : Set (Cls G) :=
  NiIn C₁ C₂ C₃ ∪ NiIn C₂ C₁ C₃ ∪ NiIn C₁ C₃ C₂ ∪ NiIn C₃ C₁ C₂ ∪ NiIn C₂ C₃ C₁ ∪ NiIn C₃ C₂ C₁

theorem disjoint_NiIn {C₁ C₂ C₃ D₁ D₂ D₃ : ConjClasses G}
    (h : C₁ ≠ D₁ ∨ C₂ ≠ D₂ ∨ C₃ ≠ D₃) : Disjoint (NiIn C₁ C₂ C₃) (NiIn D₁ D₂ D₃) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨e1, e2, e3⟩ := classes_unique hx hx'
  rcases h with h | h | h
  exacts [h e1, h e2, h e3]

/-- The set of all orderings is the union of the braid orbits of the classes of one
ordering. -/
theorem NiInAll_eq_iUnion (C₁ C₂ C₃ : ConjClasses G) :
    NiInAll C₁ C₂ C₃ = ⋃ x ∈ NiIn C₁ C₂ C₃, braidOrbit x := by
  ext y
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hy
    simp only [NiInAll, Set.mem_union] at hy
    rcases hy with ((((hy | hy) | hy) | hy) | hy) | hy
    · exact ⟨y, hy, mem_braidOrbit_self y⟩
    · refine ⟨q₁ y, q₁_mem_NiIn hy, ?_⟩
      rw [braidOrbit_q₁]
      exact mem_braidOrbit_self y
    · refine ⟨q₂ y, q₂_mem_NiIn hy, ?_⟩
      rw [braidOrbit_q₂]
      exact mem_braidOrbit_self y
    · refine ⟨q₂ (q₁ y), q₂_mem_NiIn (q₁_mem_NiIn hy), ?_⟩
      rw [braidOrbit_q₂, braidOrbit_q₁]
      exact mem_braidOrbit_self y
    · refine ⟨q₁ (q₂ y), q₁_mem_NiIn (q₂_mem_NiIn hy), ?_⟩
      rw [braidOrbit_q₁, braidOrbit_q₂]
      exact mem_braidOrbit_self y
    · refine ⟨q₁ (q₂ (q₁ y)), q₁_mem_NiIn (q₂_mem_NiIn (q₁_mem_NiIn hy)), ?_⟩
      rw [braidOrbit_q₁, braidOrbit_q₂, braidOrbit_q₁]
      exact mem_braidOrbit_self y
  · rintro ⟨x, hx, hy⟩
    rw [braidOrbit_eq (prodOne_of_mem_NiIn hx)] at hy
    simp only [six, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    simp only [NiInAll, Set.mem_union]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (q₁_mem_NiIn hx)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (q₂_mem_NiIn hx))))
    · exact Or.inl (Or.inl (Or.inr (q₁_mem_NiIn (q₂_mem_NiIn hx))))
    · exact Or.inl (Or.inr (q₂_mem_NiIn (q₁_mem_NiIn hx)))
    · exact Or.inr (q₁_mem_NiIn (q₂_mem_NiIn (q₁_mem_NiIn hx)))

instance [Finite G] : Finite (Triple G) :=
  Finite.of_injective (fun t : Triple G => (t.a, t.b, t.c)) (by
    intro s t h
    simp only [Prod.mk.injEq] at h
    exact Triple.ext h.1 h.2.1 h.2.2)

/-- **Three branch points, distinct classes.**  Over the six orderings there are six
times as many classes of triples as for one ordering. -/
theorem ncard_NiInAll [Finite G] {C₁ C₂ C₃ : ConjClasses G} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃)
    (h23 : C₂ ≠ C₃) : (NiInAll C₁ C₂ C₃).ncard = 6 * (NiIn C₁ C₂ C₃).ncard := by
  have e1 : (NiIn C₂ C₁ C₃).ncard = (NiIn C₁ C₂ C₃).ncard := ncard_NiIn_swap₁₂ _ _ _
  have e2 : (NiIn C₁ C₃ C₂).ncard = (NiIn C₁ C₂ C₃).ncard := ncard_NiIn_swap₂₃ _ _ _
  have e3 : (NiIn C₃ C₁ C₂).ncard = (NiIn C₁ C₂ C₃).ncard := (ncard_NiIn_swap₁₂ _ _ _).trans e2
  have e4 : (NiIn C₂ C₃ C₁).ncard = (NiIn C₁ C₂ C₃).ncard := (ncard_NiIn_swap₂₃ _ _ _).trans e1
  have e5 : (NiIn C₃ C₂ C₁).ncard = (NiIn C₁ C₂ C₃).ncard := (ncard_NiIn_swap₁₂ _ _ _).trans e4
  have d01 : Disjoint (NiIn C₁ C₂ C₃) (NiIn C₂ C₁ C₃) := disjoint_NiIn (Or.inl h12)
  have d02 : Disjoint (NiIn C₁ C₂ C₃) (NiIn C₁ C₃ C₂) := disjoint_NiIn (Or.inr (Or.inl h23))
  have d12 : Disjoint (NiIn C₂ C₁ C₃) (NiIn C₁ C₃ C₂) := disjoint_NiIn (Or.inl h12.symm)
  have d03 : Disjoint (NiIn C₁ C₂ C₃) (NiIn C₃ C₁ C₂) := disjoint_NiIn (Or.inl h13)
  have d13 : Disjoint (NiIn C₂ C₁ C₃) (NiIn C₃ C₁ C₂) := disjoint_NiIn (Or.inl h23)
  have d23 : Disjoint (NiIn C₁ C₃ C₂) (NiIn C₃ C₁ C₂) := disjoint_NiIn (Or.inl h13)
  have d04 : Disjoint (NiIn C₁ C₂ C₃) (NiIn C₂ C₃ C₁) := disjoint_NiIn (Or.inl h12)
  have d14 : Disjoint (NiIn C₂ C₁ C₃) (NiIn C₂ C₃ C₁) := disjoint_NiIn (Or.inr (Or.inl h13))
  have d24 : Disjoint (NiIn C₁ C₃ C₂) (NiIn C₂ C₃ C₁) := disjoint_NiIn (Or.inl h12)
  have d34 : Disjoint (NiIn C₃ C₁ C₂) (NiIn C₂ C₃ C₁) := disjoint_NiIn (Or.inl h23.symm)
  have d05 : Disjoint (NiIn C₁ C₂ C₃) (NiIn C₃ C₂ C₁) := disjoint_NiIn (Or.inl h13)
  have d15 : Disjoint (NiIn C₂ C₁ C₃) (NiIn C₃ C₂ C₁) := disjoint_NiIn (Or.inl h23)
  have d25 : Disjoint (NiIn C₁ C₃ C₂) (NiIn C₃ C₂ C₁) := disjoint_NiIn (Or.inl h13)
  have d35 : Disjoint (NiIn C₃ C₁ C₂) (NiIn C₃ C₂ C₁) := disjoint_NiIn (Or.inr (Or.inl h12))
  have d45 : Disjoint (NiIn C₂ C₃ C₁) (NiIn C₃ C₂ C₁) := disjoint_NiIn (Or.inl h23)
  rw [NiInAll,
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left]; exact ⟨⟨⟨⟨d05, d15⟩, d25⟩, d35⟩, d45⟩),
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left]; exact ⟨⟨⟨d04, d14⟩, d24⟩, d34⟩),
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left]; exact ⟨⟨d03, d13⟩, d23⟩),
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left]; exact ⟨d02, d12⟩),
    Set.ncard_union_eq d01, e1, e2, e3, e4, e5]
  ring

end Nielsen
