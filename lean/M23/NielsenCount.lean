/-
Counting a three-point Nielsen class by conjugates of one entry.

Let `G` be a finite group with trivial center and let `a`, `b` be elements of `G`.  For
`h : G` put `c = h b h⁻¹` and consider the triple `triOf a b h = ((a c)⁻¹, a, c)`, of
product one.  Every class of triples in `Ni^in(C, [a], [b])` contains such a triple, and
the elements `h` that give one class are the products `z h₀ w` with `z` in the
centralizer of `a` and `w` in the centralizer of `b`; these products are distinct because
a generating triple has trivial centralizer.  Hence (`ncard_triOf`)

  `#{h | triOf a b h ∈ Ni(C, [a], [b])} = |C(a)| · |C(b)| · |Ni^in(C, [a], [b])|`,

and the same holds for the classes with any given property.
-/
import M23.Nielsen
import M23.Kit.Count

namespace Nielsen

open Triple

variable {G : Type*} [Group G]

/-- The triple `((a c)⁻¹, a, c)` with `c = h b h⁻¹`. -/
def triOf (a b h : G) : Triple G := ⟨(a * (h * b * h⁻¹))⁻¹, a, h * b * h⁻¹⟩

theorem prod_triOf (a b h : G) : (triOf a b h).prod = 1 := by
  show (a * (h * b * h⁻¹))⁻¹ * a * (h * b * h⁻¹) = 1
  group

theorem mem_cen {a z : G} : z ∈ Subgroup.centralizer ({a} : Set G) ↔ a * z = z * a := by
  simp [Subgroup.mem_centralizer_iff]

/-- Conjugation by an element that commutes with `a`. -/
theorem conj_triOf {a z : G} (hz : a * z = z * a) (b h : G) :
    conj z (triOf a b h) = triOf a b (z * h) := by
  have e : z * a * z⁻¹ = a := by rw [← hz]; group
  have ec : z * (h * b * h⁻¹) * z⁻¹ = z * h * b * (z * h)⁻¹ := by group
  refine Triple.ext ?_ e ec
  show z * (a * (h * b * h⁻¹))⁻¹ * z⁻¹ = (a * (z * h * b * (z * h)⁻¹))⁻¹
  rw [← ec]
  conv_rhs => rw [← e]
  group

/-- Multiplication on the right by an element that commutes with `b`. -/
theorem triOf_mul {b w : G} (hw : b * w = w * b) (a h : G) :
    triOf a b (h * w) = triOf a b h := by
  have e : h * w * b * (h * w)⁻¹ = h * b * h⁻¹ := by
    calc h * w * b * (h * w)⁻¹ = h * (w * b) * w⁻¹ * h⁻¹ := by group
      _ = h * b * h⁻¹ := by rw [← hw]; group
  unfold triOf
  rw [e]

/-- Every triple of the Nielsen class is conjugate to some `triOf a b h`. -/
theorem exists_triOf {C₁ : ConjClasses G} {a b : G} {t : Triple G}
    (ht : t ∈ Ni C₁ (ConjClasses.mk a) (ConjClasses.mk b)) :
    ∃ h : G, triOf a b h ∈ Ni C₁ (ConjClasses.mk a) (ConjClasses.mk b) ∧
      cls (triOf a b h) = cls t := by
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ht.2.1)
  have ht' := conj_mem_Ni u ht
  obtain ⟨v, hv⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ht'.2.2.1.symm)
  have hb : (conj u t).b = a := hu
  have hp : (conj u t).a * (conj u t).b * (conj u t).c = 1 := ht'.2.2.2.1
  have e : triOf a b v = conj u t := by
    refine Triple.ext ?_ hb.symm hv
    show (a * (v * b * v⁻¹))⁻¹ = (conj u t).a
    rw [hv, ← hb]
    exact (eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hp)).symm
  exact ⟨v, by rw [e]; exact ht', by rw [e, cls_conj]⟩

/-- **The fibers.**  The elements `h` whose triple is conjugate to the triple of `h₀` are
the products `z h₀ w` with `z` in the centralizer of `a` and `w` in the centralizer of
`b`, and these products are distinct. -/
theorem triOf_fiber [Finite G] (hZ : ∀ d : G, (∀ g : G, d * g = g * d) → d = 1) {a b h₀ : G}
    (hgen : Subgroup.closure {(triOf a b h₀).a, (triOf a b h₀).b, (triOf a b h₀).c} = ⊤) :
    {h : G | cls (triOf a b h) = cls (triOf a b h₀)}.ncard =
      Nat.card (Subgroup.centralizer ({a} : Set G)) *
        Nat.card (Subgroup.centralizer ({b} : Set G)) := by
  let ψ : Subgroup.centralizer ({a} : Set G) × Subgroup.centralizer ({b} : Set G) → G :=
    fun p => p.1 * h₀ * p.2
  have hset : {h : G | cls (triOf a b h) = cls (triOf a b h₀)} = Set.range ψ := by
    ext h
    constructor
    · intro e
      obtain ⟨z, hz⟩ := cls_eq_iff.mp e
      have hb : z * a * z⁻¹ = a := congrArg Triple.b hz
      have hc : z * (h * b * h⁻¹) * z⁻¹ = h₀ * b * h₀⁻¹ := congrArg Triple.c hz
      have hz2 : a * z = z * a := by
        calc a * z = z * a * z⁻¹ * z := by rw [hb]
          _ = z * a := by group
      have hz3 : a * z⁻¹ = z⁻¹ * a := by
        calc a * z⁻¹ = z⁻¹ * (z * a) * z⁻¹ := by group
          _ = z⁻¹ * a := by rw [← hz2]; group
      have hw : b * (h₀⁻¹ * z * h) = h₀⁻¹ * z * h * b := by
        calc b * (h₀⁻¹ * z * h) = h₀⁻¹ * (h₀ * b * h₀⁻¹) * z * h := by group
          _ = h₀⁻¹ * (z * (h * b * h⁻¹) * z⁻¹) * z * h := by rw [hc]
          _ = h₀⁻¹ * z * h * b := by group
      refine ⟨(⟨z⁻¹, mem_cen.mpr hz3⟩, ⟨h₀⁻¹ * z * h, mem_cen.mpr hw⟩), ?_⟩
      show z⁻¹ * h₀ * (h₀⁻¹ * z * h) = h
      group
    · rintro ⟨⟨⟨z, hz⟩, ⟨w, hw⟩⟩, rfl⟩
      show cls (triOf a b (z * h₀ * w)) = cls (triOf a b h₀)
      rw [triOf_mul (mem_cen.mp hw), ← conj_triOf (mem_cen.mp hz), cls_conj]
  have hinj : Function.Injective ψ := by
    rintro ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ ⟨⟨z', hz'⟩, ⟨w', hw'⟩⟩ e
    have e' : z * h₀ * w = z' * h₀ * w' := e
    have hz2 := mem_cen.mp hz
    have hz2' := mem_cen.mp hz'
    have hw2 := mem_cen.mp hw
    have hw2' := mem_cen.mp hw'
    have hd' : z'⁻¹ * z = h₀ * (w' * w⁻¹) * h₀⁻¹ := by
      calc z'⁻¹ * z = z'⁻¹ * (z * h₀ * w) * w⁻¹ * h₀⁻¹ := by group
        _ = z'⁻¹ * (z' * h₀ * w') * w⁻¹ * h₀⁻¹ := by rw [e']
        _ = h₀ * (w' * w⁻¹) * h₀⁻¹ := by group
    -- `d = z'⁻¹ z` commutes with `a` and with `c₀ = h₀ b h₀⁻¹`
    have hda : Commute (z'⁻¹ * z) a :=
      ((Commute.inv_left (show Commute z' a from hz2'.symm)).mul_left
        (show Commute z a from hz2.symm))
    have hdc : Commute (z'⁻¹ * z) (h₀ * b * h₀⁻¹) := by
      have hv : Commute (w' * w⁻¹) b :=
        (show Commute w' b from hw2'.symm).mul_left
          (Commute.inv_left (show Commute w b from hw2.symm))
      show z'⁻¹ * z * (h₀ * b * h₀⁻¹) = h₀ * b * h₀⁻¹ * (z'⁻¹ * z)
      rw [hd']
      calc h₀ * (w' * w⁻¹) * h₀⁻¹ * (h₀ * b * h₀⁻¹) = h₀ * (w' * w⁻¹ * b) * h₀⁻¹ := by group
        _ = h₀ * (b * (w' * w⁻¹)) * h₀⁻¹ := by rw [hv.eq]
        _ = h₀ * b * h₀⁻¹ * (h₀ * (w' * w⁻¹) * h₀⁻¹) := by group
    have hd : z'⁻¹ * z = 1 := by
      apply hZ
      have hle : Subgroup.closure {(triOf a b h₀).a, (triOf a b h₀).b, (triOf a b h₀).c} ≤
          Subgroup.centralizer ({z'⁻¹ * z} : Set G) := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl | rfl)
        · exact mem_cen.mpr (hda.mul_right hdc).inv_right.eq
        · exact mem_cen.mpr hda.eq
        · exact mem_cen.mpr hdc.eq
      intro g
      exact mem_cen.mp (hle (by rw [hgen]; trivial))
    have hzz : z' = z := inv_mul_eq_one.mp hd
    subst hzz
    have hww : w = w' := mul_left_cancel e'
    subst hww
    rfl
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_prod]

/-- **The count.**  For a property `P` of classes of triples, the number of `h` whose
triple is in the Nielsen class and has the property is `|C(a)| · |C(b)|` times the number
of classes with the property. -/
theorem ncard_triOf [Finite G] (hZ : ∀ d : G, (∀ g : G, d * g = g * d) → d = 1)
    (C₁ : ConjClasses G) (a b : G) (P : Cls G → Prop) :
    {h : G | triOf a b h ∈ Ni C₁ (ConjClasses.mk a) (ConjClasses.mk b) ∧
        P (cls (triOf a b h))}.ncard =
      Nat.card (Subgroup.centralizer ({a} : Set G)) *
        Nat.card (Subgroup.centralizer ({b} : Set G)) *
          {y ∈ NiIn C₁ (ConjClasses.mk a) (ConjClasses.mk b) | P y}.ncard :=
  M23.Kit.ncard_eq_mul_of_fibers (fun h : G => cls (triOf a b h))
    {h : G | triOf a b h ∈ Ni C₁ (ConjClasses.mk a) (ConjClasses.mk b) ∧ P (cls (triOf a b h))}
    {y ∈ NiIn C₁ (ConjClasses.mk a) (ConjClasses.mk b) | P y}
    (fun h hh => ⟨⟨triOf a b h, hh.1, rfl⟩, hh.2⟩) _ (by
      rintro y ⟨⟨t, ht, rfl⟩, hy⟩
      obtain ⟨h₀, h0, e⟩ := exists_triOf ht
      rw [← e] at hy ⊢
      have hs : {h : G | (triOf a b h ∈ Ni C₁ (ConjClasses.mk a) (ConjClasses.mk b) ∧
            P (cls (triOf a b h))) ∧ cls (triOf a b h) = cls (triOf a b h₀)} =
          {h : G | cls (triOf a b h) = cls (triOf a b h₀)} := by
        ext h
        constructor
        · exact fun hh => hh.2
        · intro h2
          have h2' : cls (triOf a b h) = cls (triOf a b h₀) := h2
          refine ⟨⟨?_, by rw [h2']; exact hy⟩, h2'⟩
          obtain ⟨z, hz⟩ := cls_eq_iff.mp h2'.symm
          rw [← hz]
          exact conj_mem_Ni z h0
      exact hs ▸ triOf_fiber hZ h0.2.2.2.2)

end Nielsen
