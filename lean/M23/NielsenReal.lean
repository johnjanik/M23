/-
Complex conjugation on classes of triples: criteria for a fixed class.

Two positions of the branch points are used.

* Three real branch points.  With the base point on the real line to the left of them,
  complex conjugation acts on triples of product one by
  `kappaR (a, b, c) = (a⁻¹, a b⁻¹ a⁻¹, c⁻¹)`.  The class of a triple is fixed exactly when
  one element inverts `b` and `c` (`kappaR_fixed_iff`).
* One real branch point and a pair of complex conjugate ones: the map `kappa` of
  `M23.Nielsen`.  For a triple `((a c)⁻¹, a, c)` with `c = h a⁻¹ h⁻¹` the class is fixed
  exactly when `p (h z) p = h z` for some `z` commuting with `a`, where `p = a c`
  (`kappa_triOf_iff`).
-/
import M23.NielsenCount

namespace Nielsen

open Triple

variable {G : Type*} [Group G]

/-- Complex conjugation for three real branch points. -/
def kappaR (t : Triple G) : Triple G := ⟨t.a⁻¹, t.a * t.b⁻¹ * t.a⁻¹, t.c⁻¹⟩

theorem kappaR_conj (h : G) (t : Triple G) : kappaR (conj h t) = conj h (kappaR t) := by
  ext <;> simp [kappaR, conj, mul_assoc]

theorem prod_kappaR {t : Triple G} (h : t.prod = 1) : (kappaR t).prod = 1 := by
  obtain ⟨a, b, c⟩ := t
  have hc : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right h
  subst hc
  show a⁻¹ * (a * b⁻¹ * a⁻¹) * ((a * b)⁻¹)⁻¹ = 1
  group

/-- The map induced by `kappaR` on classes. -/
def kappaRCls : Cls G → Cls G :=
  Quotient.map kappaR (by rintro t t' ⟨h, rfl⟩; exact ⟨h, (kappaR_conj h t).symm⟩)

@[simp] theorem kappaRCls_cls (t : Triple G) : kappaRCls (cls t) = cls (kappaR t) := rfl

/-- **Three real branch points.**  The class of a triple of product one is fixed by
complex conjugation exactly when one element inverts its last two entries. -/
theorem kappaR_fixed_iff {t : Triple G} (ht : t.prod = 1) :
    kappaRCls (cls t) = cls t ↔ ∃ τ : G, τ * t.b * τ⁻¹ = t.b⁻¹ ∧ τ * t.c * τ⁻¹ = t.c⁻¹ := by
  obtain ⟨a, b, c⟩ := t
  have hc : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right ht
  subst hc
  rw [kappaRCls_cls, cls_eq_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have h2 : σ * (a * b⁻¹ * a⁻¹) * σ⁻¹ = b := congrArg Triple.b hσ
    have h3 : σ * ((a * b)⁻¹)⁻¹ * σ⁻¹ = (a * b)⁻¹ := congrArg Triple.c hσ
    refine ⟨σ * (a * b), ?_, ?_⟩
    · calc σ * (a * b) * b * (σ * (a * b))⁻¹ = (σ * (a * b⁻¹ * a⁻¹) * σ⁻¹)⁻¹ := by group
        _ = b⁻¹ := by rw [h2]
    · calc σ * (a * b) * (a * b)⁻¹ * (σ * (a * b))⁻¹ = (σ * ((a * b)⁻¹)⁻¹ * σ⁻¹)⁻¹ := by group
        _ = ((a * b)⁻¹)⁻¹ := by rw [h3]
  · rintro ⟨τ, h2, h3⟩
    have h2' : τ * b * τ⁻¹ = b⁻¹ := h2
    have h3' : τ * (a * b)⁻¹ * τ⁻¹ = ((a * b)⁻¹)⁻¹ := h3
    refine ⟨τ * (a * b)⁻¹, Triple.ext ?_ ?_ ?_⟩
    · show τ * (a * b)⁻¹ * a⁻¹ * (τ * (a * b)⁻¹)⁻¹ = a
      calc τ * (a * b)⁻¹ * a⁻¹ * (τ * (a * b)⁻¹)⁻¹
          = τ * (a * b)⁻¹ * τ⁻¹ * (τ * b * τ⁻¹) := by group
        _ = a := by rw [h3', h2']; group
    · show τ * (a * b)⁻¹ * (a * b⁻¹ * a⁻¹) * (τ * (a * b)⁻¹)⁻¹ = b
      calc τ * (a * b)⁻¹ * (a * b⁻¹ * a⁻¹) * (τ * (a * b)⁻¹)⁻¹ = (τ * b * τ⁻¹)⁻¹ := by group
        _ = b := by rw [h2', inv_inv]
    · show τ * (a * b)⁻¹ * ((a * b)⁻¹)⁻¹ * (τ * (a * b)⁻¹)⁻¹ = (a * b)⁻¹
      calc τ * (a * b)⁻¹ * ((a * b)⁻¹)⁻¹ * (τ * (a * b)⁻¹)⁻¹
          = (τ * (a * b)⁻¹ * τ⁻¹)⁻¹ := by group
        _ = (a * b)⁻¹ := by rw [h3', inv_inv]

/-- **A real branch point and a pair of conjugate ones.**  The class of the triple
`((a c)⁻¹, a, c)`, `c = h a⁻¹ h⁻¹`, is fixed by `kappaCls` exactly when `p (h z) p = h z`
for some `z` that commutes with `a`, where `p = a c`. -/
theorem kappa_triOf_iff (a h : G) :
    kappaCls (cls (triOf a a⁻¹ h)) = cls (triOf a a⁻¹ h) ↔
      ∃ z : G, a * z = z * a ∧
        a * (h * a⁻¹ * h⁻¹) * (h * z) * (a * (h * a⁻¹ * h⁻¹)) = h * z := by
  rw [kappaCls_cls, cls_eq_iff]
  unfold triOf
  generalize hc : h * a⁻¹ * h⁻¹ = c
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 : τ * ((a * c)⁻¹)⁻¹ * τ⁻¹ = (a * c)⁻¹ := congrArg Triple.a hτ
    have h3 : τ * a⁻¹ * τ⁻¹ = c := congrArg Triple.c hτ
    refine ⟨h⁻¹ * τ, ?_, ?_⟩
    · have hcomm : h⁻¹ * τ * a⁻¹ = a⁻¹ * (h⁻¹ * τ) := by
        calc h⁻¹ * τ * a⁻¹ = h⁻¹ * (τ * a⁻¹ * τ⁻¹) * τ := by group
          _ = a⁻¹ * (h⁻¹ * τ) := by rw [h3, ← hc]; group
      exact (Commute.inv_right_iff.mp (show Commute (h⁻¹ * τ) a⁻¹ from hcomm)).symm.eq
    · calc a * c * (h * (h⁻¹ * τ)) * (a * c)
          = a * c * (τ * ((a * c)⁻¹)⁻¹ * τ⁻¹) * τ := by group
        _ = h * (h⁻¹ * τ) := by rw [h1]; group
  · rintro ⟨z, hz, e⟩
    have hz' : z * a⁻¹ * z⁻¹ = a⁻¹ := by
      have hcz : Commute z a⁻¹ := (show Commute a z from hz).symm.inv_right
      rw [hcz.eq]
      group
    have e1 : h * z * (a * c) * (h * z)⁻¹ = (a * c)⁻¹ := by
      calc h * z * (a * c) * (h * z)⁻¹
          = (a * c)⁻¹ * (a * c * (h * z) * (a * c)) * (h * z)⁻¹ := by group
        _ = (a * c)⁻¹ := by rw [e]; group
    have e3 : h * z * a⁻¹ * (h * z)⁻¹ = c := by
      calc h * z * a⁻¹ * (h * z)⁻¹ = h * (z * a⁻¹ * z⁻¹) * h⁻¹ := by group
        _ = c := by rw [hz', hc]
    refine ⟨h * z, Triple.ext ?_ ?_ e3⟩
    · show h * z * ((a * c)⁻¹)⁻¹ * (h * z)⁻¹ = (a * c)⁻¹
      rw [inv_inv]
      exact e1
    · show h * z * c⁻¹ * (h * z)⁻¹ = a
      calc h * z * c⁻¹ * (h * z)⁻¹
          = (h * z * (a * c) * (h * z)⁻¹)⁻¹ * (h * z * a⁻¹ * (h * z)⁻¹)⁻¹ := by group
        _ = a := by rw [e1, e3]; group

end Nielsen
