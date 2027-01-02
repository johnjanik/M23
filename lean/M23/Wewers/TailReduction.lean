import M23.Wewers.TailBasis
import M23.Wewers.TailEquations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
Change of coefficients for the four Mathieu quotient charts.
All transition maps preserve the two coordinates and the chosen map
to the target. At every finite level the kernel is computed in the
source algebra itself.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial TailBasis

variable {R S U : Type} [CommRing R] [CommRing S] [CommRing U]

private theorem coeff_kernel (φ : R →+* S) (π : R) (hk : ∀ x, φ x = 0 ↔ π ∣ x)
    (p : R[X]) : mapRingHom φ p = 0 ↔ C π ∣ p := by
  change p.map φ = 0 ↔ _
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h j
    rw [← hk, ← coeff_map, h, coeff_zero]
  · intro h
    ext j
    rw [coeff_map, coeff_zero, hk]
    exact h j

private theorem send_mk (φ : R →+* S) {p : R[X]} {q : S[X]} (h : q ∣ p.map φ)
    (a : R[X]) : AdjoinRoot.map φ p q h (AdjoinRoot.mk p a) = AdjoinRoot.mk q (a.map φ) := by
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map]
  exact AdjoinRoot.aeval_eq (f := q) (a.map φ)

private theorem base_kernel (φ : R →+* S) (hs : Function.Surjective φ)
    (p : R[X]) (q : S[X]) (e : p.map φ = q) (π : R) (hk : ∀ x, φ x = 0 ↔ π ∣ x)
    (x : AdjoinRoot p) :
    AdjoinRoot.map φ p q (dvd_of_eq e.symm) x = 0 ↔ AdjoinRoot.of p π ∣ x := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [send_mk, AdjoinRoot.mk_eq_zero]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨b,rfl⟩ := Polynomial.map_surjective φ hs b
    have d : C π ∣ a - p * b := by
      apply (coeff_kernel φ π hk _).mp
      change (a - p * b).map φ = 0
      rw [Polynomial.map_sub, Polynomial.map_mul, e, hb, sub_self]
    have m := map_dvd (AdjoinRoot.mk p) d
    rwa [AdjoinRoot.mk_C, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero] at m
  · intro h
    rw [← AdjoinRoot.mk_eq_zero, ← send_mk φ (dvd_of_eq e.symm)]
    obtain ⟨z,hz⟩ := h
    rw [hz, map_mul, AdjoinRoot.map_of, (hk _).mpr (dvd_refl _)]
    simp

variable (i : Tail)

private abbrev equation (R : Type) [CommRing R] : R[X][X] := X ^ i.n - C (i.Q R)

private theorem equation_map (φ : R →+* S) :
    (i.equation R).map (mapRingHom φ) = i.equation S := by
  unfold equation
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  exact congrArg (fun p : S[X] => (X : S[X][X]) ^ i.n - C p) (i.map_equations R φ).1

/-- Scalar transition on the actual radical source algebra. -/
def change (φ : R →+* S) : chart (i.Q R) i.n →+* chart (i.Q S) i.n :=
  AdjoinRoot.map (mapRingHom φ) (i.equation R) (i.equation S)
    (dvd_of_eq (i.equation_map φ).symm)

theorem change_inc (φ : R →+* S) (p : R[X]) :
    i.change φ (inc (i.Q R) i.n p) = inc (i.Q S) i.n (p.map φ) :=
  AdjoinRoot.map_of (mapRingHom φ) (i.equation R) (i.equation S) _ p

theorem change_y (φ : R →+* S) :
    i.change φ (y (i.Q R) i.n) = y (i.Q S) i.n :=
  AdjoinRoot.map_root _ _ _ _

theorem change_parameter (φ : R →+* S) :
    i.change φ (parameter (i.Q R) (i.H R) i.n) = parameter (i.Q S) (i.H S) i.n := by
  rw [parameter, map_mul, change_inc, change_y, (i.map_equations R φ).2.1, parameter]

/-- The complete target maps commute with change of scalars. -/
theorem change_aeval (φ : R →+* S) (p : R[X]) :
    i.change φ (aeval (parameter (i.Q R) (i.H R) i.n) p) =
    aeval (parameter (i.Q S) (i.H S) i.n) (p.map φ) := by
  have h : (i.change φ).comp (algebraMap R (chart (i.Q R) i.n)) =
      (algebraMap S (chart (i.Q S) i.n)).comp φ := by
    apply RingHom.ext
    intro r
    have e := i.change_inc φ (C r)
    rw [Polynomial.map_C] at e
    exact e
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map, h, change_parameter]

theorem change_id : i.change (RingHom.id R) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    have h := i.change_inc (RingHom.id R) p
    rw [Polynomial.map_id] at h
    exact h
  · exact i.change_y _

theorem change_comp (φ : R →+* S) (ψ : S →+* U) :
    (i.change ψ).comp (i.change φ) = i.change (ψ.comp φ) := by
  unfold change
  rw [AdjoinRoot.map_comp_map]
  have eq : (mapRingHom ψ).comp (mapRingHom φ) = mapRingHom (ψ.comp φ) :=
    RingHom.ext fun p => Polynomial.map_map _ _ _
  simp only [eq]

theorem change_surjective (φ : R →+* S) (hs : Function.Surjective φ) :
    Function.Surjective (i.change φ) := by
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have h : Function.Surjective (mapRingHom φ) := Polynomial.map_surjective φ hs
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective (mapRingHom φ) h p
  exact ⟨AdjoinRoot.mk (i.equation R) p, send_mk _ _ _⟩

theorem change_kernel (φ : R →+* S) (hs : Function.Surjective φ)
    (π : R) (hk : ∀ x, φ x = 0 ↔ π ∣ x) :
    RingHom.ker (i.change φ) = Ideal.span {algebraMap R (chart (i.Q R) i.n) π} := by
  apply Ideal.ext
  intro x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact base_kernel (mapRingHom φ) (Polynomial.map_surjective φ hs)
    (i.equation R) (i.equation S) (i.equation_map φ) (C π) (coeff_kernel φ π hk) x

/-- The transition identifies the actual quotient by π with the same
tail equation over the reduced coefficients. -/
def reduction (φ : R →+* S) (hs : Function.Surjective φ)
    (π : R) (hk : ∀ x, φ x = 0 ↔ π ∣ x) :
    (chart (i.Q R) i.n ⧸ Ideal.span {algebraMap R (chart (i.Q R) i.n) π}) ≃+* chart (i.Q S) i.n :=
  (Ideal.quotEquivOfEq (i.change_kernel φ hs π hk).symm).trans
    (RingHom.quotientKerEquivOfSurjective (i.change_surjective φ hs))

theorem reduction_mk (φ : R →+* S) (hs : Function.Surjective φ)
    (π : R) (hk : ∀ x, φ x = 0 ↔ π ∣ x) (z : chart (i.Q R) i.n) :
    i.reduction φ hs π hk (Ideal.Quotient.mk _ z) = i.change φ z := by
  rw [reduction, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

variable {a b c : ℕ}

private theorem zmod_kernel (h : a ≤ b) (x : ZMod (23 ^ b)) :
    ZMod.castHom (pow_dvd_pow 23 h) (ZMod (23 ^ a)) x = 0 ↔ (23 : ZMod (23 ^ b)) ^ a ∣ x := by
  constructor
  · intro he
    rw [← ZMod.natCast_zmod_val x] at he ⊢
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at he
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_dvd_cast (α := ZMod (23 ^ b)) he)
  · rintro ⟨y,hy⟩
    rw [hy, map_mul, map_pow, map_ofNat]
    have hz : (23 : ZMod (23 ^ a)) ^ a = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (23 ^ a)
    rw [hz, zero_mul]

/-- Projection from coefficient level b to level a. -/
abbrev level (h : a ≤ b) := i.change (ZMod.castHom (pow_dvd_pow 23 h) (ZMod (23 ^ a)))

theorem level_comp (hab : a ≤ b) (hbc : b ≤ c) :
    (i.level hab).comp (i.level hbc) = i.level (hab.trans hbc) := by
  unfold level
  rw [change_comp, ZMod.castHom_comp]

theorem level_self : i.level (le_refl a) = RingHom.id _ := by
  unfold level
  rw [RingHom.ext_zmod (ZMod.castHom _ _) (RingHom.id _), change_id]

/-- The compatible family of degree-23 equations over all truncated bases. -/
def level_reduction (h : a ≤ b) :
    (chart (i.Q (ZMod (23 ^ b))) i.n ⧸
      Ideal.span {(23 : chart (i.Q (ZMod (23 ^ b))) i.n) ^ a}) ≃+*
      chart (i.Q (ZMod (23 ^ a))) i.n :=
  (Ideal.quotEquivOfEq (by rw [map_pow, map_ofNat])).trans
    (i.reduction _ (ZMod.castHom_surjective (pow_dvd_pow 23 h)) _ (zmod_kernel h))

theorem level_reduction_mk (h : a ≤ b) (z : chart (i.Q (ZMod (23 ^ b))) i.n) :
    i.level_reduction h (Ideal.Quotient.mk _ z) = i.level h z := by
  rw [level_reduction, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, reduction_mk]

end Mathieu.LocalTails.Tail
