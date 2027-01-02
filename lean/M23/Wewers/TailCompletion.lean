import M23.Wewers.Tame
import M23.Wewers.TailReduction
import M23.Wewers.Effective

/-!
Coefficient-adic completion of the actual degree-23 tail algebras.
The finite-level comparisons retain the coordinates and the structure
map to the disk. The relevant polynomial variable on the base is T.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Mathieu.LocalTails.Affine AdicCompletion

private theorem dense {R : Type} [CommRing R] (t : R) (n : ℕ) (c : Hat t) :
    ∃ b : R, (inc t t)^n ∣ c - inc t b := by
  obtain ⟨b,u,h⟩ := approximate t n c
  exact ⟨b,u,sub_eq_iff_eq_add'.mpr h⟩

private theorem quotient_completion {R : Type} [CommRing R] (t : R) (n : ℕ) :
    ∃ e : (Hat t ⧸ Ideal.span {(inc t t) ^ n}) ≃+* (R ⧸ Ideal.span {t ^ n}),
      ∀ z : R, e (Ideal.Quotient.mk _ (inc t z)) = Ideal.Quotient.mk _ z := by
  obtain ⟨e,he⟩ := recover_thickening t (Algebra.ofId R (Hat t)) n (dense t n)
    (fun _ h => descend t n h)
  have hi : Ideal.span {(inc t t) ^ n} = Ideal.span {algebraMap R (Hat t) t} ^ n :=
    (Ideal.span_singleton_pow _ _).symm
  have hj : Ideal.span {algebraMap R R t} ^ n = Ideal.span {t ^ n} := by
    rw [Ideal.span_singleton_pow, Algebra.algebraMap_self_apply]
  refine ⟨((Ideal.quotEquivOfEq hi).trans e.symm.toRingEquiv).trans (Ideal.quotEquivOfEq hj), ?_⟩
  intro z
  have hz : e.symm (Ideal.Quotient.mk _ (inc t z)) = Ideal.Quotient.mk _ z :=
    e.symm_apply_eq.mpr (he z).symm
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact (congrArg (Ideal.quotEquivOfEq hj) hz).trans (Ideal.quotEquivOfEq_mk _ _)

variable (i : Tail)
abbrev Completed := Hat (23 : i.Source ℤ)
abbrev includeSource := inc (23 : i.Source ℤ)
abbrev CompletedLevel (n : ℕ) := i.Completed ⧸ Ideal.span {(23 : i.Completed) ^ n}

private theorem castKer (n : ℕ) (x : ℤ) :
    Int.castRingHom (ZMod (23 ^ n)) x = 0 ↔ (23 : ℤ) ^ n ∣ x := by
  change (x : ZMod (23 ^ n)) = 0 ↔ _
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.intCast_zmod_eq_zero_iff_dvd x (23 ^ n)

/-- Reduction is the given coefficient change on every integral section. -/
theorem complete_level (n : ℕ) :
    ∃ e : i.CompletedLevel n ≃+* i.Source (ZMod (23 ^ n)),
      ∀ z : i.Source ℤ, e (Ideal.Quotient.mk _ (i.includeSource z)) =
        i.change (Int.castRingHom (ZMod (23 ^ n))) z := by
  obtain ⟨e,he⟩ := quotient_completion (23 : i.Source ℤ) n
  have hi : Ideal.span {(23 : i.Completed) ^ n} =
      Ideal.span {i.includeSource 23 ^ n} := by rw [map_ofNat]
  have hj : Ideal.span {(23 : i.Source ℤ) ^ n} =
      Ideal.span {algebraMap ℤ (i.Source ℤ) ((23 : ℤ) ^ n)} := by rw [map_pow, map_ofNat]
  let r := i.reduction (Int.castRingHom (ZMod (23 ^ n))) ZMod.intCast_surjective _
    (castKer n)
  refine ⟨(((Ideal.quotEquivOfEq hi).trans e).trans (Ideal.quotEquivOfEq hj)).trans r, ?_⟩
  intro z
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    he, Ideal.quotEquivOfEq_mk]
  exact i.reduction_mk _ _ _ _ _

def completedReduction (n : ℕ) : i.CompletedLevel n ≃+* i.Source (ZMod (23 ^ n)) :=
  (i.complete_level n).choose

theorem completedReduction_mk (n : ℕ) (z : i.Source ℤ) :
    i.completedReduction n (Ideal.Quotient.mk _ (i.includeSource z)) =
        i.change (Int.castRingHom (ZMod (23 ^ n))) z :=
  (i.complete_level n).choose_spec z

theorem completed_coordinates (n : ℕ) :
    let send := fun z => i.completedReduction n (Ideal.Quotient.mk _ (i.includeSource z))
    send (i.coeff ℤ X) = i.coeff (ZMod (23 ^ n)) X ∧
    send (i.radical ℤ) = i.radical (ZMod (23 ^ n)) ∧
    send (i.target ℤ) = i.target (ZMod (23 ^ n)) := by
  dsimp only
  rw [completedReduction_mk, completedReduction_mk, completedReduction_mk]
  exact ⟨by rw [coeff,change_inc,Polynomial.map_X],change_y _ _,change_parameter _ _⟩

private theorem complete_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (t : R) :
    ∃ F : Hat t →ₐ[R] Hat (algebraMap R S t),
      ∀ r, F (inc t r) = inc (algebraMap R S t) (algebraMap R S r) := by
  let I := Ideal.span {t}
  let J := Ideal.span {algebraMap R S t}
  let q (n : ℕ) := (Ideal.Quotient.mkₐ R (J ^ n)).comp (Algebra.ofId R S)
  have vanish (n : ℕ) (r : R) (hr : r ∈ I ^ n) : q n r = 0 := by
    change Ideal.Quotient.mk (J ^ n) (algebraMap R S r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    unfold J
    unfold I at hr
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr ⊢
    simpa only [map_pow] using map_dvd (algebraMap R S) hr
  let f (n : ℕ) := (Ideal.Quotient.liftₐ (I ^ n) (q n) (vanish n)).comp (evalₐ I n)
  have eq (n : ℕ) (r : R) : f n (inc t r) = Ideal.Quotient.mk (J ^ n) (algebraMap R S r) :=
    (f n).commutes r
  have zero (n : ℕ) : f n (inc t t) ^ n = 0 := by
    rw [eq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    unfold J
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have coh : ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorₐ R (show J ^ n ≤ J ^ m from Ideal.pow_le_pow_right h)).comp
        (f n) = f m := by
    intro m n h
    apply AlgHom.ext
    intro x
    obtain ⟨r,u,hr⟩ := approximate t n x
    rw [AlgHom.comp_apply, hr, map_add, map_mul, map_pow, zero, zero_mul, add_zero,
      map_add (f m), map_mul, map_pow, pow_eq_zero_of_le h (zero m), zero_mul, add_zero,
      eq, eq]
    rfl
  exact ⟨AdicCompletion.liftAlgHom J f coh,fun r => (AdicCompletion.liftAlgHom J f coh).commutes r⟩

private theorem complete_basis {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] (t : R) (b : Module.Basis (Fin 23) R S) :
    ∃ F : Hat t →+* Hat (algebraMap R S t),
      (∀ r, F (inc t r) = inc (algebraMap R S t) (algebraMap R S r)) ∧
      letI := F.toAlgebra
      Nonempty (Module.Basis (Fin 23) (Hat t) (Hat (algebraMap R S t))) := by
  let a := algebraMap R S t
  obtain ⟨F,hF⟩ := complete_map (S := S) t
  refine ⟨F.toRingHom,hF,?_⟩
  let := F.toRingHom.toAlgebra
  have := Module.Finite.of_basis b
  have : IsScalarTower R (Hat t) (Hat a) :=
    IsScalarTower.of_algebraMap_eq fun r => (F.commutes r).symm
  have : IsAdicComplete (Ideal.span {algebraMap R (Hat a) t}) (Hat a) := by
    have h := (IsAdicComplete.map_algebraMap_iff (S := Hat a) (Ideal.span {a}) (Hat a)).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton a))
    rw [Ideal.map_span, Set.image_singleton] at h
    exact h
  obtain ⟨e,_⟩ := recover_tensor t (IsScalarTower.toAlgHom R S (Hat a)) (dense a)
    (fun n _ h => descend a n h)
  exact ⟨(b.baseChange (Hat t)).map e.toLinearEquiv⟩

abbrev Disk := Hat (23 : ℤ[X])

/-- Complete over the disk coordinate T, using the module structure
from T ↦ y H(x). The ring also carries an unrelated x-algebra structure. -/
theorem completed_basis :
    ∃ F : Disk →+* i.Completed,
      (∀ p : ℤ[X], F (inc 23 p) = i.includeSource (aeval (i.target ℤ) p)) ∧
      letI := F.toAlgebra
      Nonempty (Module.Basis (Fin 23) Disk i.Completed) := by
  let := TailBasis.cover (i.Q ℤ) (i.H ℤ) i.n
  have hb : Nonempty (Module.Basis (Fin 23) ℤ[X] (i.Source ℤ)) := i.basis ℤ
  obtain ⟨b⟩ := hb
  have h := complete_basis (23 : ℤ[X]) b
  rw [map_ofNat] at h
  exact h

def completedMap : Disk →+* i.Completed := i.completed_basis.choose

theorem completedMap_target :
    i.completedMap (inc 23 X) = i.includeSource (i.target ℤ) := by
  have h := i.completed_basis.choose_spec.1 X
  rw [aeval_X] at h
  exact h

theorem completedMap_basis :
    letI := i.completedMap.toAlgebra
    Nonempty (Module.Basis (Fin 23) Disk i.Completed) := i.completed_basis.choose_spec.2

theorem complete_source : IsAdicComplete (Ideal.span {(23 : i.Completed)}) i.Completed := by
  have h := (IsAdicComplete.map_algebraMap_iff (S := i.Completed)
    (Ideal.span {(23 : i.Source ℤ)}) i.Completed).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (23 : i.Source ℤ)))
  rw [Ideal.map_span, Set.image_singleton, map_ofNat] at h
  exact h

/-- All reductions commute with the coefficient transition maps. -/
theorem completed_transition {a b : ℕ} (hab : a ≤ b) (z : i.CompletedLevel b) :
    i.completedReduction a (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (23 : i.Completed) hab)) z) =
      i.level hab (i.completedReduction b z) := by
  obtain ⟨w,hw⟩ := i.change_surjective (Int.castRingHom (ZMod (23 ^ b)))
    ZMod.intCast_surjective (i.completedReduction b z)
  have e : z = Ideal.Quotient.mk _ (i.includeSource w) :=
    (i.completedReduction b).injective (hw.symm.trans (i.completedReduction_mk b w).symm)
  rw [e, Ideal.Quotient.factor_mk, completedReduction_mk, completedReduction_mk]
  unfold level
  rw [← RingHom.comp_apply, change_comp]
  congr 2
  exact Subsingleton.elim _ _

/-- The completed source has no 23-torsion. -/
theorem completed_regular : IsLeftRegular (23 : i.Completed) := by
  have reg : IsLeftRegular (23 : i.Source ℤ) := by
    let := TailBasis.cover (i.Q ℤ) (i.H ℤ) i.n
    have hb : Nonempty (Module.Basis (Fin 23) ℤ[X] (i.Source ℤ)) := i.basis ℤ
    obtain ⟨b⟩ := hb
    have := Module.Free.of_basis b
    intro x y h
    apply smul_right_injective (i.Source ℤ) (by norm_num : (23 : ℤ[X]) ≠ 0)
    simpa only [Algebra.smul_def, map_ofNat] using h
  have h := Mathieu.LocalTails.Affine.regular _ reg
  rwa [map_ofNat] at h

theorem completed_nontrivial : Nontrivial i.Completed := by
  have : Nontrivial (i.Source (ZMod (23 ^ 1))) := by
    rw [pow_one]
    have : Nontrivial (ZMod 23) := ⟨0,1,by decide⟩
    have hn : 0 < i.n := by cases i <;> decide
    apply (AdjoinRoot.nontrivial_iff_of_monic (monic_X_pow_sub_C _ hn.ne')).mpr
    rw [degree_X_pow_sub_C hn]
    exact WithBot.coe_lt_coe.mpr hn
  have := (i.completedReduction 1).symm.injective.nontrivial
  exact (Ideal.Quotient.mk_surjective (I := Ideal.span {(23 : i.Completed) ^ 1})).nontrivial

end Mathieu.LocalTails.Tail
