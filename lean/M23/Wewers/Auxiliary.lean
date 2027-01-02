import M23.Wewers.TailEquations
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.Finite.Basic

/-!
Reduced auxiliary tails at 23. Over a base ring with coordinate v take
x^11 = v and y^23 - y = u x^m. For a new tail the coefficient u = v + w
allows a lower term of the same character. These are residue covers.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Auxiliary
open Polynomial AdjoinRoot
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem etale_of_derivative {R : Type} [CommRing R] (f : Polynomial R) (mon : f.Monic)
    (hf : IsUnit (aeval (root f) f.derivative)) : Algebra.Etale R (AdjoinRoot f) := by
  let P : StandardEtalePair R := ⟨f,mon,f.derivative,1,0,1,by simp⟩
  have hm : P.HasMap (root f) := ⟨by change aeval (root f) f = 0; rw [aeval_eq, mk_self],hf⟩
  let F := P.lift (root f) hm
  have hz : f.eval₂ (Algebra.ofId R P.Ring) P.X = 0 := P.hasMap_X.1
  let G := liftAlgHom f (Algebra.ofId R P.Ring) P.X hz
  refine Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom F G ?_ ?_)
  · apply AdjoinRoot.algHom_ext
    simp only [F,G,AlgHom.comp_apply,liftAlgHom_root,StandardEtalePair.lift_X,AlgHom.id_apply]
  · apply P.hom_ext
    simp only [F,G,AlgHom.comp_apply,liftAlgHom_root,StandardEtalePair.lift_X,AlgHom.id_apply]

variable {R : Type} [CommRing R] (v u : R) (m : ℕ)
abbrev cyclicPoly : R[X] := X ^ 11 - C v
abbrev Cyclic := AdjoinRoot (cyclicPoly v)
abbrev x₀ : Cyclic v := root (cyclicPoly v)
abbrev asPoly : (Cyclic v)[X] := X ^ 23 - X - C (of (cyclicPoly v) u * x₀ v ^ m)
abbrev Cover := AdjoinRoot (asPoly v u m)
abbrev x : Cover v u m := of (asPoly v u m) (x₀ v)
abbrev y : Cover v u m := root (asPoly v u m)

theorem cyclic_monic : (cyclicPoly v).Monic := monic_X_pow_sub_C _ (by decide)

theorem cyclic_eq : x₀ v ^ 11 = of (cyclicPoly v) v := by
  have h := eval₂_root (cyclicPoly v)
  simp only [cyclicPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

theorem x_eq : x v u m ^ 11 = algebraMap R (Cover v u m) v := by
  unfold x
  rw [← map_pow, cyclic_eq]
  rfl

theorem y_eq : y v u m ^ 23 - y v u m = algebraMap R (Cover v u m) u * x v u m ^ m := by
  have h : y v u m ^ 23 - y v u m = of (asPoly v u m) (of (cyclicPoly v) u * x₀ v ^ m) := by
    have h' := eval₂_root (asPoly v u m)
    simp only [asPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h'
    exact h'
  rw [h, map_mul, map_pow]
  rfl

variable [Nontrivial R]

theorem cyclic_degree : (cyclicPoly v).natDegree = 11 := natDegree_X_pow_sub_C _

instance cyclic_nontrivial : Nontrivial (Cyclic v) :=
  (nontrivial_iff_of_monic (cyclic_monic v)).mpr
    (natDegree_pos_iff_degree_pos.mp (by rw [cyclic_degree]; decide))

theorem as_monic : (asPoly v u m).Monic := by
  apply Monic.sub_of_left
  · apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast (by decide : 1 < 23)
  · apply lt_of_le_of_lt degree_C_le
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_X_pow_sub_X (by decide : 1 < 23)]
    decide

theorem as_degree : (asPoly v u m).natDegree = 23 := by
  rw [asPoly, natDegree_sub_C, natDegree_X_pow_sub_X (by decide : 1 < 23)]

instance tail_nontrivial : Nontrivial (Cover v u m) :=
  (nontrivial_iff_of_monic (as_monic v u m)).mpr
    (natDegree_pos_iff_degree_pos.mp (by rw [as_degree]; decide))

theorem degree : Module.Finite R (Cover v u m) ∧ Module.Free R (Cover v u m) ∧
    Module.finrank R (Cover v u m) = 253 := by
  have := (cyclic_monic v).finite_adjoinRoot
  have := (cyclic_monic v).free_adjoinRoot
  have := (as_monic v u m).finite_adjoinRoot
  have := (as_monic v u m).free_adjoinRoot
  refine ⟨Module.Finite.trans (Cyclic v) _, Module.Free.trans (S := Cyclic v), ?_⟩
  rw [← Module.finrank_mul_finrank R (Cyclic v) (Cover v u m),
    (powerBasis' (cyclic_monic v)).finrank, (powerBasis' (as_monic v u m)).finrank]
  change (cyclicPoly v).natDegree * (asPoly v u m).natDegree = 253
  rw [cyclic_degree, as_degree]

variable [CharP R 23]
abbrev scalar : ZMod 23 →+* Cover v u m :=
  (algebraMap R (Cover v u m)).comp (ZMod.castHom (dvd_refl 23) R)

private theorem charC : CharP (Cyclic v) 23 :=
  CharP.of_ringHom_of_ne_zero ((of (cyclicPoly v)).comp
    (ZMod.castHom (dvd_refl 23) R)) 23 (by decide)

private theorem charT : CharP (Cover v u m) 23 :=
  CharP.of_ringHom_of_ne_zero ((algebraMap R (Cover v u m)).comp
    (ZMod.castHom (dvd_refl 23) R)) 23 (by decide)

theorem as_etale : Algebra.Etale (Cyclic v) (Cover v u m) := by
  have := charC v
  apply etale_of_derivative _ (as_monic v u m)
  rw [asPoly, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    CharP.cast_eq_zero (Cyclic v) 23, map_zero, zero_mul, zero_sub, sub_zero, map_neg, map_one]
  exact isUnit_one.neg

theorem etale (hv : IsUnit v) : Algebra.Etale R (Cover v u m) := by
  have hu : IsUnit (x₀ v) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ (by decide : (11:ℕ) ≠ 0))
    rw [cyclic_eq]
    exact hv.map _
  have he : Algebra.Etale R (Cyclic v) := by
    apply etale_of_derivative _ (cyclic_monic v)
    rw [cyclicPoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      map_mul, map_pow, aeval_C, aeval_X]
    apply IsUnit.mul _ (hu.pow _)
    have h := (show IsUnit ((11:ℕ) : ZMod 23) from isUnit_iff_ne_zero.mpr (by decide))
    apply IsUnit.map
    simpa only [map_natCast] using h.map (ZMod.castHom (dvd_refl 23) R)
  have := as_etale v u m
  exact Algebra.Etale.comp R (Cyclic v) _

/-- Generator of the order-eleven subgroup of the multiplicative residue field. -/
def zeta (i : Fin 11) : ZMod 23 := 2 ^ i.val
theorem zeta_pow : ∀ i, zeta i ^ 11 = 1 := by decide +kernel
theorem zeta_add : ∀ i j, zeta (i+j) = zeta i * zeta j := by decide +kernel
theorem zeta_injective : Function.Injective zeta := by
  intro i j
  exact (show ∀ i j, zeta i = zeta j → i = j by decide +kernel) i j

local notation "B" => Cover v u m
local notation "s" => scalar v u m
local notation "ξ" => x v u m
local notation "η" => y v u m

private def rotate (i : Fin 11) : Cyclic v →ₐ[R] B :=
  liftAlgHom (cyclicPoly v) (Algebra.ofId R B) (s (zeta i) * ξ) (by
    simp only [cyclicPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [mul_pow, ← map_pow, zeta_pow, map_one, one_mul, x_eq]
    exact sub_self _)

omit [Nontrivial R] in
private theorem rotate_x (i : Fin 11) : rotate v u m i (x₀ v) = s (zeta i) * ξ :=
  liftAlgHom_root _ _ _ _

omit [Nontrivial R] in
private theorem scalar_char (a : ZMod 23) : s a ^ 23 = s a := by
  rw [← map_pow, ZMod.pow_card]

/-- The affine substitutions commute with projection to the base v. -/
def deckMap (i : Fin 11) (b : ZMod 23) : B →ₐ[R] B :=
  liftAlgHom (asPoly v u m) (rotate v u m i) (s (zeta i ^ m) * η + s b) (by
    have := charT v u m
    simp only [asPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [add_pow_char, mul_pow, scalar_char, scalar_char]
    change _ - rotate v u m i (algebraMap R (Cyclic v) u * x₀ v ^ m) = 0
    rw [map_mul, AlgHom.commutes, map_pow (rotate v u m i), rotate_x, mul_pow, ← map_pow]
    linear_combination s (zeta i ^ m) * y_eq v u m)

theorem deck_x (i : Fin 11) (b : ZMod 23) : deckMap v u m i b ξ = s (zeta i) * ξ := by
  unfold x deckMap
  rw [liftAlgHom_of, rotate_x]

theorem deck_y (i : Fin 11) (b : ZMod 23) :
    deckMap v u m i b η = s (zeta i ^ m) * η + s b := liftAlgHom_root _ _ _ _

private theorem deck_s (i : Fin 11) (b a : ZMod 23) : deckMap v u m i b (s a) = s a :=
  (deckMap v u m i b).commutes _

omit [Nontrivial R] [CharP R 23] in
private theorem ext_xy (F G : B →ₐ[R] B) (hx : F ξ = G ξ) (hy : F η = G η) : F = G :=
  algHom_ext' (algHom_ext hx) hy

theorem deck_id : deckMap v u m 0 0 = AlgHom.id R B := by
  apply ext_xy
  · rw [deck_x, show zeta 0 = 1 by decide, map_one, one_mul]
    rfl
  · rw [deck_y, show zeta 0 = 1 by decide, one_pow, map_one, one_mul, map_zero, add_zero]
    rfl

theorem deck_comp (i j : Fin 11) (b c : ZMod 23) :
    (deckMap v u m i b).comp (deckMap v u m j c) =
    deckMap v u m (i+j) (zeta j ^ m * b + c) := by
  apply ext_xy
  · rw [AlgHom.comp_apply, deck_x, map_mul, deck_s, deck_x, deck_x, zeta_add, map_mul]
    ring
  · rw [AlgHom.comp_apply, deck_y, map_add, map_mul, deck_s, deck_y, deck_s, deck_y,
      zeta_add, mul_pow, map_mul, map_add, map_mul]
    ring

private theorem inverse_bias (i : Fin 11) (b : ZMod 23) :
    zeta i ^ m * (-(zeta (-i) ^ m * b)) + b = 0 := by
  rw [mul_neg, ← mul_assoc, ← mul_pow, ← zeta_add, add_neg_cancel,
    show zeta 0 = 1 by decide, one_pow, one_mul, neg_add_cancel]

def deck (i : Fin 11) (b : ZMod 23) : B ≃ₐ[R] B :=
  AlgEquiv.ofAlgHom (deckMap v u m i b)
    (deckMap v u m (-i) (-(zeta (-i) ^ m * b)))
    (by rw [deck_comp, add_neg_cancel, add_neg_cancel, deck_id])
    (by rw [deck_comp, neg_add_cancel, inverse_bias, deck_id])

theorem deck_mul (i j : Fin 11) (b c : ZMod 23) :
    deck v u m i b * deck v u m j c = deck v u m (i+j) (zeta j ^ m * b + c) :=
  AlgEquiv.ext fun a => AlgHom.congr_fun (deck_comp v u m i j b c) a

abbrev parametrization (d : Fin 11 × ZMod 23) := deck v u m d.1 d.2

theorem deck_injective : Function.Injective (parametrization v u m) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have eq (a : B) : deckMap v u m i b a = deckMap v u m j c a :=
    congrArg (fun σ : B ≃ₐ[R] B => σ a) he
  have ex := eq ξ
  rw [deck_x, deck_x] at ex
  have ij : i = j := by
    by_contra h
    have hu : zeta i - zeta j ≠ 0 := sub_ne_zero.mpr (fun e => h (zeta_injective e))
    have su := (isUnit_iff_ne_zero.mpr hu).map (s)
    have hzero : ξ = 0 := by
      apply su.mul_left_cancel
      rw [map_sub, sub_mul, ex, sub_self, mul_zero]
    have hi := of.injective_of_monic_of_degree_pos (as_monic v u m)
      (natDegree_pos_iff_degree_pos.mp (by rw [as_degree]; decide))
    have hz : x₀ v = 0 := hi (hzero.trans (map_zero _).symm)
    exact mk_ne_zero_of_natDegree_lt (cyclic_monic v) X_ne_zero
      (by rw [natDegree_X,cyclic_degree]; decide) hz
  subst j
  have ey := eq η
  rw [deck_y, deck_y, add_right_inj] at ey
  rw [(s).injective ey]

def group : Subgroup (B ≃ₐ[R] B) where
  carrier := Set.range (parametrization v u m)
  one_mem' := ⟨(0,0), AlgEquiv.ext fun a => AlgHom.congr_fun (deck_id v u m) a⟩
  mul_mem' := by
    rintro _ _ ⟨⟨i,b⟩,rfl⟩ ⟨⟨j,c⟩,rfl⟩
    exact ⟨(i+j,zeta j ^ m * b + c),(deck_mul v u m i j b c).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨i,b⟩,rfl⟩
    exact ⟨(-i,-(zeta (-i) ^ m * b)), AlgEquiv.ext fun _ => rfl⟩

theorem card_group : Nat.card (group v u m) = 253 := by
  let e := Equiv.ofInjective (parametrization v u m) (deck_injective v u m)
  exact (Nat.card_congr e.symm).trans (by rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod])

section Fibres
variable {L : Type} [Field L] [Algebra R L]

omit [Nontrivial R] [CharP R 23] in
/-- Actual solutions of the two equations determine points on the cover. -/
theorem point_of_solution {L : Type} [CommRing L] [Algebra R L] (a b : L) (ha : a ^ 11 = algebraMap R L v)
    (hb : b ^ 23 - b = algebraMap R L u * a ^ m) :
    ∃ p : B →ₐ[R] L, p ξ = a ∧ p η = b := by
  let p := liftAlgHom (cyclicPoly v) (Algebra.ofId R L) a (by
    simp only [cyclicPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr ha)
  have hp : p (x₀ v) = a := liftAlgHom_root _ _ _ _
  let q := liftAlgHom (asPoly v u m) p b (by
    simp only [asPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change _ - p (algebraMap R (Cyclic v) u * x₀ v ^ m) = 0
    rw [map_mul, AlgHom.commutes, map_pow, hp, hb, sub_self])
  exact ⟨q, (liftAlgHom_of _ _ _ _ _).trans hp, liftAlgHom_root _ _ _ _⟩

omit [Nontrivial R] [CharP R 23] in
theorem point_exists (L : Type) [Field L] [Algebra R L] [IsAlgClosed L] :
    Nonempty (B →ₐ[R] L) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R L v) (by decide : 0 < 11)
  let p := X ^ 23 - X - C (algebraMap R L u * a ^ m)
  have hp : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos]
    unfold p
    rw [natDegree_sub_C, natDegree_X_pow_sub_X (by decide : 1 < 23)]
    decide
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root p hp.ne'
  simp only [p, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb
  exact ⟨(point_of_solution v u m a b ha hb).choose⟩

/-- Every geometric fibre over v ≠ 0 is a torsor for the 253 substitutions. -/
theorem simply_transitive (hv : algebraMap R L v ≠ 0) (p q : B →ₐ[R] L) :
    ∃! d, p.comp (parametrization v u m d).toAlgHom = q := by
  let F (d : Fin 11 × ZMod 23) := p.comp (parametrization v u m d).toAlgHom
  have hx : p ξ ≠ 0 := by
    intro h
    apply hv
    rw [← p.commutes, ← x_eq v u m, map_pow, h, zero_pow (by decide : 11 ≠ 0)]
  have I : Function.Injective (fun z => p (s z)) := (p.toRingHom.comp (s)).injective
  have inj : Function.Injective F := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have eq (a : B) : p (deckMap v u m i b a) = p (deckMap v u m j c a) := AlgHom.congr_fun h a
    have e := eq ξ
    rw [deck_x, deck_x, map_mul, map_mul] at e
    have ij := zeta_injective (I (mul_right_cancel₀ hx e))
    subst j
    have h' := eq η
    rw [deck_y, deck_y, map_add, map_add, add_right_inj] at h'
    rw [I h']
  have := (degree v u m).1
  have := (degree v u m).2.1
  let := Fintype.ofFinite (B →ₐ[R] L)
  have bound := card_algHom_le_finrank R B L
  rw [(degree v u m).2.2, Nat.card_eq_fintype_card] at bound
  have bij : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj, le_antisymm (Fintype.card_le_of_injective F inj) ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact bound
  exact (Function.bijective_iff_existsUnique F).mp bij q

/-- The pointed fibre over zero has exactly the pure rotations as stabilizer. -/
theorem zero_stabilizer (hv : algebraMap R L v = 0) (hm : 0 < m) :
    ∃ p : B →ₐ[R] L, p ξ = 0 ∧ p η = 0 ∧
      ∀ i b, p.comp (deckMap v u m i b) = p ↔ b = 0 := by
  obtain ⟨p,hx,hy⟩ := point_of_solution v u m (0:L) 0
    (by rw [zero_pow (by decide : 11 ≠ 0),hv]) (by simp [hm.ne'])
  refine ⟨p,hx,hy,fun i b => ?_⟩
  constructor
  · intro h
    have e := AlgHom.congr_fun h η
    rw [AlgHom.comp_apply, deck_y, map_add, map_mul, hy, mul_zero, zero_add] at e
    apply (p.toRingHom.comp (s)).injective
    rw [map_zero]
    exact e
  · rintro rfl
    apply AdjoinRoot.algHom_ext'
    · apply AdjoinRoot.algHom_ext
      change p (deckMap v u m i 0 ξ) = p ξ
      rw [deck_x, map_mul, hx, mul_zero]
    · change p (deckMap v u m i 0 η) = p η
      rw [deck_y, map_add, map_mul, hy, mul_zero, map_zero, map_zero, add_zero]

/-- There are precisely 23 distinct points above zero, already rational
over every residue field admitting the given base map. -/
theorem zero_card (hv : algebraMap R L v = 0) (hm : 0 < m) :
    Nat.card (B →ₐ[R] L) = 23 := by
  classical
  have := (degree v u m).1
  have := (degree v u m).2.1
  obtain ⟨p,_,hy,_⟩ := zero_stabilizer v u m hv hm
  apply le_antisymm
  · let f : L[X] := X ^ 23 - X
    have df : f.natDegree = 23 := natDegree_X_pow_sub_X (by decide)
    have hx (q : B →ₐ[R] L) : q ξ = 0 := by
      by_contra h
      apply pow_ne_zero 11 h
      rw [← map_pow, x_eq, AlgHom.commutes, hv]
    have root (q : B →ₐ[R] L) : q η ∈ f.roots.toFinset := by
      have hf : f ≠ 0 := by intro h; rw [h,natDegree_zero] at df; contradiction
      rw [Multiset.mem_toFinset,mem_roots hf]
      simp only [f,IsRoot.def,eval_sub,eval_pow,eval_X]
      rw [← map_pow, ← map_sub, y_eq, map_mul, map_pow, hx, zero_pow hm.ne', mul_zero]
    let F (q : B →ₐ[R] L) : ↥f.roots.toFinset := ⟨q η,root q⟩
    have inj : Function.Injective F := by
      intro q r eq
      exact AdjoinRoot.algHom_ext' (AdjoinRoot.algHom_ext ((hx q).trans (hx r).symm))
        (congrArg Subtype.val eq)
    refine (Nat.card_le_card_of_injective F inj).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← df]
    exact f.roots.toFinset_card_le.trans (card_roots' f)
  · let G := fun b => p.comp (deckMap v u m 0 b)
    have inj : Function.Injective G := by
      intro b c h
      have e : p (deckMap v u m 0 b η) = p (deckMap v u m 0 c η) := AlgHom.congr_fun h η
      rw [deck_y, deck_y, map_add, map_add, add_right_inj] at e
      exact (p.toRingHom.comp (s)).injective e
    simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective G inj
end Fibres

section Models
variable {K : Type} [Field K] (i : Tail) (w : K)

/-- Exponent reduced modulo 11 at the two fresh tails. -/
def character (j : Tail) := j.conductor % 11
def coefficient : K[X] := if i.conductor < 11 then 1 else X + C w
def lower : K := if i.conductor < 11 then 0 else w

abbrev Model := Cover (X : K[X]) (coefficient i w) (character i)
abbrev modelX : Model i w := x (X : K[X]) (coefficient i w) (character i)
abbrev modelY : Model i w := y (X : K[X]) (coefficient i w) (character i)
abbrev modelGroup [CharP K 23] : Subgroup (Model i w ≃ₐ[K[X]] Model i w) :=
  group (X : K[X]) (coefficient i w) (character i)

theorem model_x : modelX i w ^ 11 = algebraMap K[X] (Model i w) X :=
  x_eq _ _ _

private theorem expand {S : Type} [CommRing S] (φ : K[X] →+* S) (a : S) (ha : a^11 = φ X) :
    φ (coefficient i w) * a ^ character i =
      a ^ i.conductor + φ (C (lower i w)) * a ^ (i.conductor - 11) := by
  by_cases h : i.conductor < 11
  · rw [coefficient, ite_eq_left h, lower, ite_eq_left h, map_zero, map_zero, zero_mul,
      add_zero, map_one, one_mul, character, Nat.mod_eq_of_lt h]
  · have he : character i = i.conductor - 11 := by
      cases i <;> revert h <;> decide
    rw [coefficient, ite_eq_right h, lower, ite_eq_right h, map_add, ← ha, add_mul, he,
      ← pow_add, Nat.add_sub_of_le (le_of_not_gt h)]

theorem model_y : modelY i w ^ 23 - modelY i w =
    modelX i w ^ i.conductor + algebraMap K[X] (Model i w) (C (lower i w)) *
      modelX i w ^ (i.conductor - 11) := by
  change y _ _ _ ^ 23 - y _ _ _ = _
  rw [y_eq]
  change algebraMap K[X] (Model i w) (coefficient i w) * modelX i w ^ character i = _
  exact expand i w _ _ (model_x i w)

theorem pure : modelY i (0 : K) ^ 23 - modelY i (0 : K) = modelX i (0 : K) ^ i.conductor := by
  rw [model_y, show lower i (0 : K) = 0 by simp [lower], map_zero, map_zero, zero_mul, add_zero]

/-- In the closed fibre, x is nilpotent of exact order eleven. Evaluate
on the length-eleven test ring with y = -u x^m to detect the tenth power. -/
theorem model_ramification (n : ℕ) :
    algebraMap K[X] (Model i w) X ∣ modelX i w ^ n ↔ 11 ≤ n := by
  constructor
  · intro hd
    by_contra! lt
    let p : K[X] := X ^ 11
    let D := AdjoinRoot p
    let a : D := root p
    let := ((algebraMap K D).comp (evalRingHom 0)).toAlgebra
    have hX : algebraMap K[X] D X = 0 := by
      change algebraMap K D (eval 0 X) = 0
      rw [eval_X, map_zero]
    have ha : a ^ 11 = 0 := by
      change root p ^ 11 = 0
      rw [← mk_X, ← map_pow]
      exact mk_self
    let b := algebraMap K[X] D (coefficient i w) * a ^ character i
    have h : b ^ 23 = 0 := by
      unfold b
      have e : 11 ≤ character i * 23 := by cases i <;> decide
      rw [mul_pow, ← pow_mul, pow_eq_zero_of_le e ha, mul_zero]
    obtain ⟨q,hq,_⟩ := point_of_solution (X:K[X]) (coefficient i w) (character i) a (-b)
      (ha.trans hX.symm) (by change (-b)^23 - -b = b; rw [(by decide : Odd 23).neg_pow,h]; simp)
    have hd' := map_dvd q hd
    rw [AlgHom.commutes, hX, zero_dvd_iff, map_pow, show q (modelX i w) = a from hq] at hd'
    apply mk_ne_zero_of_natDegree_lt (monic_X_pow 11 : p.Monic)
      (pow_ne_zero n X_ne_zero) (by rw [natDegree_X_pow,natDegree_X_pow]; exact lt)
    rw [map_pow, mk_X]
    exact hd'
  · intro hn
    rw [← model_x]
    exact pow_dvd_pow _ hn

variable [CharP K 23]

structure Verified : Prop where
  finite : Module.Finite K[X] (Model i w)
  free : Module.Free K[X] (Model i w)
  rank : Module.finrank K[X] (Model i w) = 253
  base : modelX i w ^ 11 = algebraMap K[X] (Model i w) X
  equation : modelY i w ^ 23 - modelY i w =
    modelX i w ^ i.conductor + algebraMap K[X] (Model i w) (C (lower i w)) *
      modelX i w ^ (i.conductor - 11)
  symmetries : Nat.card (modelGroup i w) = 253
  ramification : ∀ n : ℕ, algebraMap K[X] (Model i w) X ∣ modelX i w ^ n ↔ 11 ≤ n
  closed : ∀ (L : Type) [Field L] [Algebra K[X] L], algebraMap K[X] L X = 0 →
    Nat.card (Model i w →ₐ[K[X]] L) = 23
  geometric : ∀ (L : Type) [Field L] [Algebra K[X] L] [IsAlgClosed L],
    Nonempty (Model i w →ₐ[K[X]] L)
  unbranched : ∀ (L : Type) [Field L] [Algebra K[X] L], algebraMap K[X] L X ≠ 0 →
    ∀ p q : Model i w →ₐ[K[X]] L, ∃! d, p.comp
      (parametrization (X : K[X]) (coefficient i w) (character i) d).toAlgHom = q

theorem model : Verified i w := by
  obtain ⟨hf,hb,hd⟩ := degree (X : K[X]) (coefficient i w) (character i)
  refine ⟨hf,hb,hd,model_x i w,model_y i w,card_group _ _ _,model_ramification i w,?_,?_,?_⟩
  · intro L _ _ hv
    exact zero_card _ _ _ hv (by cases i <;> decide)
  · intro L _ _ _
    exact point_exists _ _ _ _
  · intro L _ _ hv
    exact simply_transitive _ _ _ hv

theorem two_pairs (j : Position) : Verified (Tail.primitive j) (0 : K) ∧
    Verified (Tail.fresh j) w := ⟨model _ _,model _ _⟩
end Models

end Mathieu.LocalTails.Auxiliary
