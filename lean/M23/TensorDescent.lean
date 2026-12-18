/- Generic part of the five-slot certificate. This separates the
   interpolation argument from the computation of the Taylor moments. -/
import M23.LocalTails
import Mathlib.LinearAlgebra.Vandermonde

namespace Mathieu.LocalTails
open M23.Kit Polynomial

abbrev Tuple5 := Fin 5 → Fin 23
def labels (v : Tuple5) := Finset.univ.image v
def incident (v : Tuple5) : Prop := ∃ H, IsHeptad H ∧ labels v ⊆ H

open Classical in
noncomputable def containing (v : Tuple5) :=
  Finset.univ.filter fun H => IsHeptad H ∧ labels v ⊆ H

theorem mem_containing (v : Tuple5) (H : Finset (Fin 23)) :
    H ∈ containing v ↔ IsHeptad H ∧ labels v ⊆ H := by
  classical
  simp [containing]

theorem singleton (v : Tuple5) (h : (labels v).card = 5) (a : incident v) :
    ∃ H, containing v = {H} := by
  obtain ⟨H,hH,hs⟩ := a
  refine ⟨H, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(mem_containing _ _).mpr ⟨hH,hs⟩, ?_⟩⟩
  intro J hJ
  obtain ⟨hj,sub⟩ := (mem_containing v J).mp hJ
  by_contra ne
  have le := Finset.card_le_card (Finset.subset_inter sub hs)
  have b := heptad_inter hj hH ne
  omega

/-- The weighted remainder in s = t - t₀ vanishes if its first eleven
coefficients vanish. The bound includes the weight-ten Vandermonde. -/
theorem jet_zero {k : Type*} [Field k] (p : k[X])
    (weight : 23 * p.natDegree ≤ 230) (jet : X^11 ∣ p) : p = 0 := by
  by_contra h
  have le := (monic_X_pow 11).natDegree_le_of_dvd h jet
  rw [natDegree_X_pow] at le
  omega

/-- Invert the five independent Vandermonde factors over a ring,
including the nonreduced ring of truncated Taylor series. -/
theorem split_eval {A : Type} [CommRing A] (r : Fin 23 → A)
    (sep : ∀ i j, i ≠ j → IsUnit (r j - r i)) :
    Function.Injective (fun c : Tuple5 → A => fun v : Tuple5 =>
      ∑ e, c e * ∏ i, r (v i) ^ (e i).val) := by
  let V := Matrix.vandermonde r
  have prodUnit (s : Finset (Fin 23)) (f : Fin 23 → A)
      (h : ∀ x ∈ s, IsUnit (f x)) : IsUnit (∏ x ∈ s, f x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  have unit : IsUnit V.det := by
    rw [show V = Matrix.vandermonde r from rfl, Matrix.det_vandermonde]
    exact prodUnit _ _ fun i _ => prodUnit _ _ fun j hj => sep i j (Finset.mem_Ioi.mp hj).ne
  let dual (d v : Tuple5) := ∏ i, V⁻¹ (d i) (v i)
  have orth (d e : Tuple5) :
      (∑ v : Tuple5, dual d v * ∏ i, r (v i) ^ (e i).val) =
        if d = e then 1 else 0 := by
    have eq := Fintype.prod_sum (κ := fun _ : Fin 5 => Fin 23)
      (fun i j => V⁻¹ (d i) j * V j (e i))
    simp only [← Matrix.mul_apply, Matrix.nonsing_inv_mul V unit, Matrix.one_apply,
      Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.prod_mul_distrib]
    rfl
  have recover (c : Tuple5 → A) (d : Tuple5) :
      (∑ v : Tuple5, dual d v * ∑ e, c e * ∏ i, r (v i) ^ (e i).val) = c d := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (dual d _) (c _), ← Finset.mul_sum, orth]
    simp
  intro a b h
  funext d
  exact (recover a d).symm.trans ((congrArg (fun f : Tuple5 → A =>
    ∑ v, dual d v * f v) h).trans (recover b d))

open Classical in
noncomputable def design : Finset (Finset (Fin 23)) := Finset.univ.filter IsHeptad

/-- Divided differences evaluated in the truncated ring. Only differences
between distinct roots need be units. -/
theorem projector {A : Type} [CommRing A] (r : Fin 23 → A)
    (sep : ∀ i j, i ≠ j → IsUnit (r j - r i))
    (F : A[X]) (L : Fin 23 → A[X]) (factor : ∀ i, F = (X - C (r i)) * L i)
    (i j : Fin 23) :
    (L j).eval (r i) = if j = i then (derivative F).eval (r i) else 0 := by
  split
  · subst j
    rw [factor i, derivative_mul]
    simp
  · rename_i ne
    apply (sep j i ne).mul_right_eq_zero.mp
    have h : F.eval (r i) = 0 := by rw [factor i]; simp
    rw [factor j, eval_mul, eval_sub, eval_X, eval_C] at h
    exact h

/-- R is the domain of formal root evaluations, A its order-ten
truncation. The coefficient index also runs over five-tuples of
exponents. The split evaluation lemma applies to all tuples,
including repeats. -/
structure Interpolation (k R A : Type) [Field k] [CommRing R] [IsDomain R] [CommRing A] where
  truncate : R →+* A
  parameter : k[X] →+* R
  kernel : ∀ p, truncate (parameter p) = 0 → X^11 ∣ p
  root : Fin 23 → R
  sep : ∀ i j, i ≠ j → IsUnit (truncate (root j) - truncate (root i))
  B : Tuple5 → R
  D : Tuple5 → R
  delta : Tuple5 → R
  distinct : ∀ v, (labels v).card = 5 → delta v ≠ 0 ∧ truncate (D v) ≠ 0
  repeats : ∀ v, (labels v).card ≠ 5 → delta v = 0
  F : A[X]
  L : Fin 23 → A[X]
  factor : ∀ i, F = (X - C (truncate (root i))) * L i
  denominator : ∀ v, truncate (D v) = ∏ i, (derivative F).eval (truncate (root (v i)))
  tensor : ∀ v, truncate (B v) =
    ∑ H ∈ design, ∏ i, ∑ j ∈ H, (L j).eval (truncate (root (v i)))
  coeff : Tuple5 → k[X]
  weight : ∀ e, 23 * (coeff e).natDegree ≤ 230
  remainder : ∀ v, (∑ e, parameter (coeff e) * ∏ i, root (v i) ^ (e i).val) =
    delta v * B v * (B v - D v)

namespace Interpolation
variable {k R A : Type} [Field k] [CommRing R] [IsDomain R] [CommRing A]
    (T : Interpolation k R A)

theorem evaluation (v : Tuple5) :
    T.truncate (T.B v) = ∑ _ ∈ containing v, T.truncate (T.D v) := by
  classical
  have h : containing v = design.filter (fun H => labels v ⊆ H) := by
    ext H
    simp [mem_containing, design]
  rw [T.tensor, h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro H _
  simp_rw [projector _ T.sep T.F T.L T.factor, Finset.sum_ite_eq']
  simp only [Finset.prod_ite_zero, T.denominator, labels, Finset.image_subset_iff]
  split <;> simp_all only

theorem yes (v : Tuple5) (h : (labels v).card = 5) (a : incident v) :
    T.truncate (T.B v) = T.truncate (T.D v) := by
  obtain ⟨H,hH⟩ := singleton v h a
  rw [T.evaluation v, hH, Finset.sum_singleton]

theorem no (v : Tuple5) (a : ¬incident v) :
    T.truncate (T.B v) = 0 := by
  have e : containing v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun H hH => a ⟨H,(mem_containing v H).mp hH⟩
  rw [T.evaluation v, e, Finset.sum_empty]

theorem vanishes (e : Tuple5) : T.coeff e = 0 := by
  apply jet_zero _ (T.weight e)
  apply T.kernel
  suffices (fun i => T.truncate (T.parameter (T.coeff i))) = (fun _ => (0 : A)) from
    congrFun this e
  apply split_eval (fun j => T.truncate (T.root j)) T.sep
  funext v
  change (∑ i, T.truncate (T.parameter (T.coeff i)) * (∏ j, T.truncate (T.root (v j)) ^ (i j).val)) =
    ∑ i : Tuple5, (0 : A) * (∏ j, T.truncate (T.root (v j)) ^ (i j).val)
  simp only [← map_pow, ← map_prod, ← map_mul, ← map_sum, T.remainder, zero_mul, Finset.sum_const_zero]
  by_cases h : (labels v).card = 5
  · rw [map_mul, map_mul, map_sub]
    by_cases g : incident v
    · rw [T.yes v h g, sub_self, mul_zero]
    · rw [T.no v g, mul_zero, zero_mul]
  · rw [T.repeats v h, zero_mul, zero_mul, map_zero]

theorem detects (v : Tuple5) (h : (labels v).card = 5) :
    incident v ↔ T.B v ≠ 0 := by
  obtain ⟨d,u⟩ := T.distinct v h
  constructor
  · intro a b
    exact u ((T.yes v h a).symm.trans (by rw [b, map_zero]))
  intro b
  by_contra a
  have z := (T.remainder v).symm
  simp only [T.vanishes, map_zero, zero_mul, Finset.sum_const_zero] at z
  have bd := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero d b))
  exact u (bd ▸ T.no v a : T.truncate (T.D v) = 0)

theorem preservesFive (σ : P23)
    (equivariant : ∀ v, T.B v ≠ 0 → T.B (σ ∘ v) ≠ 0) : respectsFive σ := by
  intro s hs h
  let e := (Finset.equivFinOfCardEq hs).symm
  let v : Tuple5 := fun i => (e i).val
  have hv : labels v = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  have hw : labels (σ ∘ v) = s.image σ := by rw [← hv, labels, labels, Finset.image_image]
  have a : incident v := by unfold incident; rwa [hv]
  have b := equivariant v ((T.detects v (by rw [hv,hs])).mp a)
  have c := (T.detects (σ ∘ v) (by rw [hw, Finset.card_image_of_injective _ σ.injective, hs])).mpr b
  unfold incident at c
  rwa [hw] at c

theorem group {H : Subgroup P23}
    {L : Type} [Field L] (embed : R →+* L) (inj : Function.Injective embed)
    (action : ∀ σ ∈ H, ∃ g : L ≃+* L, ∀ v, g (embed (T.B v)) = embed (T.B (σ ∘ v)))
    (tr : ∀ i : Fin 23, ∃ σ ∈ H, σ 0 = i)
    {x : P23} (hx : x ∈ H) (ord : x ^ 253 ≠ 1) : H = M23 := by
  apply monodromy _ tr hx ord
  intro σ h
  obtain ⟨g,hg⟩ := action σ h
  apply T.preservesFive
  intro v b
  rw [← map_ne_zero_iff embed inj, ← hg, map_ne_zero_iff g g.injective,
    map_ne_zero_iff embed inj]
  exact b

end Interpolation
end Mathieu.LocalTails
