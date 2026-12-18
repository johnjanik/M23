import M23.WeightedReduction

/- Build the generic detector from bounded Taylor moments, using the
   one-variable divided difference expansion in each slot. -/
namespace Mathieu.LocalTails
open Polynomial M23.Kit
noncomputable section

structure MomentJets (k R A : Type) [Field k] [CommRing R] [IsDomain R] [CommRing A] where
  p : k[X] →+* R
  r : Fin 23 → R
  rel : Relation p r
  cut : R →+* A
  kernel : ∀ a, cut (p a) = 0 → X^11 ∣ a
  sep : ∀ i j, i ≠ j → IsUnit (cut (r j) - cut (r i))
  F : A[X]
  L : Fin 23 → A[X]
  factor : ∀ i, F = (X - C (cut (r i))) * L i
  slope : k[X]
  slopeDeg : slope.natDegree ≤ 22
  slopeEval : ∀ i, cut (slope.eval₂ (p.comp C) (r i)) = (derivative F).eval (cut (r i))
  simple : ∀ i, IsUnit ((derivative F).eval (cut (r i)))
  layer : Fin 23 → k[X]
  deg : ∀ j, (layer j).natDegree ≤ 22 - j.val
  expand : ∀ i j, (L j).eval (cut (r i)) =
    ∑ n : Fin 23, cut (r j) ^ n.val * cut ((layer n).eval₂ (p.comp C) (r i))
  M : Tuple5 → k[X]
  cost : ∀ e, 23 * (M e).natDegree ≤ ∑ i, (e i).val
  moments : ∀ e, cut (p (M e)) =
    ∑ H ∈ design, ∏ i, ∑ j ∈ H, cut (r j) ^ (e i).val

namespace MomentJets
variable {k R A : Type} [Field k] [CommRing R] [IsDomain R] [CommRing A]
variable (T : MomentJets k R A)

def B : Tuple5 → R := ∑ e : Tuple5, (fun _ => T.p (T.M e)) *
    ∏ i, slot T.p T.r (T.layer (e i)) i

def D : Tuple5 → R := ∏ i, slot T.p T.r T.slope i

theorem numerator : Bound T.p T.r 110 T.B := by
  apply Bound.sum
  intro e _
  have a := Bound.scalar (p := T.p) (r := T.r) _ (T.cost e)
  have b := Bound.prod Finset.univ (fun i => slot T.p T.r (T.layer (e i)) i)
    (fun i => 22 - (e i).val) (fun i _ => (slot_bound _ _).mono (T.deg _))
  apply (a.mul b).mono
  rw [← Finset.sum_add_distrib]
  have h (i : Fin 5) : (e i).val + (22 - (e i).val) = 22 := by omega
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  decide

theorem denominator : Bound T.p T.r 110 T.D := by
  apply (Bound.prod Finset.univ (slot T.p T.r T.slope) (fun _ => 22)
    (fun i _ => (slot_bound _ _).mono T.slopeDeg)).mono
  simp

theorem tensor (v : Tuple5) :
    T.cut (T.B v) = ∑ H ∈ design, ∏ i, ∑ j ∈ H, (T.L j).eval (T.cut (T.r (v i))) := by
  let a (i : Fin 5) (n : Fin 23) := T.cut ((T.layer n).eval₂ (T.p.comp C) (T.r (v i)))
  have inner (H : Finset (Fin 23)) (i : Fin 5) :
      (∑ j ∈ H, (T.L j).eval (T.cut (T.r (v i)))) =
        ∑ n : Fin 23, (∑ j ∈ H, T.cut (T.r j) ^ n.val) * a i n := by
    simp_rw [T.expand, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [B, Finset.sum_apply, Pi.mul_apply, map_sum, map_mul, T.moments,
    Finset.prod_apply, map_prod, slot, Finset.sum_mul, inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [Fintype.prod_sum (κ := fun _ : Fin 5 => Fin 23)]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.sum_mul]

variable [Nontrivial A]
theorem inj : Function.Injective T.r := by
  intro i j h
  by_contra ne
  have u := T.sep i j ne
  rw [h, sub_self] at u
  exact u.ne_zero rfl

omit [Nontrivial A] in
theorem remainder : Reduced T.p T.r 230 (vand T.r * T.B * (T.B - T.D)) :=
  ((vand_bound.mul T.numerator).mul (T.numerator.sub T.denominator)).reduce T.rel

omit [Nontrivial A] in
theorem slopeProduct (v : Tuple5) :
    T.cut (T.D v) = ∏ i, (derivative T.F).eval (T.cut (T.r (v i))) := by
  simp only [D, Finset.prod_apply, map_prod, slot, T.slopeEval]

def interpolation : Interpolation k R A where
  truncate := T.cut
  parameter := T.p
  kernel := T.kernel
  root := T.r
  sep := T.sep
  B := T.B
  D := T.D
  delta := vand T.r
  distinct v h := by
    refine ⟨(vand_ne T.inj v).mpr h, ?_⟩
    rw [T.slopeProduct]
    have prod : IsUnit (∏ i, (derivative T.F).eval (T.cut (T.r (v i)))) := by
      have aux (s : Finset (Fin 5)) :
          IsUnit (∏ i ∈ s, (derivative T.F).eval (T.cut (T.r (v i)))) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (T.simple _).mul ih
      exact aux _
    exact prod.ne_zero
  repeats v h := Classical.byContradiction fun e => h ((vand_ne T.inj v).mp e)
  F := T.F
  L := T.L
  factor := T.factor
  denominator := T.slopeProduct
  tensor := T.tensor
  coeff := T.remainder.choose
  weight := T.remainder.choose_spec.1
  remainder := T.remainder.choose_spec.2

/-- The group acts on roots and fixes the coefficient field and the parameter.
No invariance hypothesis on the detector or on the heptads is needed. -/
theorem group {H : Subgroup P23} {L : Type} [Field L] (emb : R →+* L)
    (he : Function.Injective emb)
    (act : ∀ σ ∈ H, ∃ g : L ≃+* L, (∀ a, g (emb (T.p a)) = emb (T.p a)) ∧
      ∀ i, g (emb (T.r i)) = emb (T.r (σ i)))
    (tr : ∀ i : Fin 23, ∃ σ ∈ H, σ 0 = i)
    {x : P23} (hx : x ∈ H) (ord : x ^ 253 ≠ 1) : H = M23 := by
  apply T.interpolation.group emb he _ tr hx ord
  intro σ h
  obtain ⟨g,hg,hr⟩ := act σ h
  exact ⟨g,T.numerator.action emb σ g hg hr⟩

end MomentJets
end
end Mathieu.LocalTails
