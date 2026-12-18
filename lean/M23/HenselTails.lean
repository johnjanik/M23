import M23.RootJets
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

namespace Mathieu.LocalTails.Series
open Polynomial M23.Kit
noncomputable section
variable {k : Type} [Field k]

theorem constant_eval (P : k[X]) (x : PowerSeries k) :
    PowerSeries.constantCoeff (P.eval₂ (param.comp C) x) =
      P.eval (PowerSeries.constantCoeff x) := by
  rw [hom_eval₂, show PowerSeries.constantCoeff.comp (param.comp (C : k →+* k[X])) =
      RingHom.id k from RingHom.ext fun a => by
        change PowerSeries.constantCoeff (↑(C a) : PowerSeries k) = a
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, coeff_C_zero], eval₂_id]

theorem hensel (P : k[X]) (deg : P.natDegree = 23) (mon : P.Monic)
    (t : k[X]) (a : k) (ha : P.eval a = t.coeff 0) (hs : (derivative P).eval a ≠ 0) :
    ∃ x : PowerSeries k, P.eval₂ (param.comp C) x = param t ∧
      PowerSeries.constantCoeff x = a ∧ IsUnit ((derivative P).eval₂ (param.comp C) x) := by
  let J : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  let Q := P.map (param.comp C) - C (param t)
  have qm : Q.Monic := by
    apply (mon.map _).sub_of_left
    apply lt_of_le_of_lt degree_C_le
    rw [mon.degree_map, degree_eq_natDegree mon.ne_zero, deg]
    norm_num
  have mem (s : PowerSeries k) : s ∈ J ↔ PowerSeries.constantCoeff s = 0 := by
    unfold J; rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have evalQ (x : PowerSeries k) : Q.eval x = P.eval₂ (param.comp C) x - param t := by
    unfold Q; rw [eval_sub, eval_C, eval_map]
  have unit (x : PowerSeries k) (h : PowerSeries.constantCoeff x = a) :
      IsUnit ((derivative P).eval₂ (param.comp C) x) := by
    rwa [PowerSeries.isUnit_iff_constantCoeff, constant_eval, h, isUnit_iff_ne_zero]
  have h0 : Q.eval (PowerSeries.C a) ∈ J := by
    rw [mem, evalQ, map_sub, constant_eval, PowerSeries.constantCoeff_C, ha]
    change t.coeff 0 - PowerSeries.constantCoeff (↑t : PowerSeries k) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, sub_self]
  have du : IsUnit ((derivative Q).eval (PowerSeries.C a)) := by
    unfold Q; rw [derivative_sub, derivative_C, sub_zero, derivative_map, eval_map]
    exact unit _ (PowerSeries.constantCoeff_C _)
  obtain ⟨x,hx,hc⟩ := HenselianRing.is_henselian (I := J) Q qm _ h0 (du.map _)
  rw [mem, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hc
  rw [IsRoot.def, evalQ, sub_eq_zero] at hx
  exact ⟨x,hx,hc,unit _ hc⟩

structure Centre (k : Type) [Field k] where
  P : k[X]
  deg : P.natDegree = 23
  mon : P.Monic
  t : k[X]
  ht : t.natDegree ≤ 1
  a : Fin 23 → k
  sep : Function.Injective a
  roots : ∀ i, P.eval (a i) = t.coeff 0
  simple : ∀ i, (derivative P).eval (a i) ≠ 0

namespace Centre
variable (S : Centre k)
def lift (i : Fin 23) := (hensel S.P S.deg S.mon S.t _ (S.roots i) (S.simple i)).choose

theorem spec (i : Fin 23) :
    S.P.eval₂ (param.comp C) (S.lift i) = param S.t ∧
    PowerSeries.constantCoeff (S.lift i) = S.a i ∧
    IsUnit ((derivative S.P).eval₂ (param.comp C) (S.lift i)) :=
  (hensel S.P S.deg S.mon S.t _ (S.roots i) (S.simple i)).choose_spec

def data (pass : Pass S.lift) : MomentJets k (PowerSeries k) (Jet k) :=
  jets S.P S.deg S.mon S.t S.ht S.lift (fun i => (S.spec i).1)
    (fun i j h => S.sep (((S.spec i).2.1.symm.trans h).trans (S.spec j).2.1))
    (fun i => (S.spec i).2.2) pass

theorem group (pass : Pass S.lift) {H : Subgroup P23} {L : Type} [Field L]
    (emb : PowerSeries k →+* L) (he : Function.Injective emb)
    (act : ∀ σ ∈ H, ∃ g : L ≃+* L, (∀ a : k[X], g (emb (param a)) = emb (param a)) ∧
      ∀ i, g (emb (S.lift i)) = emb (S.lift (σ i)))
    (tr : ∀ i : Fin 23, ∃ σ ∈ H, σ 0 = i)
    {x : P23} (hx : x ∈ H) (ord : x ^ 253 ≠ 1) : H = M23 :=
  (S.data pass).group emb he act tr hx ord

end Centre
end
end Mathieu.LocalTails.Series
