import M23.Wewers.InfinityCompletion
import M23.Wewers.IntegralDVRComplete
import Mathlib.RingTheory.AdjoinRoot

/-! Completion commutes with adjoining a root of a monic polynomial.
We compare on the actual quotients at every power of the base ideal. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
  (f : A →+* B) (I : Ideal A) (J : Ideal B)

private theorem map_mk (p : A[X]) (q : B[X]) (h : q ∣ p.map f) (x : A[X]) :
    AdjoinRoot.map f p q h (AdjoinRoot.mk _ x) = AdjoinRoot.mk _ (x.map f) := by
  rw [AdjoinRoot.map,AdjoinRoot.lift_mk,← Polynomial.eval₂_map,← AdjoinRoot.algebraMap_eq,
    ← aeval_def,AdjoinRoot.aeval_eq]

private def reduceRoot (p : A[X]) (L : Ideal A) :
    (AdjoinRoot p ⧸ L.map (AdjoinRoot.of p)) ≃+* AdjoinRoot (p.map (Ideal.Quotient.mk L)) :=
  (AdjoinRoot.quotEquivQuotMap p L).toRingEquiv

private theorem reduceRoot_mk (p g : A[X]) (L : Ideal A) :
    reduceRoot p L (Ideal.Quotient.mk _ (AdjoinRoot.mk _ g)) =
      AdjoinRoot.mk _ (g.map (Ideal.Quotient.mk L)) :=
  AdjoinRoot.quotEquivQuotMap_apply_mk _ _ _

set_option maxHeartbeats 600000 in
private theorem at_level (p : A[X]) (e : (A ⧸ I) ≃+* (B ⧸ J))
    (he : ∀ x, e (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (f x)) :
    ∃ u : (AdjoinRoot p ⧸ I.map (AdjoinRoot.of p)) ≃+*
      (AdjoinRoot (p.map f) ⧸ J.map (AdjoinRoot.of (p.map f))),
    ∀ x, u (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (AdjoinRoot.map f p _ (dvd_refl _) x) := by
  let a := Ideal.Quotient.mk I
  let b := Ideal.Quotient.mk J
  have eq (g : A[X]) : (g.map a).map e.toRingHom = (g.map f).map b := by
    rw [Polynomial.map_map,Polynomial.map_map,
      show e.toRingHom.comp a = b.comp f from RingHom.ext he]
  let r := AdjoinRoot.mapRingEquiv e (p.map a) ((p.map f).map b) (Associated.of_eq (eq p))
  refine ⟨((reduceRoot p I).trans r).trans (reduceRoot (p.map f) J).symm,?_⟩
  intro x
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [RingEquiv.trans_apply,RingEquiv.symm_apply_eq,RingEquiv.trans_apply,
    reduceRoot_mk,map_mk,reduceRoot_mk]
  unfold r
  rw [AdjoinRoot.coe_mapRingEquiv,map_mk]
  exact congrArg (AdjoinRoot.mk _) (eq g)

theorem complete_monic [IsAdicComplete J B] (p : A[X]) (hp : p.Monic)
    (e : ∀ n : ℕ, ∃ g : (A ⧸ I^n) ≃+* (B ⧸ J^n),
      ∀ x, g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x)) :
    ∃ r : AdicCompletion (I.map (AdjoinRoot.of p)) (AdjoinRoot p) ≃+* AdjoinRoot (p.map f),
      ∀ x, r (AdicCompletion.of _ _ x) = AdjoinRoot.map f p _ (dvd_refl _) x := by
  let U := I.map (AdjoinRoot.of p)
  let V := J.map (AdjoinRoot.of (p.map f))
  let F := AdjoinRoot.map f p _ (dvd_refl _)
  have levels (n : ℕ) : ∃ l : (AdjoinRoot p ⧸ U^n) ≃+* (AdjoinRoot (p.map f) ⧸ V^n),
      ∀ x, l (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (F x) := by
    obtain ⟨g,hg⟩ := e n
    unfold U V
    rw [← Ideal.map_pow,← Ideal.map_pow]
    exact at_level f _ _ p g hg
  let : IsAdicComplete V (AdjoinRoot (p.map f)) :=
    (IsAdicComplete.map_algebraMap_iff J _).mpr
      (Central.RamifiedBase.complete_basis (AdjoinRoot.powerBasis' (hp.map f)).basis J)
  apply Infinity.completionEquiv U V F
  · intro n
    obtain ⟨l,hl⟩ := levels n
    ext x
    rw [Ideal.mem_comap,← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,
      ← hl,map_eq_zero_iff _ l.injective]
  · intro y n
    obtain ⟨l,hl⟩ := levels n
    obtain ⟨a,ha⟩ := l.surjective (Ideal.Quotient.mk _ y)
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨x,Ideal.Quotient.eq.mp (ha.symm.trans (hl x))⟩

end Mathieu.LocalTails.IntegralNode
