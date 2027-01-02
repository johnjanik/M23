import M23.Wewers.IntegralDVRRoot
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Ideal.GoingUp

/-! The specified residue map on a monogenic order sends the chosen
root to the chosen residual root and has exactly the extended kernel. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Polynomial
variable {A L : Type} [CommRing A] [Field L] (φ : A →+* L) (P : A[X])

abbrev reduceRoot := AdjoinRoot.map φ P (P.map φ) (dvd_refl _)

theorem reduceRoot_mk (Q : A[X]) :
    reduceRoot φ P (AdjoinRoot.mk P Q) = AdjoinRoot.mk (P.map φ) (Q.map φ) := by
  have e : (reduceRoot φ P).comp (AdjoinRoot.mk P) =
      (AdjoinRoot.mk (P.map φ)).comp (mapRingHom φ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,coe_mapRingHom,map_C,AdjoinRoot.mk_C]
      exact AdjoinRoot.map_of _ _ _ _ _
    · simp only [RingHom.comp_apply,coe_mapRingHom,map_X,AdjoinRoot.mk_X]
      exact AdjoinRoot.map_root _ _ _ _
  exact DFunLike.congr_fun e Q

theorem reduceRoot_surj (hs : Function.Surjective φ) : Function.Surjective (reduceRoot φ P) := by
  intro x
  obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective φ hs Q
  exact ⟨_,reduceRoot_mk φ P q⟩

theorem reduceRoot_ker (hs : Function.Surjective φ) {π : A}
    (hk : RingHom.ker φ = Ideal.span {π}) :
    RingHom.ker (reduceRoot φ P) = Ideal.span {AdjoinRoot.of P π} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [RingHom.mem_ker,reduceRoot_mk,AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨t,ht⟩ := hx
    obtain ⟨q,rfl⟩ := Polynomial.map_surjective φ hs t
    have h : C π ∣ Q - P*q := by
      rw [C_dvd_iff_dvd_coeff]
      intro n
      rw [← Ideal.mem_span_singleton,← hk,RingHom.mem_ker,← coeff_map,
        Polynomial.map_sub,Polynomial.map_mul,ht,sub_self,coeff_zero]
    have e := map_dvd (AdjoinRoot.mk P) h
    rw [AdjoinRoot.mk_C,map_sub,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero] at e
    exact Ideal.mem_span_singleton.mpr e
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,reduceRoot,AdjoinRoot.map_of]
    have e : φ π = 0 := by rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
    rw [e,map_zero]

end Mathieu.LocalTails.Global
