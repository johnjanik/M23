import M23.Wewers.GlobalCompletionBranchFlat
import Mathlib.LinearAlgebra.Basis.SMul

/-! A power basis using the cleared Kummer coordinate Z = B Y.
Clearing B is legitimate in the generic field even on the sections
where B vanishes. All local equalities use multiplication by B. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Polynomial
variable {A : Type} [CommRing A]

theorem powers23 {p : A[X]} (hp : p.Monic) (hd : p.natDegree = 23) :
    ∃ b : Module.Basis (Fin 23) A (AdjoinRoot p), ∀ i, b i = AdjoinRoot.root p ^ i.val := by
  let U := AdjoinRoot.powerBasis' hp
  have e : U.dim = 23 := (AdjoinRoot.powerBasis'_dim hp).trans hd
  refine ⟨U.basis.reindex (finCongr e),fun i => ?_⟩
  rw [Module.Basis.reindex_apply,U.basis_eq_pow,show U.gen = _ from AdjoinRoot.powerBasis'_gen hp]
  rfl

theorem cleared_basis {p : A[X]} (hp : p.Monic) (hd : p.natDegree = 23)
    {D : A} (hD : IsUnit D) :
    ∃ b : Module.Basis (Fin 23) A (AdjoinRoot p), ∀ i,
      b i = (AdjoinRoot.of p D * AdjoinRoot.root p) ^ i.val := by
  obtain ⟨b,hb⟩ := powers23 hp hd
  have hw : ∀ i : Fin 23, IsUnit (D^i.val) := fun _ => hD.pow _
  refine ⟨b.isUnitSMul (w := fun i => D^i.val) hw,fun i => ?_⟩
  rw [Module.Basis.isUnitSMul_apply,hb,Algebra.smul_def,AdjoinRoot.algebraMap_eq,
    map_pow,mul_pow]

theorem independent_cleared {S T : Type} [CommRing S] [CommRing T] [IsDomain T]
    {p : A[X]} (hp : p.Monic) (hd : p.natDegree = 23) {D : A} (hD : IsUnit D)
    {q : S[X]} (hq : q.Monic) (hd' : q.natDegree = 23)
    (f : S →+* T) (g : AdjoinRoot q →+* T) (hg : Function.Injective g)
    (he : g.comp (AdjoinRoot.of q) = f)
    (ι : AdjoinRoot p →+* FractionRing T)
    (hz : ι (AdjoinRoot.of p D * AdjoinRoot.root p) =
      algebraMap T _ (g (AdjoinRoot.root q))) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) A (AdjoinRoot p)),
      let := ((algebraMap T (FractionRing T)).comp f).toAlgebra
      LinearIndependent S (fun i => ι (b i)) := by
  obtain ⟨b,hb⟩ := cleared_basis hp hd hD
  obtain ⟨c,hc⟩ := powers23 hq hd'
  let j := (algebraMap T (FractionRing T)).comp g
  have hj : Function.Injective j := (IsFractionRing.injective _ _).comp hg
  refine ⟨23,b,?_⟩
  let := ((algebraMap T (FractionRing T)).comp f).toAlgebra
  apply Fintype.linearIndependent_iff.mpr
  intro r hr
  apply Fintype.linearIndependent_iff.mp c.linearIndependent
  apply hj
  rw [map_sum,map_zero]
  rw [← hr]
  apply Finset.sum_congr rfl
  intro i _
  have hj' (x : S) : j (AdjoinRoot.of q x) = algebraMap S (FractionRing T) x :=
    congrArg (algebraMap T _) (DFunLike.congr_fun he x)
  rw [Algebra.smul_def,Algebra.smul_def,AdjoinRoot.algebraMap_eq,map_mul,hj',hb,hc,map_pow,
    map_pow,hz]
  rfl

end Mathieu.LocalTails.Central.Branch
