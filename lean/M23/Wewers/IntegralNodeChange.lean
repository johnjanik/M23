import M23.Wewers.IntegralNode
import Mathlib.RingTheory.PolynomialAlgebra

/-! The monic chart commutes with arbitrary base change. In particular
passing to the residue field recovers the algebra with uv=0. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial Algebra TensorProduct

variable {R : Type} [CommRing R] (c : R) (S : Type) [CommRing S] [Algebra R S]

theorem change :
    ∃ e : S ⊗[R] Chart c ≃ₐ[S] Chart (algebraMap R S c),
      e (1 ⊗ₜ[R] u c) = u (algebraMap R S c) ∧ e (1 ⊗ₜ[R] v c) = v (algebraMap R S c) := by
  let q : (S ⊗[R] R[X])[X] :=
    (relation c).map Algebra.TensorProduct.includeRight.toRingHom
  let a := (polyEquivTensor' R S).symm
  have ha : q.map a = relation (algebraMap R S c) := by
    change Polynomial.map a.toRingEquiv.toRingHom q = _
    simp [q,relation,a]
  let h := Associated.of_eq ha
  let e := (AdjoinRoot.tensorAlgEquiv (relation c) q rfl).trans
    (AdjoinRoot.mapAlgEquiv a q _ h)
  have hu : e (1 ⊗ₜ[R] u c) = u (algebraMap R S c) := by
    unfold e u
    rw [AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_root]
    exact AdjoinRoot.map_root a.toRingEquiv.toRingHom q _ h.symm.dvd
  refine ⟨e,hu,?_⟩
  rw [v,v,tmul_sub,map_sub,hu]
  congr 1
  unfold e
  rw [AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_of,AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_of]
  congr 1
  change (polyEquivTensor R S).symm (1 ⊗ₜ[R] (X : R[X])) = _
  simp

end Mathieu.LocalTails.IntegralNode
