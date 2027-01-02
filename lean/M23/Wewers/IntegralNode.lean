import M23.Wewers.TailEquations
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Basic

/-! The two-coordinate chart uv=c, in the monic presentation
u²-(u+v)u+c=0 over R[u+v]. The point calculation is functorial
in arbitrary test algebras, including nonreduced ones. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial

variable {R : Type} [CommRing R] (c : R)

def relation : R[X][X] := X^2 - (C X * X - C (C c))

abbrev Chart := AdjoinRoot (relation c)
def u : Chart c := AdjoinRoot.root _
def v : Chart c := AdjoinRoot.of (relation c) X - u c

theorem uv : u c * v c = algebraMap R (Chart c) c := by
  have e : eval₂ (AdjoinRoot.of (relation c)) (u c) (X^2 - (C X * X - C (C c))) = 0 :=
    AdjoinRoot.eval₂_root (relation c)
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C, eval₂_C] at e
  change u c ^ 2 - (AdjoinRoot.of (relation c) X * u c - algebraMap R (Chart c) c) = 0 at e
  unfold v
  linear_combination -e

theorem monic [Nontrivial R] : (relation c).Monic ∧ (relation c).natDegree = 2 := by
  have h : (relation c).natDegree ≤ 2 := by unfold relation; compute_degree!
  have h' : (relation c).coeff 2 = 1 := by unfold relation; compute_degree!
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 2 h h',
    natDegree_eq_of_le_of_coeff_ne_zero h (by rw [h']; exact one_ne_zero)⟩

theorem free [Nontrivial R] :
    Module.Free R[X] (Chart c) ∧ Module.finrank R[X] (Chart c) = 2 ∧
    Module.Free R (Chart c) ∧ Module.Flat R (Chart c) := by
  obtain ⟨h,h'⟩ := monic c
  let := h.free_adjoinRoot
  let : Module.Free R (Chart c) := Module.Free.trans (S := R[X])
  refine ⟨inferInstance,?_,inferInstance,inferInstance⟩
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' h).basis,Fintype.card_fin]
  exact h'

variable {A : Type} [CommRing A] [Algebra R A]
abbrev Points (A : Type) [CommRing A] [Algebra R A] :=
  {z : A × A // z.1*z.2 = algebraMap R A c}

def point (x y : A) (h : x*y = algebraMap R A c) : Chart c →ₐ[R] A :=
  AdjoinRoot.liftAlgHom (relation c) (aeval (x+y)) x (by
    rw [relation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_sub,eval₂_mul,eval₂_X,eval₂_C,eval₂_C,AlgHom.coe_toRingHom,aeval_X,aeval_C,← h]
    ring)

@[simp] theorem point_u (x y : A) (h) : point c x y h (u c) = x :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem point_v (x y : A) (h) : point c x y h (v c) = y := by
  rw [v,map_sub,point_u]
  unfold point
  rw [AdjoinRoot.liftAlgHom_of,aeval_X,add_sub_cancel_left]

theorem ext {f g : Chart c →ₐ[R] A} (hu : f (u c) = g (u c)) (hv : f (v c) = g (v c)) :
    f = g := by
  refine AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ?_) hu
  rw [v,map_sub,map_sub,hu,sub_left_inj] at hv
  exact hv

def coordinates (A : Type) [CommRing A] [Algebra R A] :
    (Chart c →ₐ[R] A) ≃ Points c A where
  toFun f := ⟨(f (u c),f (v c)),by rw [← map_mul,uv,f.commutes]⟩
  invFun z := point c z.val.1 z.val.2 z.property
  left_inv f := ext c (point_u _ _ _ _) (point_v _ _ _ _)
  right_inv z := Subtype.ext (Prod.ext (point_u _ _ _ _) (point_v _ _ _ _))

theorem natural {B : Type} [CommRing B] [Algebra R B] (f : Chart c →ₐ[R] A) (g : A →ₐ[R] B) :
    (coordinates c B (g.comp f)).val =
      (g (coordinates c A f).val.1,g (coordinates c A f).val.2) := rfl

end Mathieu.LocalTails.IntegralNode
