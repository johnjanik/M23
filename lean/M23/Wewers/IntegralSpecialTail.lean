import M23.Wewers.IntegralTailAffine
import M23.Wewers.IntegralMatchLocalLine

/-! The affine chart of the normalized tail above the 1/T-line.
Every element of this chart is regular at the chosen point of the
splitting field and hence at its entire orbit. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.Affine
open Marking Polynomial Infinity

variable (i : Tail) (k : Type) [Field k]

def disk : Subring (i.Closure k) :=
  let := (chart i (invert k)).toAlgebra
  (integralClosure k[X] (i.Closure k)).toSubring

theorem disk_iff (x : i.Closure k) :
    x ∈ disk i k ↔ (chart i (invert k)).IsIntegralElem x := Iff.rfl

theorem disk_mem (g : i.Closure k ≃ₐ[RatFunc k] i.Closure k)
    {x : i.Closure k} (hx : x ∈ disk i k) : g x ∈ disk i k := by
  have h := ((disk_iff i k x).mp hx).map g.toAlgHom.toRingHom
  have e : g.toAlgHom.toRingHom.comp (chart i (invert k)) = chart i (invert k) :=
    RingHom.ext fun a => g.commutes _
  rw [e] at h
  exact h

local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

def toDisk : A →+* disk i k :=
  let m := (algebraMap (RatFunc k) (i.Closure k)).comp (invert k).toRingEquiv.toRingHom
  (m.comp (A).val.toRingHom).codRestrict (disk i k) fun a => by
    let b := a.val
    have h : b ∈ A := a.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨p,hp⟩ := h
    change aeval RatFunc.X p = b at hp
    rw [RatFunc.aeval_X_left_eq_algebraMap] at hp
    change m b ∈ disk i k
    rw [← hp,disk_iff]
    exact (chart i (invert k)).isIntegralElem_map

theorem toDisk_val (x : A) :
    (toDisk i k x).val = algebraMap (RatFunc k) _ (invert k x.val) := rfl

private theorem finite {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (u : k[X] →+* K) (hu : let := u.toAlgebra; IsFractionRing k[X] K) :
    let := ((algebraMap K L).comp u).toAlgebra
    Module.Finite k[X] (integralClosure k[X] L) := by
  let := u.toAlgebra
  have : IsFractionRing k[X] K := hu
  let := ((algebraMap K L).comp u).toAlgebra
  have : IsScalarTower k[X] K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsIntegralClosure.finite k[X] K L (integralClosure k[X] L)

theorem toDisk_finite [CharP k 23] : (toDisk i k).Finite := by
  have := i.generic_galois k
  let t := (algebraMap k[X] (RatFunc k)).codRestrict (A).toSubring (fun p => by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact Polynomial.aeval_mem_adjoin_singleton _ _)
  apply RingHom.Finite.of_comp_finite (f := t)
  let := (chart i (invert k)).toAlgebra
  exact RingHom.finite_algebraMap.mpr (finite k (coordinate (invert k)) (fraction _)
    (L := i.Closure k))

variable {i k}

theorem disk_regular [CharP k 23] (p : i.InfinityChart k) (x : disk i k) :
    Infinity.integral p.v x.val := by
  let V := valuationSubring p.v
  let f := chart i (invert k)
  have hf (a : k[X]) : f a ∈ V := by
    have hc (b : k) : f (C b) ∈ V := by
      rw [show f = _ from rfl,chart_C]
      exact ⟨_,(p.extendsBase _).trans (p.constants b)⟩
    have hx : f X ∈ V := by
      rw [show f = _ from rfl,chart_X,invert_X]
      obtain ⟨u,h,_⟩ := p.base_order
      exact ⟨_,(p.extendsBase _).trans h⟩
    induction a using Polynomial.induction_on with
    | C b => exact hc b
    | add a b ha hb => rw [map_add];exact V.toSubring.add_mem ha hb
    | monomial n b _ => rw [map_mul,map_pow];exact V.toSubring.mul_mem (hc _) (V.pow_mem hx _)
  let g := f.codRestrict V.toSubring hf
  have h : IsIntegral V x.val :=
    RingHom.IsIntegralElem.of_comp (f := g) (g := algebraMap V (i.Closure k))
      ((disk_iff i k _).mp x.property)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ha ▸ a.property

end Mathieu.LocalTails.Tail.Affine
