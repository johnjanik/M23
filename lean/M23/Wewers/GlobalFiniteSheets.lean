import M23.Wewers.GlobalFiniteBound
import M23.Wewers.IntegralTailAffine
import Mathlib.RingTheory.IsGaloisGroup.Basic

/-! Every sheet of the actual Galois closure defines an embedding of
the quotient chart into its normalization over the affine T-line. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.FinitePlace
open Polynomial TailBasis
variable (i : Tail) (k : Type) [Field k]
local notation "K" => RatFunc k
local notation "L" => i.Closure k
local notation "G" => (L ≃ₐ[K] L)
local notation "S" => i.GenericPoint k L

abbrev Base : Type := integralClosure k[X] L
local notation "B" => Base i k

def baseT : B := algebraMap k[X] B X

theorem baseT_val : (baseT i k).val = algebraMap K L RatFunc.X := by
  change algebraMap k[X] L X = _
  rw [IsScalarTower.algebraMap_apply k[X] K L,RatFunc.algebraMap_X]

theorem baseT_nonzero : baseT i k ≠ 0 := by
  intro h
  have e := congrArg Subtype.val h
  rw [baseT_val] at e
  exact (_root_.map_ne_zero (algebraMap K L)).mpr RatFunc.X_ne_zero e

section
variable (E : Type) [Field E] [Algebra (RatFunc k) E]
local instance baseAlg : Algebra k E := viaBase k E
local instance baseTower : IsScalarTower k K E := viaBase_tower k E

theorem generic_base (f : i.GenericPoint k E) (a : k[X]) :
    f.val (aeval (i.target k) a) = algebraMap K E (algebraMap k[X] K a) := by
  have e : f.val (i.target k) = algebraMap K E RatFunc.X := f.property
  rw [← aeval_algHom_apply,e]
  let φ := IsScalarTower.toAlgHom k K E
  change aeval (φ RatFunc.X) a = _
  rw [aeval_algHom_apply,RatFunc.aeval_X_left_eq_algebraMap]
  rfl

end

local instance closureAlg : Algebra k L := viaBase k L

theorem polynomial_base (f : S) (a : k[X]) :
    f.val (aeval (i.target k) a) = algebraMap k[X] L a := by
  rw [IsScalarTower.algebraMap_apply k[X] K L]
  exact generic_base i k L f a

theorem bounded (f : S) (x : i.Source k) : f.val x ∈ integralClosure k[X] L := by
  obtain ⟨b⟩ := i.basis k
  let := cover (i.Q k) (i.H k) i.n
  have : Module.Finite k[X] (i.Source k) := Module.Finite.of_basis b
  let g : i.Source k →ₐ[k[X]] L := { f.val.toRingHom with commutes' := polynomial_base i k f }
  obtain ⟨p,hp,he⟩ := Algebra.IsIntegral.isIntegral (R := k[X]) x
  refine ⟨p,hp,?_⟩
  change aeval (g x) p = 0
  rw [aeval_algHom_apply,aeval_def,he,map_zero]

abbrev constants : Algebra k B :=
  ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
attribute [local instance] constants

def into (f : S) : Sheet i k (baseT i k) :=
  ⟨{ toFun := fun x => ⟨f.val x,bounded i k f x⟩
     map_one' := Subtype.ext (map_one _)
     map_zero' := Subtype.ext (map_zero _)
     map_add' _ _ := Subtype.ext (map_add _ _ _)
     map_mul' _ _ := Subtype.ext (map_mul _ _ _)
     commutes' := by
       intro c
       apply Subtype.ext
       change f.val (algebraMap k (i.Source k) c) = algebraMap k[X] L (algebraMap k k[X] c)
       rw [← polynomial_base i k f]
       simp },Subtype.ext (f.property.trans (baseT_val i k).symm)⟩

theorem into_injective : Function.Injective (into i k) := by
  intro a b h
  exact Subtype.ext (AlgHom.ext fun x =>
    congrArg (fun f : Sheet i k (baseT i k) => (f.val x).val) h)

theorem sheet_embedding (a : S) : Function.Injective (into i k a).val :=
  fun _ _ h => i.generic_injective k L a (congrArg Subtype.val h)

local instance acted : MulAction G S := i.chartAction k

theorem into_act (g : G) (a : S) (x : i.Source k) :
    (into i k (g • a)).val x = g • (into i k a).val x := rfl

variable [CharP k 23]

theorem normalization :
    Module.Finite k[X] B ∧ IsDedekindDomain B ∧ IsFractionRing B L ∧ IsGaloisGroup (G) k[X] B := by
  have := i.generic_galois k
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  exact ⟨IsIntegralClosure.finite k[X] K L B,IsIntegralClosure.isDedekindDomain k[X] K L B,
    this,IsGaloisGroup.of_isFractionRing (G) k[X] B K L⟩

theorem bound (q : Ideal B) [q.IsMaximal] : Nat.card (q.inertia (G)) ≤ 2 ∧
    (q.inertia (G) ≠ ⊥ → (i = prim7 ∨ i = prim8) ∧ baseT i k ∈ q) := by
  have := (normalization i k).2.1
  exact finite_bound (baseT_nonzero i k) q (into i k) (into_injective i k) (into_act i k)
    (fun _ _ e => (i.generic_chart_action k).2 (Equiv.ext e))

end Mathieu.LocalTails.Tail.FinitePlace
