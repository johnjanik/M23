import M23.Wewers.TailBasis
import M23.Wewers.TailEquations
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.KummerPolynomial

/-!
Generic Galois closures of the four affine tail maps over K(T).
The action on the sheets is intrinsic. Identifying its image with a
specified permutation group is a separate problem.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial

variable (i : Tail) (K : Type) [Field K]

def prodQ : K[X] := i.Q K * i.H K ^ i.n

theorem prod_monic : (i.prodQ K).Monic ∧ (i.prodQ K).natDegree = 23 := by
  obtain ⟨a,b,_,e⟩ := i.monic_degree K
  exact ⟨a.mul (b.pow _),by rw [prodQ,a.natDegree_mul (b.pow _),b.natDegree_pow,e]⟩

/-- Eliminate y in y^n=Q(x), yH(x)=T. -/
def eliminant : (RatFunc K)[X] :=
  (i.prodQ K).map (algebraMap K (RatFunc K)) - C (RatFunc.X ^ i.n)

theorem generic_degree : (i.eliminant K).natDegree = 23 := by
  obtain ⟨hm,d⟩ := i.prod_monic K
  rw [eliminant,natDegree_sub_eq_left_of_natDegree_lt,hm.natDegree_map,d]
  rw [natDegree_C,hm.natDegree_map,d]
  decide

/-- First work in the opposite order K(x)[T]. The pole order 23 at
infinity rules out squares and cubes. -/
private theorem aux_irreducible (A B : K[X]) (e : i.prodQ K = A * B ^ i.n) :
    Irreducible (X ^ i.n - C A) := by
  have aux (b : RatFunc K) (hb : b ^ i.n = algebraMap K[X] (RatFunc K) A) :
      ∃ c : RatFunc K, c ^ i.n = algebraMap K[X] (RatFunc K) (i.prodQ K) := by
    refine ⟨b * algebraMap K[X] (RatFunc K) B,?_⟩
    rw [mul_pow,hb,e,_root_.map_mul,_root_.map_pow]
  have hn := (i.monic_degree K).2.2.1
  obtain ⟨hm,d⟩ := i.prod_monic K
  have u : algebraMap K[X] (RatFunc K) (i.prodQ K) ≠ 0 := fun h =>
    hm.ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (h.trans (map_zero _).symm))
  apply (Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)
    (monic_X_pow_sub_C _ hn.ne')).mpr
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  have casesn : i.n = 1 ∨ i.n = 2 ∨ i.n = 3 := by cases i <;> decide
  rcases casesn with h|h|h <;> rw [h] at aux
  · rw [h,pow_one]
    exact irreducible_X_sub_C _
  · rw [h]
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro a ha
    obtain ⟨b,hb⟩ := aux a ha
    have b0 : b ≠ 0 := by
      intro e
      rw [e,zero_pow (by decide)] at hb
      exact u hb.symm
    have e := congrArg RatFunc.intDegree hb
    rw [pow_two,RatFunc.intDegree_mul b0 b0,RatFunc.intDegree_polynomial,d] at e
    omega
  · rw [h]
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
    intro a ha
    obtain ⟨b,hb⟩ := aux a ha
    have b0 : b ≠ 0 := by
      intro e
      rw [e,zero_pow (by decide)] at hb
      exact u hb.symm
    have e := congrArg RatFunc.intDegree hb
    rw [pow_succ b 2,RatFunc.intDegree_mul (pow_ne_zero _ b0) b0,pow_two,
      RatFunc.intDegree_mul b0 b0,RatFunc.intDegree_polynomial,d] at e
    omega

theorem chart_domain : IsDomain (TailBasis.chart (i.Q K) i.n) :=
  AdjoinRoot.isDomain_of_prime (i.aux_irreducible K (i.Q K) (i.H K) rfl).prime

theorem generic_irreducible : Irreducible (i.eliminant K) := by
  obtain ⟨hm,d⟩ := i.prod_monic K
  have sw := (MulEquiv.irreducible_iff (Bivariate.swap (R := K))).mpr
    (i.aux_irreducible K (i.prodQ K) 1 (by rw [one_pow,mul_one]))
  rw [_root_.map_sub,_root_.map_pow,Bivariate.swap_Y,Bivariate.swap_C,← _root_.map_pow] at sw
  have hi : Irreducible ((i.prodQ K).map C - C (X ^ i.n)) :=
    Associated.irreducible ⟨-1,by simp [neg_sub]⟩ sw
  have hh : ((i.prodQ K).map C - C (X ^ i.n)).Monic := by
    refine (hm.map C).sub_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree (hm.map C).ne_zero,hm.natDegree_map,d]
    norm_num
  have h := (hh.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hi
  rw [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,_root_.map_pow,
    RatFunc.algebraMap_X] at h
  exact h

/-- The generic eliminant loses no points or information about y.
At each root, y must be T/H(x) since T is nonzero. -/
theorem generic_parameter {E : Type} [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] (x : E) :
    x ∈ (i.eliminant K).rootSet E ↔
      ∃! y : E, y^i.n = aeval x (i.Q K) ∧
        y * aeval x (i.H K) = algebraMap (RatFunc K) E RatFunc.X := by
  have hn := (i.monic_degree K).2.2.1
  have ht : algebraMap (RatFunc K) E RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  rw [mem_rootSet_of_ne (i.generic_irreducible K).ne_zero,eliminant,_root_.map_sub,
    aeval_map_algebraMap,aeval_C,_root_.map_pow,prodQ,_root_.map_mul,_root_.map_pow,
    sub_eq_zero]
  constructor
  · intro e
    have h : aeval x (i.H K) ≠ 0 := by
      intro h0
      rw [h0,zero_pow hn.ne',mul_zero] at e
      exact pow_ne_zero _ ht e.symm
    refine ⟨_ / aeval x (i.H K),⟨?_,div_mul_cancel₀ _ h⟩,?_⟩
    · rw [div_pow,← e,mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
    · exact fun y hy => (eq_div_iff h).mpr hy.2
  · rintro ⟨y,⟨hy,he⟩,_⟩
    rw [← hy,← mul_pow,he]

section GenericPoint
open TailBasis
variable (E : Type) [Field E] [Algebra (RatFunc K) E]

local instance viaBase : Algebra K E :=
  ((algebraMap (RatFunc K) E).comp (algebraMap K (RatFunc K))).toAlgebra

local instance viaBase_tower : IsScalarTower K (RatFunc K) E :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Chart maps to E over the generic value T. The K-algebra structure
on E is induced from K → K(T) → E. -/
abbrev GenericPoint :=
  { f : chart (i.Q K) i.n →ₐ[K] E //
    f (parameter (i.Q K) (i.H K) i.n) = algebraMap (RatFunc K) E RatFunc.X }

/-- The generic points are embeddings of the entire affine coordinate
ring. For a nonzero kernel element, finiteness over K[T] would then
put a nonzero polynomial in T into the same kernel. -/
theorem generic_injective (f : i.GenericPoint K E) : Function.Injective f.val := by
  let _ := i.chart_domain K
  obtain ⟨hq,hh,hn,d⟩ := i.monic_degree K
  obtain ⟨b⟩ := rank23 _ _ _ hq hh hn d
  let _ := cover (i.Q K) (i.H K) i.n
  let _ := coverModule (i.Q K) (i.H K) i.n
  let _ : Module.Finite K[X] (chart (i.Q K) i.n) := Module.Finite.of_basis b
  apply (injective_iff_map_eq_zero f.val).mpr
  intro z hz
  by_contra h
  obtain ⟨p,hp,r,hr⟩ :=
    (IsAlgebraic.of_finite K[X] z).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero h)
  change aeval (parameter (i.Q K) (i.H K) i.n) p = z * r at hr
  have eq := congrArg f.val hr
  rw [← aeval_algHom_apply,f.property,_root_.map_mul,hz,zero_mul] at eq
  let φ := IsScalarTower.toAlgHom K (RatFunc K) E
  change aeval (φ RatFunc.X) p = 0 at eq
  rw [aeval_algHom_apply] at eq
  exact RatFunc.transcendental_X ⟨p,hp,φ.injective (eq.trans (map_zero φ).symm)⟩

private theorem point_inc (f : i.GenericPoint K E) :
    f.val.comp (inc (i.Q K) i.n) = aeval (f.val (inc (i.Q K) i.n X)) :=
  Polynomial.algHom_ext (aeval_X _).symm

private theorem point_eqs (f : i.GenericPoint K E) (x : E)
    (hx : f.val (inc (i.Q K) i.n X) = x) :
    f.val (y (i.Q K) i.n) ^ i.n = aeval x (i.Q K) ∧
      f.val (y (i.Q K) i.n) * aeval x (i.H K) = algebraMap (RatFunc K) E RatFunc.X := by
  rw [← hx,← i.point_inc K E f,AlgHom.comp_apply,AlgHom.comp_apply,
    ← _root_.map_pow,power,← _root_.map_mul]
  exact ⟨rfl,f.property⟩

def pointRoot (f : i.GenericPoint K E) : (i.eliminant K).rootSet E := by
  let x := f.val (inc (i.Q K) i.n X)
  obtain ⟨hy,ht⟩ := i.point_eqs K E f x rfl
  refine ⟨x,?_⟩
  rw [mem_rootSet_of_ne (i.generic_irreducible K).ne_zero,eliminant,_root_.map_sub,
    aeval_map_algebraMap,aeval_C,_root_.map_pow,prodQ,_root_.map_mul,_root_.map_pow,
    sub_eq_zero,← hy,← mul_pow,ht]

/-- The Galois permutation set of the eliminant is exactly the set
of maps from the affine coordinate ring above T. -/
def genericPointEquiv : i.GenericPoint K E ≃ (i.eliminant K).rootSet E := by
  refine Equiv.ofBijective (i.pointRoot K E) ⟨?_,?_⟩
  · intro f g h
    have hx : f.val (inc (i.Q K) i.n X) = g.val (inc (i.Q K) i.n X) :=
      congrArg Subtype.val h
    have e : f.val.comp (inc (i.Q K) i.n) = g.val.comp (inc (i.Q K) i.n) :=
      Polynomial.algHom_ext hx
    have hy := (i.generic_parameter K _).mp (i.pointRoot K E g).property
    have he := hy.unique (i.point_eqs K E f _ hx) (i.point_eqs K E g _ rfl)
    have hh : f.val.toRingHom = g.val.toRingHom := AdjoinRoot.ringHom_ext
      (congrArg AlgHom.toRingHom e) he
    exact Subtype.ext (AlgHom.ext (fun a => DFunLike.congr_fun hh a))
  · intro x
    obtain ⟨b,⟨hb,ht⟩,_⟩ := (i.generic_parameter K _).mp x.property
    let p := (X ^ i.n - C (i.Q K) : K[X][X])
    have e : eval₂ (↑(aeval (R := K) x.val) : K[X] →+* E) b p = 0 := by
      unfold p
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
      exact hb
    let f := AdjoinRoot.liftAlgHom p (aeval x.val) b e
    have hf : f (parameter (i.Q K) (i.H K) i.n) = algebraMap (RatFunc K) E RatFunc.X := by
      rw [parameter,_root_.map_mul]
      change f (AdjoinRoot.root p) * f (AdjoinRoot.of p (i.H K)) = _
      unfold f
      rw [AdjoinRoot.liftAlgHom_root,AdjoinRoot.liftAlgHom_of]
      exact ht
    refine ⟨⟨f,hf⟩,Subtype.ext ?_⟩
    change f (AdjoinRoot.of p X) = x.val
    unfold f
    rw [AdjoinRoot.liftAlgHom_of,aeval_X]

/-- Postcomposition of chart maps by field automorphisms over K(T). -/
def pointConjugate (σ : E ≃ₐ[RatFunc K] E) (f : i.GenericPoint K E) :
    i.GenericPoint K E := by
  refine ⟨(σ.toAlgHom.restrictScalars K).comp f.val,?_⟩
  change σ (f.val _) = _
  rw [f.property,σ.commutes]

section FunctionField

variable (F : Type) [Field F] [Algebra K F] [Algebra (chart (i.Q K) i.n) F]
    [IsScalarTower K (chart (i.Q K) i.n) F] [IsFractionRing (chart (i.Q K) i.n) F]

/-- Embeddings of the function field of the chart over the parameter T. -/
abbrev FunctionPoint :=
  { g : F →ₐ[K] E // g (algebraMap (chart (i.Q K) i.n) F
    (parameter (i.Q K) (i.H K) i.n)) = algebraMap (RatFunc K) E RatFunc.X }

/-- Every generic point extends uniquely to a function field embedding. -/
def functionPointEquiv : i.GenericPoint K E ≃ i.FunctionPoint K E F where
  toFun f := by
    refine ⟨IsFractionRing.liftAlgHom (i.generic_injective K E f),?_⟩
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    exact f.property
  invFun g := ⟨g.val.comp (IsScalarTower.toAlgHom K (chart (i.Q K) i.n) F),g.property⟩
  left_inv f := by
    apply Subtype.ext
    apply AlgHom.ext
    intro z
    exact IsFractionRing.lift_algebraMap (g := f.val.toRingHom) (i.generic_injective K E f) z
  right_inv g := by
    apply Subtype.ext
    apply AlgHom.ext
    intro z
    have e : (IsFractionRing.lift (g := (g.val.comp
        (IsScalarTower.toAlgHom K (chart (i.Q K) i.n) F)).toRingHom)
        (i.generic_injective K E ⟨_,g.property⟩) : F →+* E) = g.val.toRingHom :=
      IsFractionRing.lift_unique _ (fun _ => rfl)
    exact DFunLike.congr_fun e z

end FunctionField

end GenericPoint

abbrev Closure := (i.eliminant K).SplittingField
abbrev Sheets := ↥((i.eliminant K).rootSet (i.Closure K))

theorem generic_action :
    MulAction.IsPretransitive (i.eliminant K).Gal (i.Sheets K) ∧
      Function.Injective (MulAction.toPermHom (i.eliminant K).Gal (i.Sheets K)) := by
  refine ⟨⟨fun x y => ?_⟩,?_⟩
  · have h := i.generic_irreducible K
    have hx := minpoly.eq_of_irreducible h (mem_rootSet.mp x.2).2
    have hy := minpoly.eq_of_irreducible h (mem_rootSet.mp y.2).2
    obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (i.Closure K)).mp (hy.symm.trans hx)
    exact ⟨g,Subtype.ext hg⟩
  · intro g g' h
    apply Gal.ext
    intro x hx
    exact congrArg (fun p : Equiv.Perm (i.Sheets K) => (p ⟨x,hx⟩).val) h

instance chartAction : MulAction (i.eliminant K).Gal (i.GenericPoint K (i.Closure K)) where
  smul := i.pointConjugate K (i.Closure K)
  one_smul _ := by apply Subtype.ext; rfl
  mul_smul _ _ _ := by apply Subtype.ext; rfl

theorem point_equivariant (g : (i.eliminant K).Gal) (f : i.GenericPoint K (i.Closure K)) :
    i.genericPointEquiv K (i.Closure K) (g • f) =
      g • i.genericPointEquiv K (i.Closure K) f := rfl

theorem generic_chart_action :
    MulAction.IsPretransitive (i.eliminant K).Gal (i.GenericPoint K (i.Closure K)) ∧
      Function.Injective
        (MulAction.toPermHom (i.eliminant K).Gal (i.GenericPoint K (i.Closure K))) := by
  let e := i.genericPointEquiv K (i.Closure K)
  obtain ⟨ht,hf⟩ := i.generic_action K
  refine ⟨⟨fun f f' => ?_⟩,?_⟩
  · obtain ⟨g,hg⟩ := ht.exists_smul_eq (e f) (e f')
    exact ⟨g,e.injective hg⟩
  · intro g g' h
    apply hf
    apply Equiv.ext
    intro x
    obtain ⟨f,rfl⟩ := e.surjective x
    exact congrArg (fun p : Equiv.Perm (i.GenericPoint K (i.Closure K)) => e (p f)) h

/-- The splitting field is generated over K(T) by the images of these
embeddings. In characteristic 23, generic_galois then identifies
a Galois closure of the actual chart. -/
theorem generic_generated :
    letI := i.chart_domain K
    Algebra.adjoin (RatFunc K)
      (⋃ f : i.FunctionPoint K (i.Closure K) (FractionRing (TailBasis.chart (i.Q K) i.n)),
        Set.range f.val) = ⊤ := by
  let _ := i.chart_domain K
  let F := FractionRing (TailBasis.chart (i.Q K) i.n)
  let e := (i.functionPointEquiv K (i.Closure K) F).symm.trans
    (i.genericPointEquiv K (i.Closure K))
  apply eq_top_iff.mpr
  rw [← SplittingField.adjoin_rootSet (i.eliminant K)]
  apply Algebra.adjoin_mono
  intro x hx
  obtain ⟨f,hf⟩ := e.surjective ⟨x,hx⟩
  refine Set.mem_iUnion.mpr ⟨f,algebraMap (TailBasis.chart (i.Q K) i.n) F
    (TailBasis.inc (i.Q K) i.n X),?_⟩
  exact congrArg Subtype.val hf

variable [CharP K 23]

theorem generic_separable : (i.eliminant K).Separable := by
  have hz : (23 : K) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 23
  have hu := i.unit_cofactor K (by rw [hz]; exact ⟨1,pow_one _⟩)
  have hc : i.critical K ≠ 0 := by
    cases i
    · exact fun h => by
        have e : (prim7.critical K).natDegree = 8 := by rw [critical]; compute_degree!
        rw [h,natDegree_zero] at e
        contradiction
    · exact fun h => by
        have e : (prim8.critical K).natDegree = 4 := by rw [critical]; compute_degree!
        rw [h,natDegree_zero] at e
        contradiction
    · exact one_ne_zero
    · exact one_ne_zero
  obtain ⟨_,hh,hn,_⟩ := i.monic_degree K
  apply (separable_iff_derivative_ne_zero (i.generic_irreducible K)).mpr
  rw [eliminant,derivative_sub,derivative_C,sub_zero,derivative_map]
  apply Polynomial.map_ne_zero
  have d : derivative (i.prodQ K) = i.H K ^ (i.n - 1) * (i.critical K * i.cofactor K) := by
    rw [prodQ,derivative_mul,derivative_pow,← i.jacobian,map_natCast]
    rw [show i.H K ^ i.n = i.H K ^ (i.n - 1) * i.H K by rw [← pow_succ,Nat.sub_add_cancel hn]]
    ring
  rw [d]
  exact mul_ne_zero (pow_ne_zero _ hh.ne_zero) (mul_ne_zero hc hu.ne_zero)

theorem generic_galois : IsGalois (RatFunc K) (i.Closure K) :=
  IsGalois.of_separable_splitting_field (i.generic_separable K)

theorem generic_sheets : Fintype.card (i.Sheets K) = 23 :=
  (card_rootSet_eq_natDegree (i.generic_separable K) (SplittingField.splits _)).trans
    (i.generic_degree K)

theorem generic_points : Nat.card (i.GenericPoint K (i.Closure K)) = 23 := by
  rw [Nat.card_congr (i.genericPointEquiv K (i.Closure K)),Nat.card_eq_fintype_card]
  exact i.generic_sheets K

/-- The 23 distinct function field embeddings into this splitting field. -/
theorem generic_embeddings :
    letI := i.chart_domain K
    Nat.card (i.FunctionPoint K (i.Closure K)
      (FractionRing (TailBasis.chart (i.Q K) i.n))) = 23 := by
  let _ := i.chart_domain K
  rw [← Nat.card_congr (i.functionPointEquiv K (i.Closure K) _)]
  exact i.generic_points K

theorem generic_preprimitive :
    MulAction.IsPreprimitive (i.eliminant K).Gal (i.GenericPoint K (i.Closure K)) := by
  let _ := (i.generic_chart_action K).1
  apply MulAction.IsPreprimitive.of_prime_card
  rw [i.generic_points K]
  decide

/-- A global 23-cycle. This argument makes no identification of the
decomposition group or inertia at infinity. -/
theorem generic_cycle : ∃ σ : (i.eliminant K).Gal, orderOf σ = 23 ∧
    (MulAction.toPermHom (i.eliminant K).Gal (i.GenericPoint K (i.Closure K)) σ).IsCycle := by
  classical
  let G := (i.eliminant K).Gal
  let P := i.GenericPoint K (i.Closure K)
  let _ : Fintype P := Fintype.ofEquiv (i.Sheets K) (i.genericPointEquiv K (i.Closure K)).symm
  have hcard : Fintype.card P = 23 :=
    (Fintype.card_congr (i.genericPointEquiv K (i.Closure K))).trans (i.generic_sheets K)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by rw [hcard]; decide)
  obtain ⟨ht,hf⟩ := i.generic_chart_action K
  have he : Fintype.card (MulAction.orbit G x) = 23 :=
    (Fintype.card_congr (Equiv.ofBijective
      (fun z : MulAction.orbit G x => z.val) ⟨Subtype.val_injective,
        fun y => ⟨⟨y,ht.exists_smul_eq x y⟩,rfl⟩⟩)).trans hcard
  have hd : 23 ∣ Fintype.card G := by
    rw [← MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x,he]
    exact dvd_mul_right _ _
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card 23 hd
  refine ⟨g,hg,Equiv.Perm.isCycle_of_prime_order'' ?_ ?_⟩
  · rw [hcard]
    decide
  · rw [orderOf_injective _ hf,hg,hcard]

end Mathieu.LocalTails.Tail
