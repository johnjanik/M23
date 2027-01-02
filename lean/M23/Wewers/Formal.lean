import M23.Wewers.Adic
import M23.Wewers.AdicUnique
import M23.Wewers.Boundary
import M23.Wewers.Coefficients

/-!
One coefficient-adic affine patch, starting at the closed boundary.
The completed punctured base T can differ from the base R of the chart.
We require finite closed pairs and a surjective difference on that fibre.
The single-divisor construction supplies both conditions.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine
open TensorProduct IsLocalization

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  {A C W : Type} [CommRing A] [CommRing C] [CommRing W]
  [Algebra S A] [Algebra S C] [Algebra S W]
  [Algebra R A] [Algebra R C] [Algebra R W]
  [IsScalarTower R S A] [IsScalarTower R S C] [IsScalarTower R S W]

/-- Change the scalars of the closed patch from the residue base to the
coefficient ring. The underlying pairs and both projections stay fixed. -/
theorem Pairs.finite_restrict (f : A →ₐ[S] W) (g : C →ₐ[S] W)
    [Module.Finite S (Pairs f g)] :
    Module.Finite R (Pairs (f.restrictScalars R) (g.restrictScalars R)) := by
  let := ((algebraMap S (Pairs f g)).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S (Pairs f g) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := Module.Finite.trans (R := R) (A := S) (M := Pairs f g)
  let p := (Pairs.left f g).restrictScalars R
  let q := (Pairs.right f g).restrictScalars R
  obtain ⟨F,hF,_⟩ := Pairs.lift (f.restrictScalars R) (g.restrictScalars R) p q
    (fun b => b.property)
  apply Module.Finite.of_surjective F.toLinearMap
  intro b
  exact ⟨⟨b.val,b.property⟩, Pairs.ext _ _ (AlgHom.congr_fun hF.1 _) (AlgHom.congr_fun hF.2 _)⟩
end

section
variable {S : Type} [CommRing S]
  [IsNoetherianRing S] (t : S)
  {A C : Type} [CommRing A] [CommRing C] [Algebra S A] [Algebra S C]
  [Algebra (Hat t) C] [IsScalarTower S (Hat t) C]

/-- The two closed-fibre inputs of adic patching for a single-divisor
chart over the residue base S. -/
theorem closed_chart (U : Type) [CommRing U] [Algebra S U] [Away t U]
    [Algebra U A] [IsScalarTower S U A] [Module.Finite U A] [Module.Finite (Hat t) C]
    [IsAdicComplete (Ideal.span {algebraMap S C t}) C]
    (j : C →ₐ[Hat t] (Hat t ⊗[S] A)) [Algebra C (Hat t ⊗[S] A)]
    [Away (algebraMap (Hat t) C (inc t t)) (Hat t ⊗[S] A)]
    (hj : ∀ c, algebraMap C (Hat t ⊗[S] A) c = j c)
    (hc : IsLeftRegular (algebraMap S C t)) :
    let f := openMap t A
    let g := j.restrictScalars S
    Module.Finite S (Pairs f g) ∧ ∀ x, ∃ a c, x = f a - g c := by
  have := (effective t U j hj hc).finite
  refine ⟨this, ?_⟩
  intro x
  obtain ⟨a,c,h⟩ := dense_overlap t j hj 0 x
  rw [pow_zero, one_smul] at h
  refine ⟨a,-c,?_⟩
  rw [map_neg, sub_neg_eq_add]
  exact h
end

section
variable {R T A C V W : Type} [CommRing R] [CommRing T] [CommRing A] [CommRing C]
  [CommRing V] [CommRing W] [Algebra R A] [Algebra R C] [Algebra R V] [Algebra R W]
  [Algebra R T] [Algebra T V] [Algebra T W] [IsScalarTower R T V] [IsScalarTower R T W]
  [Algebra.FormallyEtale T V] [Algebra.FormallyEtale T W]
  (f : A →ₐ[R] W) (l : C →ₐ[R] V) (π : R)
  [IsAdicComplete (Ideal.span {π}) R]
  [IsAdicComplete (Ideal.span {algebraMap R A π}) A]
  [IsAdicComplete (Ideal.span {algebraMap R C π}) C]
  [IsAdicComplete (Ideal.span {algebraMap R V π}) V]
  [IsAdicComplete (Ideal.span {algebraMap R W π}) W]

local notation "I" => Ideal.span {algebraMap R V π}
local notation "J" => Ideal.span {algebraMap R W π}

/-- Lift the closed boundary over T, then build the complete finite
R-algebra of pairs. The right restriction on the closed fibre must use
the specified identification e, including its labelling. -/
theorem patch_adic_boundary (hreg : IsLeftRegular (algebraMap R W π))
    (e : (V ⧸ I) ≃ₐ[T] (W ⧸ J))
    {A' C' : Type} [CommRing A'] [CommRing C'] [Algebra R A'] [Algebra R C']
    (f' : A' →ₐ[R] (W ⧸ J)) (g' : C' →ₐ[R] (W ⧸ J)) [Module.Finite R (Pairs f' g')]
    (a : A →ₐ[R] A') (c : C →ₐ[R] C')
    (hf : ∀ x, Ideal.Quotient.mk J (f x) = f' (a x))
    (hg : ∀ x, e (Ideal.Quotient.mk I (l x)) = g' (c x))
    (sa : Function.Surjective a) (sc : Function.Surjective c)
    (ka : ∀ x, a x = 0 ↔ algebraMap R A π ∣ x)
    (kc : ∀ x, c x = 0 ↔ algebraMap R C π ∣ x)
    (diff : ∀ x, ∃ u v, x = f' u - g' v) :
    ∃! u : V ≃ₐ[T] W, (∀ v, Ideal.Quotient.mk J (u v) = e (Ideal.Quotient.mk I v)) ∧
      Pairs.AdicPatch f ((u.restrictScalars R).toAlgHom.comp l) π := by
  obtain ⟨u, hu, unique⟩ := boundary_lift I J e
  refine ⟨u, ⟨hu, ?_⟩, fun v hv => unique v hv.1⟩
  apply Pairs.adic_patch f _ π hreg f' g' a c (Ideal.Quotient.mkₐ R J)
    hf (fun x => (hu (l x)).trans (hg x)) sa sc ka kc _ diff
  intro x
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

end
end Mathieu.LocalTails.Affine
