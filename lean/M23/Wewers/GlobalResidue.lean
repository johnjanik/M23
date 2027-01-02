import M23.Wewers.GlobalCentral

/-! On the normalized integral model, horizontal transport reduces
to z ↦ 2z. Every automorphism fixing the intermediate line acts
trivially on the reduced central component. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central Central.Branch Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharP (ResidueField R) 23]
local notation "K" => FractionRing R
local notation "k" => ResidueField R
local notation "ρ" => IsLocalRing.residue R
local notation "ι" => algebraMap R (FractionRing R)
local notation "B" => RatFunc (FractionRing R)
local notation "D" => RatFunc (ResidueField R)
local notation "z₀" => (RatFunc.X : RatFunc (ResidueField R))

def Residual (π η ζ : R) (j : Position) : Prop :=
  let U := equation (ι η) (ι ζ) j
  let E := AdjoinRoot U
  let u := AdjoinRoot.of U
  let a := u RatFunc.X
  let M := (verticalPrime R).primeCompl
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsLocalRing O)
    (_ : IsDiscreteValuationRing O) (i : O →+* E) (r : O →+* D)
    (x y t : O) (α : D ≃ₐ[k] D),
    Function.Injective i ∧ Function.Surjective r ∧
    RingHom.ker r = maximalIdeal O ∧ maximalIdeal O = Ideal.span {t} ∧
    i t = u (RatFunc.C (ι π)) ∧
    (∀ w, (∃ s : M, (u.comp (generic R)).IsIntegralElem (u (generic R s) * w)) ↔
      ∃ v, i v = w) ∧
    i x = a ∧ r x = z₀^23 ∧ r (x^11) = z₀^253 ∧
    i y = AdjoinRoot.root U ∧ r y = reducedY (ρ ζ) j ∧ α z₀ = RatFunc.C 2 * z₀ ∧
    (∀ σ : E ≃+* E, (∀ c, σ (u (RatFunc.C c)) = u (RatFunc.C c)) →
      σ a = u (RatFunc.C (ι η)) * a → ∀ b, ∃ c, i c = σ (i b) ∧ r c = α (r b)) ∧
    ∀ τ : E ≃+* E, (∀ c, τ (u c) = u c) → ∀ b, ∃ c, i c = τ (i b) ∧ r c = r b

set_option maxHeartbeats 1100000 in
theorem residual {π η ζ : R} {j : Position} (hz : IsPrimitiveRoot (ρ ζ) 12)
    (H : CentralOrder π η ζ j) : Residual π η ζ j := by
  let U := equation (ι η) (ι ζ) j
  let V := equation 2 (ρ ζ) j
  let u := AdjoinRoot.of U
  let v := AdjoinRoot.of V
  obtain ⟨hu,hv,A,cr,dom,loc,dvr,alg,l,m,_,hl,hm,gen,ord,scale⟩ := H
  have : Fact (Irreducible U) := ⟨hu⟩
  have : Fact (Irreducible V) := ⟨hv⟩
  obtain ⟨O,cr',dom',loc',dvr',g,i,r,Y,inj,sur,kr,max,ic,rc,iy,ry,im,act⟩ := ord
  obtain ⟨e,δ,α,hx,hy,ht,hd,_,comm,ha,_,_⟩ := reduced_action hz j
  let x := g (algebraMap R[X] A X)
  have rx : r x = v RatFunc.X := by
    unfold x
    rw [rc,RingHom.comp_apply,hm,map_X,RatFunc.algebraMap_X]
  refine ⟨O,cr',dom',loc',dvr',i,e.toRingEquiv.toRingHom.comp r,x,Y,
    g (algebraMap R[X] A (C π)),α,inj,e.surjective.comp sur,?_,max,?_,
    fun w => (gen w).symm.trans (im w),?_,?_,?_,iy,?_,ha,?_,?_⟩
  · exact (RingHom.ker_comp_of_injective r (f := e.toRingEquiv.toRingHom) e.injective).trans kr
  · rw [ic,RingHom.comp_apply,hl,generic_C]
  · unfold x
    rw [ic,RingHom.comp_apply,hl,generic_X]
  · exact (congrArg e rx).trans hx
  · change e (r (x^11)) = _
    rw [map_pow r,rx]
    exact ht
  · exact (congrArg e ry).trans hy
  · intro σ hc hs b
    have hδ (c : k) : δ (v (RatFunc.C c)) = v (RatFunc.C c) := (δ.restrictScalars k).commutes c
    obtain ⟨c,hi,hr⟩ := act σ δ.toRingEquiv (scale σ δ.toRingEquiv hc hδ hs hd) b
    refine ⟨c,hi,?_⟩
    exact (congrArg e hr).trans (comm _).symm
  · intro τ hτ b
    obtain ⟨c,hi,hr⟩ := act τ (RingEquiv.refl _) (fun a => ⟨a,hτ _,rfl⟩) b
    exact ⟨c,hi,congrArg e hr⟩

end Mathieu.LocalTails.Global
