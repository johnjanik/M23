import M23.Wewers.GlobalEmbedding
import M23.Wewers.GlobalCoordinates

/-! The generic morphism into the completed chart. Both Kummer
coordinates are fixed, including the scalar at the primitive end. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central IntegralNode IsLocalRing
variable {R A k : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Field k]
local notation "K" => FractionRing R
local notation "ρ" => algebraMap R (FractionRing R)
local notation "L" => FractionRing A
local notation "l" => algebraMap A (FractionRing A)

def Coordinates (η ζ : R) (j : Position) (rev : Bool) (e : R →+* A)
    (x y : A) (ι : Central.Cover (ρ η) (ρ ζ) j →+* L) : Prop :=
  let P := equation (ρ η) (ρ ζ) j
  (∀ r, ι (AdjoinRoot.of P (RatFunc.C (ρ r))) = l (e r)) ∧
  ι (AdjoinRoot.of P RatFunc.X) = oriented rev (l x) ∧
  ι (AdjoinRoot.root P) = factor rev j (l (e ζ)) * l y

theorem field_at_node {η ζ : R} (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12)
    (j : Position) (rev : Bool) (d : R) (hd : d ≠ 0)
    (e : R →+* A) (he : Function.Injective e) (f : Chart d →+* A)
    (hf : Function.Injective f) (hc : ∀ r, f (algebraMap R _ r) = e r)
    {ψ : A →+* k} {a t Z : A}
    (hs : (side rev j).NodeSolution ψ (e η) (e (ζ^exponent (mark rev j))) a t Z)
    (hu : f (u d) = (a^23*Z)^11) (hn : a^23*Z ≠ 0) :
    let E := Central.Cover (ρ η) (ρ ζ) j
    ∃ ι : E →+* L,
      Coordinates η ζ j rev e (a^23*Z) (1+a^(side rev j).conductor) ι ∧
      ∀ r, ι (algebraMap (quotientBase K) E (chartBase K d rev r)) = l (f r) := by
  have il := IsFractionRing.injective A L
  have i : Function.Injective ((l).comp e) := il.comp he
  let σ : K →+* L := IsFractionRing.lift i
  have sc (r : R) : σ (ρ r) = l (e r) := IsFractionRing.lift_algebraMap i r
  have hC (r : R) : ((l).comp f) (algebraMap R _ r) = σ (ρ r) := by
    rw [RingHom.comp_apply,hc,sc]
  have hU : ((l).comp f) (u d) = l (a^23*Z)^11 := by rw [RingHom.comp_apply,hu,map_pow]
  have tr := axis d hd _ (il.comp hf) σ hC _ hU rev
  have hX := (map_ne_zero_iff (l) il).mpr hn
  rw [map_pow e] at hs
  have hY := marked_solution rev j hs (l) (hη.map_of_injective i) (hz.map_of_injective i) hX
  have hY' : (factor rev j (l (e ζ)) * l (1+a^(side rev j).conductor))^23 =
      value (11-jump j) (σ (ρ η)) (location (σ (ρ ζ)) (flip j)) (oriented rev (l (a^23*Z))) := by
    rw [sc,sc];exact hY
  obtain ⟨ι,hc',hx,hy⟩ := lift_generic σ (ρ η) (ρ ζ) j _ _ tr hY'
  exact ⟨ι,⟨fun r => (hc' _).trans (sc r),hx,hy⟩,square d rev _ σ hC _ hU hX ι hc' hx⟩

end Mathieu.LocalTails.Global
