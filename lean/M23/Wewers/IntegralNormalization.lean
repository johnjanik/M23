import M23.Wewers.IntegralCoordinates
import M23.Wewers.IntegralNormalInjective

/-! Normalization of the completed target in the field of the indicated
Kummer branch. Both coordinates of the extension are specified. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing

def Normalization {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x y : B) : Prop :=
  Function.Injective g ∧ g.Finite ∧ ∃ _ : IsDomain B,
    let ι := algebraMap B (FractionRing B)
    let := g.toAlgebra
    IsIntegralClosure B A (FractionRing B) ∧
    ∀ L : Subfield (FractionRing B), (∀ r, ι (g r) ∈ L) → ι x ∈ L → ι y ∈ L → L = ⊤

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]

def Normalized (i : Tail) (η b c : R) : Prop :=
  ∃ (hc : ¬ IsUnit c) (hd : ¬ IsUnit (c^253))
    (g : Hat (c^253) hd →+* Hat c hc) (Z W : Hat c hc),
    let a := img c hc (u c)
    let t := img c hc (v c)
    i.NodeSolution (completedResidue c hc) (coeff c hc η) (coeff c hc b) a t Z ∧
    Z*W = 1 ∧ g (img (c^253) hd (u (c^253))) = (a^23*Z)^11 ∧
    g (img (c^253) hd (v (c^253))) = (t^23*W)^11 ∧
    (∀ r, g (coeff (c^253) hd r) = coeff c hc r) ∧ a*t = coeff c hc c ∧
    Normalization g (a^23*Z) (1+a^i.conductor)

theorem normalize {i : Tail} {η b c : R} (h : Cover i η b c) (hn : c ≠ 0)
    (h2 : IsUnit (2 : R)) : Normalized i η b c := by
  obtain ⟨hc,hd,g,Z,W,hs,hw,ga,gb,hg,hp⟩ := h
  have hf := finite_map g hg hw ga gb
  obtain ⟨hdom,hclosed⟩ := hat_normal c hc hn h2
  refine ⟨hc,hd,g,Z,W,hs,hw,ga,gb,hg,hp,hat_injective (pow_ne_zero _ hn) h2 hf,
    hf,hdom,?_,node_generation i g hf hg hw (prod_ne_zero hc hn)⟩
  let := g.toAlgebra
  have : Module.Finite (Hat (c^253) hd) (Hat c hc) := hf
  exact IsIntegralClosure.of_isIntegrallyClosed _ _ _

end Mathieu.LocalTails.IntegralNode
