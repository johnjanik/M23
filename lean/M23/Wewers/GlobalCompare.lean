import M23.Wewers.GlobalCompareAux

/-! Base change of the global normalization, with both maps retained.
The isomorphism identifies every global integral function in the
specified embedding of function fields. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct

variable {A B S T E : Type} [CommRing A] [Field B] [CommRing S] [CommRing T] [IsDomain T]
  [Field E] [Algebra B E]
local notation "L" => FractionRing T
local notation "j" => algebraMap T (FractionRing T)

def Compared (α : A →+* B) (f : A →+* S) (g : S →+* T) (ι : E →+* L) : Prop :=
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((algebraMap B E).comp α).toAlgebra
  let D := integralClosure A E
  ∃ e : S ⊗[A] D ≃ₐ[S] T, ∀ s : S, ∀ z : D, j (e (s ⊗ₜ[A] z)) = j (g s) * ι z.val

def Generates (g : S →+* T) (ι : E →+* L) : Prop :=
  ∀ M : Subring T, (∀ s, g s ∈ M) → (∀ t : T, j t ∈ ι.range → t ∈ M) → M = ⊤

variable [IsDomain A] [IsLocalRing S] [IsNoetherianRing S] [IsIntegrallyClosed T]

theorem compare (α : A →+* B) (hα : let := α.toAlgebra; IsFractionRing A B)
    (f : A →+* S) (hf : f.Flat) (g : S →+* T) (hg : g.Finite)
    (ι : E →+* L) (square : ∀ a, ι (algebraMap B E (α a)) = j (g (f a)))
    (li : ∃ (n : ℕ) (b : Module.Basis (Fin n) B E),
      let := ((j).comp g).toAlgebra
      LinearIndependent S (fun i => ι (b i)))
    (gen : Generates g ι) : Compared α f g ι :=
  compareL α hα f hf g hg ι square li gen

end Mathieu.LocalTails.Global
