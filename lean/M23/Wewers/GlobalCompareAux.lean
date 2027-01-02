import M23.Wewers.GlobalLocal
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Base change of the global normalization, with both maps retained.
The isomorphism identifies every global integral function in the
specified embedding of function fields. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct

variable {A B S T E : Type} [CommRing A] [Field B] [CommRing S] [CommRing T] [IsDomain T]
  [Field E] [Algebra B E]
variable {L : Type} [Field L] [Algebra T L] [IsFractionRing T L]
local notation "j" => algebraMap T L

def ComparedL (α : A →+* B) (f : A →+* S) (g : S →+* T) (ι : E →+* L) : Prop :=
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((algebraMap B E).comp α).toAlgebra
  let D := integralClosure A E
  ∃ e : S ⊗[A] D ≃ₐ[S] T, ∀ s : S, ∀ z : D, j (e (s ⊗ₜ[A] z)) = j (g s) * ι z.val

def GeneratesL (g : S →+* T) (ι : E →+* L) : Prop :=
  ∀ M : Subring T, (∀ s, g s ∈ M) → (∀ t : T, j t ∈ ι.range → t ∈ M) → M = ⊤

variable [IsDomain A] [IsLocalRing S] [IsNoetherianRing S] [IsIntegrallyClosed T]

set_option maxHeartbeats 220000 in
omit [IsDomain T] in
theorem compareL (α : A →+* B) (hα : let := α.toAlgebra; IsFractionRing A B)
    (f : A →+* S) (hf : f.Flat) (g : S →+* T) (hg : g.Finite)
    (ι : E →+* L) (square : ∀ a, ι (algebraMap B E (α a)) = j (g (f a)))
    (li : ∃ (n : ℕ) (b : Module.Basis (Fin n) B E),
      let := ((j).comp g).toAlgebra
      LinearIndependent S (fun i => ι (b i)))
    (gen : GeneratesL g ι) : ComparedL α f g ι := by
  let := α.toAlgebra
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((algebraMap B E).comp α).toAlgebra
  let := ((j).comp g).toAlgebra
  let := ((algebraMap S L).comp f).toAlgebra
  have : IsScalarTower S T L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite S T := hg
  have : Module.Flat A S := hf
  let φ : E →ₐ[A] L := { ι with commutes' := square }
  let ψ := IsScalarTower.toAlgHom S T L
  have : Module.Finite S ψ.range := Module.Finite.of_surjective ψ.rangeRestrict.toLinearMap
    (fun y => by obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩)
  let D := integralClosure A E
  let h := extend S (φ.comp D.val)
  obtain ⟨n,b,hb⟩ := li
  have hi : Function.Injective h := sub_injective φ (extend_injective φ b hb) D
  have hl : h.range ≤ ψ.range := by
    apply extend_le
    intro x hx
    have hx' : IsIntegral S (φ x) := ((show IsIntegral A x from hx).map φ).tower_top
    exact IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral T (φ x) from hx'.tower_top)
  have hr : ψ.range ≤ h.range := by
    have hr' := gen (h.range.toSubring.comap (j)) (fun s => h.range.algebraMap_mem s) (by
      intro t ht
      obtain ⟨x,hx⟩ := ht
      have hm : φ x ∈ ψ.range := ⟨t,hx.symm⟩
      obtain ⟨a,ha,hd⟩ := integral_multiple φ b hb ψ.range x hm
      change j t ∈ h.range
      rw [← hx]
      change φ x ∈ h.range
      have hz : algebraMap A S a • φ x ∈ h.range := by
        rw [algebraMap_smul,← map_smul]
        exact extend_range φ D _ hd
      obtain ⟨u,hu⟩ := ha.exists_left_inv
      have hzz : u • algebraMap A S a • φ x ∈ h.range := h.range.toSubmodule.smul_mem u hz
      simpa only [smul_smul,hu,one_smul] using hzz)
    rintro _ ⟨t,rfl⟩
    exact (show t ∈ h.range.toSubring.comap (j) by rw [hr']; trivial)
  let ψe := AlgEquiv.ofInjective ψ (IsFractionRing.injective T L)
  let eh := (AlgEquiv.ofInjective h hi).trans (Subalgebra.equivOfEq _ _ (le_antisymm hl hr))
  refine ⟨eh.trans ψe.symm,fun s z => ?_⟩
  exact congrArg Subtype.val (ψe.apply_symm_apply (eh (s ⊗ₜ[A] z)))

end Mathieu.LocalTails.Global
