import M23.Wewers.GlobalCompare
import M23.Wewers.GlobalCompletionBasis

/-! Independence and integral comparison from the two field degrees.
The scalar ring of the completed base is embedded through its own
fraction field. Generation on integral elements also generates the field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global

variable {A B S T E : Type} [CommRing A] [Field B] [CommRing S] [CommRing T] [IsDomain T]
  [Field E] [Algebra B E]
local notation "FT" => FractionRing T
local notation "j" => algebraMap T (FractionRing T)

theorem Generates.field {g : S →+* T} {ι : E →+* FT} (gen : Generates g ι)
    (M : Subfield FT) (hS : ∀ s, j (g s) ∈ M) (hE : ∀ z, ι z ∈ M) : M = ⊤ := by
  have hm := gen (M.toSubring.comap (j)) hS (by
    rintro t ⟨z,hz⟩
    change j t ∈ M
    rw [← hz]
    exact hE z)
  have hT (t : T) : j t ∈ M := by
    change t ∈ M.toSubring.comap (j)
    rw [hm]
    exact Subring.mem_top t
  apply top_unique
  intro x _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective T x
  exact M.div_mem (hT a) (hT b)

variable [IsDomain A] [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] [IsIntegrallyClosed T]

theorem independent (α : A →+* B) (hα : let := α.toAlgebra; IsFractionRing A B)
    (f : A →+* S) (hf : f.Flat) (g : S →+* T) (hg : g.Finite) (hi : Function.Injective g)
    (ι : E →+* FT) (square : ∀ a, ι (algebraMap B E (α a)) = j (g (f a)))
    (he : Module.finrank B E = 253)
    (hl : 253 ≤ Module.finrank (IsFractionRing.map (K:=FractionRing S) (L:=FT) hi).fieldRange FT)
    (gen : Generates g ι) : Compared α f g ι := by
  refine compare α hα f hf g hg ι square ?_ gen
  let := α.toAlgebra
  have : IsFractionRing A B := hα
  let K := (IsFractionRing.map (K:=FractionRing S) (L:=FT) hi).fieldRange
  have hS (s : S) : j (g s) ∈ K := by
    exact ⟨algebraMap S (FractionRing S) s,by simp [IsFractionRing.map]⟩
  let φ := ι.comp (algebraMap B E)
  have hB (z : B) : φ z ∈ K := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A z
    rw [map_div₀]
    have h (x : A) : φ (algebraMap A B x) ∈ K := by
      change ι (algebraMap B E (α x)) ∈ K
      rw [square]
      exact hS _
    exact K.div_mem (h a) (h b)
  let := ((j).comp g).toAlgebra
  let := (((j).comp g).codRestrict K hS).toAlgebra
  let := (φ.codRestrict K hB).toAlgebra
  let := ι.toAlgebra
  let := φ.toAlgebra
  have : IsScalarTower B E FT := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B K FT := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S K FT := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional B E := FiniteDimensional.of_finrank_pos (by rw [he]; decide)
  have : FiniteDimensional K FT := FiniteDimensional.of_finrank_pos (lt_of_lt_of_le (by decide) hl)
  let b := Module.finBasis B E
  obtain ⟨b',hb'⟩ := IntegralNode.field_basis (K:=K) (L:=FT)
    (fun M hK hE => gen.field M (fun s => hK ⟨_,hS s⟩) hE) he hl b
  refine ⟨_,b,?_⟩
  have heq : (fun i => ι (b i)) = ⇑b' := funext (fun i => (hb' i).symm)
  rw [heq]
  apply b'.linearIndependent.restrict_scalars
  intro s t h
  simp only [Algebra.smul_def,mul_one] at h
  exact hi (IsFractionRing.injective T FT (congrArg Subtype.val h))

end Mathieu.LocalTails.Global
