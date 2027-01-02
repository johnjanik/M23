import M23.Wewers.GlobalDescent

/-! The map from the affine chart to the completion need not be
faithfully flat. Localize first at the preimage of the closed point.
Clearing the resulting denominator gives an element of the global
normalization with an invertible denominator on the completed chart. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open IsLocalRing TensorProduct
variable {A B S E L : Type} [CommRing A] [IsDomain A] [Field B] [Algebra A B]
  [IsFractionRing A B] [CommRing S] [Algebra A S] [Module.Flat A S]
  [Field E] [Algebra A E] [Algebra B E] [IsScalarTower A B E]
  [Field L] [Algebra A L] [Algebra S L] [IsScalarTower A S L]
  [IsLocalRing S] [IsNoetherianRing S]

theorem integral_multiple (f : E →ₐ[A] L) {n : ℕ} (b : Module.Basis (Fin n) B E)
    (h : LinearIndependent S (fun i => f (b i)))
    (U : Subalgebra S L) [Module.Finite S U] (x : E) (hx : f x ∈ U) :
    ∃ a : A, IsUnit (algebraMap A S a) ∧ IsIntegral A (a • x) := by
  let P := (maximalIdeal S).comap (algebraMap A S)
  have : P.IsPrime := Ideal.comap_isPrime _ _
  let M := P.primeCompl
  let D := Localization.AtPrime P
  have inv (a : M) : IsUnit (algebraMap A S a.val) :=
    not_not.mp (show ¬ ¬ IsUnit (algebraMap A S a.val) from a.property)
  let l : D →+* S := IsLocalization.lift inv
  let := l.toAlgebra
  have ls (a : A) : algebraMap D S (algebraMap A D a) = algebraMap A S a :=
    IsLocalization.lift_eq inv _
  have : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun a => (ls a).symm
  have : Module.Flat D S := (Module.flat_iff_of_isLocalization D M S).mpr inferInstance
  have : IsLocalHom (algebraMap D S) := by
    constructor
    intro z hz
    obtain ⟨⟨a,m⟩,e⟩ := IsLocalization.surj M z
    change z * algebraMap A D m.val = algebraMap A D a at e
    have ha : IsUnit (algebraMap A S a) := by
      rw [← ls,← e,map_mul,ls]
      exact hz.mul (inv m)
    have hu : IsUnit (algebraMap A D a) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff D P a).mpr (show a ∉ P from fun hn => hn ha)
    rw [← e] at hu
    exact isUnit_of_mul_isUnit_left hu
  have : Module.FaithfullyFlat D S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have invB (a : M) : IsUnit (algebraMap A B a.val) := IsLocalization.map_units B
    (⟨a.val,P.primeCompl_le_nonZeroDivisors a.property⟩ : nonZeroDivisors A)
  let d : D →+* B := IsLocalization.lift invB
  let := d.toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq invB a).symm
  have : IsFractionRing D B :=
    IsFractionRing.isFractionRing_of_isLocalization M D B P.primeCompl_le_nonZeroDivisors
  let := ((algebraMap B E).comp d).toAlgebra
  have : IsScalarTower D B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A B E,IsScalarTower.algebraMap_apply A D B]
    rfl
  let := ((algebraMap S L).comp l).toAlgebra
  have : IsScalarTower D S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e : f.toRingHom.comp (algebraMap D E) = algebraMap D L := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro a
    change f (algebraMap D E (algebraMap A D a)) = algebraMap S L (algebraMap D S (algebraMap A D a))
    rw [← IsScalarTower.algebraMap_apply,f.commutes,ls,← IsScalarTower.algebraMap_apply]
  let g : E →ₐ[D] L := { f.toRingHom with commutes' := fun a => DFunLike.congr_fun e a }
  have hd := descend g (extend_injective g b h) U x hx
  obtain ⟨a,ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hd
  exact ⟨a.val,inv a,ha⟩

end Mathieu.LocalTails.Global
