import M23.Wewers.IntegralBranchNormal
import M23.Wewers.IntegralBranchSeries

/-! Formal normalization at the two marked orbits of the central cover.
For Z^23 = t^m U choose ma = 1 + 23b. Put q = Z^a / t^b in the
fraction field. The two equations q^23 = t U^a and Z U^b = q^m
then describe the normal disk over R, including the orbit B = 0. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open PowerSeries

private theorem bezout {m : ℕ} (hm : m.Coprime 23) : ∃ a b : ℕ, m*a = 1 + 23*b := by
  obtain ⟨a,_,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hm (by decide)
  exact ⟨a,m*a/23,by rw [← he, Nat.mod_add_div]⟩

private theorem coordinate {B : Type} [CommRing B] {t U q : B} {m a b : ℕ}
    (h : m*a = 1 + 23*b) (hu : IsUnit U) (he : q^23 = t * U^a) :
    ∃ z : B, z * U^b = q^m ∧ z^23 = t^m * U ∧ z^a = t^b * q := by
  obtain ⟨z,hz⟩ := ((hu.pow b).dvd : U^b ∣ q^m)
  refine ⟨z,by rw [hz,mul_comm],?_,?_⟩
  · apply ((hu.pow b).pow 23).mul_left_cancel
    rw [← mul_pow,← hz,← pow_mul,Nat.mul_comm m,pow_mul,he,mul_pow,
      ← pow_mul, Nat.mul_comm a,h,pow_add,pow_one,← pow_mul, Nat.mul_comm b]
    ring
  · apply ((hu.pow b).pow a).mul_left_cancel
    rw [← mul_pow,← hz,← pow_mul,h,pow_add,pow_one,pow_mul,he,mul_pow,
      ← pow_mul,← pow_mul,Nat.mul_comm b a]
    ring

private theorem finite_of_basis {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (q : B)
    (basis : ∀ y, ∃! c : Fin 23 → A, ∑ i, f (c i) * q^i.val = y) : f.Finite := by
  let := f.toAlgebra
  change Module.Finite A B
  constructor
  rw [Submodule.fg_def]
  refine ⟨Set.range (fun i : Fin 23 => q^i.val),Set.finite_range _,eq_top_iff.mpr ?_⟩
  intro y _
  obtain ⟨c,hc,_⟩ := basis y
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨c,hc⟩

variable {R : Type} [CommRing R] [IsDomain R]
local notation "S" => PowerSeries R

omit [IsDomain R] in
private theorem denominator {F : S} (g : AdjoinRoot (eqn F) →+* S) (f : S →+* S)
    (he : g.comp (AdjoinRoot.of (eqn F)) = f) (a b : ℕ)
    (hz : g (AdjoinRoot.root (eqn F)) ^ a = f X ^ b * X)
    (basis : ∀ y, ∃! c : Fin 23 → S, ∑ i, f (c i) * X^i.val = y)
    (y : S) : ∃ x, g x = (f X^b)^22 * y := by
  let i := AdjoinRoot.of (eqn F)
  have go (r : S) : g (i r) = f r := DFunLike.congr_fun he r
  obtain ⟨c,rfl,_⟩ := basis y
  refine ⟨∑ l : Fin 23, i (c l) * (i X ^ b) ^ (22-l.val) *
    (AdjoinRoot.root (eqn F) ^ a)^l.val,?_⟩
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul,map_mul,go,map_pow,map_pow,go,map_pow,map_pow,hz,mul_pow]
  have h : (f X ^ b)^(22-l.val) * (f X ^ b)^l.val = (f X ^ b)^22 := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [← h]
  ring

/-- The injection from the completed monic equation, its normalization
in the very same fraction field, and its two coordinate formulas. -/
def Normalized (F : S) : Prop :=
  ∃ (m a b : ℕ) (U : S) (f : S →+* S) (g : AdjoinRoot (eqn F) →+* S),
    F = X^m * U ∧ IsUnit U ∧ m*a = 1+23*b ∧
    Function.Injective f ∧ (∀ r : R, f (C r) = C r) ∧
    (∀ y, ∃! c : Fin 23 → S, ∑ i, f (c i) * X^i.val = y) ∧
    g.comp (AdjoinRoot.of (eqn F)) = f ∧
    X^23 = f X * f U ^ a ∧
    g (AdjoinRoot.root (eqn F)) * f U ^ b = X^m ∧
    g (AdjoinRoot.root (eqn F)) ^ a = f X ^ b * X ∧ Normalization g

theorem normalize [IsPrincipalIdealRing R] {m : ℕ} (hm : m.Coprime 23)
    {U : S} (hu : IsUnit U) : Normalized (X^m * U) := by
  let F := X^m * U
  obtain ⟨a,b,hab⟩ := bezout hm
  obtain ⟨f,hi,hc,he,hb⟩ := change_parameter (hu.pow a)
  rw [map_mul,map_pow] at he
  obtain ⟨z,hz,hpow,hza⟩ := coordinate hab (hu.map f) he.symm
  have hroot : Polynomial.eval₂ f z (eqn F) = 0 := by
    rw [eqn,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,hpow,show F = _ from rfl,map_mul,map_pow,sub_self]
  let g := AdjoinRoot.lift f z hroot
  have ho : g.comp (AdjoinRoot.of (eqn F)) = f := AdjoinRoot.lift_comp_of hroot
  have hg : g (AdjoinRoot.root (eqn F)) = z := AdjoinRoot.lift_root hroot
  have hd : g (AdjoinRoot.root (eqn F)) ^ a = f X ^ b * X := by rwa [hg]
  refine ⟨m,a,b,U,f,g,rfl,hu,hab,hi,hc,hb,ho,he.symm,by rwa [hg],hd,?_⟩
  have : IsDomain (AdjoinRoot (eqn F)) := domain_of_coprime hm hu
  have inj := injective_on_chart g (ho.symm ▸ hi)
  have fin : g.Finite := RingHom.Finite.of_comp_finite (f := AdjoinRoot.of (eqn F))
    (by rw [ho]; exact finite_of_basis f X hb)
  exact normal_of_denominator inj fin
    (pow_ne_zero _ (pow_ne_zero _ ((map_ne_zero_iff f hi).mpr X_ne_zero)))
    (denominator g f ho a b hd hb)

theorem normalized_sections [IsDiscreteValuationRing R]
    [CharP (IsLocalRing.ResidueField R) 23] {η ζ : R}
    (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12)
    (j : Position) (bottom : Bool) (i : Fin 11) :
    Normalized (sectionRHS η ζ j bottom i) := by
  obtain ⟨U,hu,he⟩ := factor_section hη hζ j bottom i
  rw [he]
  exact normalize (weight_coprime j bottom i) hu

end Mathieu.LocalTails.Central.Branch
