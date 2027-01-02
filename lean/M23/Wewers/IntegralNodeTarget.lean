import M23.Wewers.IntegralNodeGlue
import M23.Wewers.IntegralNodeAxes
import M23.Wewers.IntegralNodeCompletion
import M23.Wewers.IntegralScales

/-! A four-chart target. The inner charts have coordinates u and v
with u the central parameter (inverted between charts) and v the
inverse of the coordinate on the outer affine line. The two central
marks are 1 and b. The primitive tail has its branch section at zero. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial IsLocalRing TensorProduct

variable {R : Type} [CommRing R]

def thickness (i : Tail) : ℕ := (840 / i.conductor) * 253
def smoothing (π : R) (i : Tail) := (i.scale π)^253

theorem thickness_values : thickness .prim7 = 30360 ∧ thickness .prim8 = 26565 ∧
    thickness .new14 = 15180 ∧ thickness .new15 = 14168 := by decide

theorem smoothing_eq (π : R) (i : Tail) :
    smoothing π i = π ^ thickness i := (pow_mul π _ _).symm

theorem scale_relation (π x y : R) (i : Tail) (h : x*y = i.scale π) :
    (x^23)^11 * (y^23)^11 = smoothing π i := by
  rw [← mul_pow,← mul_pow,h,← pow_mul]
  rfl

theorem exact_power [IsDomain R] (π : R) (hπ : Irreducible π) (n : ℕ) :
    ¬ π^(n+1) ∣ π^n := by
  rintro ⟨r,hr⟩
  rw [pow_succ,mul_assoc] at hr
  exact hπ.not_isUnit (.of_mul_eq_one r
    (mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero) ((mul_one _).trans hr)).symm)

variable [IsLocalRing R]
def Special (c : R) : Prop :=
  ∃ e : ResidueField R ⊗[R] Chart c ≃ₐ[ResidueField R] Chart (0 : ResidueField R),
    e (1 ⊗ₜ[R] u c) = u 0 ∧ e (1 ⊗ₜ[R] v c) = v 0

theorem special (c : R) (hc : ¬ IsUnit c) : Special c := by
  have h : algebraMap R (ResidueField R) c = 0 := (residue_eq_zero_iff c).mpr hc
  have e := change c (ResidueField R)
  rwa [h] at e

structure Side (π : R) (i : Tail) : Prop where
  exact_order : smoothing π i = π^thickness i ∧ ¬ π^(thickness i + 1) ∣ smoothing π i
  nonzero : smoothing π i ≠ 0
  nonunit : ¬ IsUnit (smoothing π i)
  flat : Module.Flat R (Chart (smoothing π i))
  attach : Glue R (v (smoothing π i)) (X : R[X])
  reduction : Special (smoothing π i)
  node : (nodeIdeal (smoothing π i) nonunit).IsMaximal

theorem side [IsDomain R] (π : R) (hπ : Irreducible π) (i : Tail) : Side π i := by
  have hn : ¬ IsUnit (smoothing π i) := by
    rw [← residue_ne_zero_iff_isUnit,not_not,smoothing_eq,map_pow,
      (residue_eq_zero_iff _).mpr hπ.not_isUnit,zero_pow (by cases i <;> decide : thickness i ≠ 0)]
  refine ⟨⟨smoothing_eq π i,?_⟩,?_,hn,(free _).2.2.2,
    glue (axes R _).2 (line R),special _ hn,node_maximal _ hn⟩
  · rw [smoothing_eq]
    exact exact_power π hπ _
  · rw [smoothing_eq]
    exact pow_ne_zero _ hπ.ne_zero

/-- The coordinate on the generic fibre is invertible and specifies a
unique point over every test algebra. -/
theorem Side.generic {π : R} {i : Tail} (s : Side π i) (K : Type) [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) :
    let c := smoothing π i
    let t := algebraMap R K c
    ∃ e : K ⊗[R] Chart c ≃ₐ[K] Chart t, e (1 ⊗ₜ[R] u c) = u t ∧
      e (1 ⊗ₜ[R] v c) = v t ∧ IsUnit (u t) ∧ IsUnit (v t) ∧ Axis K (u t) := by
  intro c t
  have hu : IsUnit (u t * v t) := by
    rw [uv]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr s.nonzero)).map _
  obtain ⟨e,eu,ev⟩ := change c K
  exact ⟨e,eu,ev,isUnit_of_mul_isUnit_left hu,isUnit_of_mul_isUnit_right hu,(axes K _).1⟩

def SectionPair (c d a : R) : Prop :=
  ∃ (f : Chart c →ₐ[R] R) (g : Chart d →ₐ[R] R),
    f (u c) = a ∧ f (u c) * g (u d) = 1 ∧ residue R (f (v c)) = 0 ∧
      residue R (g (v d)) = 0

theorem section_pair (c d a : R) (hc : ¬ IsUnit c) (hd : ¬ IsUnit d) (ha : IsUnit a) :
    SectionPair c d a := by
  obtain ⟨b,hb⟩ := ha.exists_right_inv
  have h : a*(b*c) = algebraMap R R c := by rw [← mul_assoc,hb,one_mul]; rfl
  have h' : b*(a*d) = algebraMap R R d := by rw [← mul_assoc,mul_comm b,hb,one_mul]; rfl
  refine ⟨point c _ _ h,point d _ _ h',point_u _ _ _ _,?_,?_,?_⟩
  · rw [point_u,point_u,hb]
  · rw [point_v,map_mul,(residue_eq_zero_iff _).mpr hc,mul_zero]
  · rw [point_v,map_mul,(residue_eq_zero_iff _).mpr hd,mul_zero]

structure Marked (π b : R) (j : Position) : Prop where
  primitive : Side π (Tail.primitive j)
  fresh : Side π (Tail.fresh j)
  reciprocal : Glue R (u (smoothing π (Tail.primitive j))) (u (smoothing π (Tail.fresh j)))
  first : SectionPair (smoothing π (Tail.primitive j)) (smoothing π (Tail.fresh j)) 1
  second : SectionPair (smoothing π (Tail.primitive j)) (smoothing π (Tail.fresh j)) b
  distinct : residue R b ≠ 1 ∧ residue R b ≠ 0
  tame : ∃ f : R[X] →ₐ[R] R, f X = 0

theorem target [IsDomain R] (π b : R) (j : Position) (hπ : Irreducible π)
    (hb : IsUnit b) (hb1 : IsUnit (b-1)) : Marked π b j := by
  have p := side π hπ (Tail.primitive j)
  have f := side π hπ (Tail.fresh j)
  refine ⟨p,f,glue (axes R _).1 (axes R _).1,section_pair _ _ _ p.nonunit f.nonunit isUnit_one,
    section_pair _ _ _ p.nonunit f.nonunit hb,⟨?_,(residue_ne_zero_iff_isUnit _).mpr hb⟩,
    ⟨aeval 0,aeval_X _⟩⟩
  simpa only [map_sub,map_one,ne_eq,sub_eq_zero] using (residue_ne_zero_iff_isUnit _).mpr hb1

end Mathieu.LocalTails.IntegralNode
