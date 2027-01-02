import M23.Wewers.InfinitySubstitution
import Mathlib.RingTheory.LocalRing.Pullback

/-!
Identify one pair of formal branches over k by equality of the residues.
The projections have principal, mutually annihilating kernels generated
by the two parameters. The universal property keeps both projections.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open PowerSeries

abbrev Node (k : Type) [Field k] :=
  ↥(RingHom.pullback (constantCoeff (R := k)) (constantCoeff (R := k)))

namespace Node
variable {k : Type} [Field k]
local notation "S" => PowerSeries k

def left : Node k →+* S := (RingHom.fst _ _).comp (Subring.subtype _)
def right : Node k →+* S := (RingHom.snd _ _).comp (Subring.subtype _)
def u : Node k := ⟨(X,0),show constantCoeff X = constantCoeff (0 : S) by simp⟩
def v : Node k := ⟨(0,X),show constantCoeff (0 : S) = constantCoeff X by simp⟩

theorem residue (a : Node k) : constantCoeff (left a) = constantCoeff (right a) := a.property

theorem ext {a b : Node k} (h : left a = left b) (e : right a = right b) : a = b :=
  Subtype.ext (Prod.ext h e)

theorem lift {A : Type} [CommRing A] (f g : A →+* S)
    (h : ∀ a, constantCoeff (f a) = constantCoeff (g a)) :
    ∃! l : A →+* Node k, (∀ a, left (l a) = f a) ∧ (∀ a, right (l a) = g a) := by
  let l : A →+* Node k := (f.prod g).codRestrict _ h
  refine ⟨l,⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
  exact fun m hm => RingHom.ext fun a => ext (hm.1 a) (hm.2 a)

def diag (a : S) : Node k := ⟨(a,a),rfl⟩

theorem branch_surjective :
    Function.Surjective (left (k := k)) ∧ Function.Surjective (right (k := k)) :=
  ⟨fun a => ⟨diag a,rfl⟩,fun a => ⟨diag a,rfl⟩⟩

theorem crossing :
    (u : Node k) ≠ 0 ∧ (v : Node k) ≠ 0 ∧ (u : Node k)*v = 0 := by
  refine ⟨fun e => X_ne_zero (R := k) (congrArg left e),
    fun e => X_ne_zero (R := k) (congrArg right e),?_⟩
  exact ext (mul_zero _) (zero_mul _)

theorem ker_left (a : Node k) : left a = 0 ↔ v ∣ a := by
  constructor
  · intro h
    have h' := residue a
    rw [h,map_zero,eq_comm] at h'
    obtain ⟨b,hb⟩ := X_dvd_iff.mpr h'
    exact ⟨diag b,ext (h.trans (zero_mul _).symm) hb⟩
  · rintro ⟨b,rfl⟩
    exact zero_mul (left b)

theorem ker_right (a : Node k) : right a = 0 ↔ u ∣ a := by
  constructor
  · intro h
    have h' := residue a
    rw [h,map_zero] at h'
    obtain ⟨b,hb⟩ := X_dvd_iff.mpr h'
    exact ⟨diag b,ext hb (h.trans (zero_mul _).symm)⟩
  · rintro ⟨b,rfl⟩
    exact zero_mul (right b)

def Preserves (f : S →+* S) : Prop := ∀ a, constantCoeff (f a) = constantCoeff a

theorem preserves_of (f : S →+* S) (hf : X ∣ f X) (hc : ∀ a, f (C a) = C a) :
    Preserves f := by
  intro a
  have hd : X ∣ a-C (constantCoeff a) := X_dvd_iff.mpr (by simp)
  have h := X_dvd_iff.mp (hf.trans (map_dvd f hd))
  rwa [map_sub,hc,map_sub,constantCoeff_C,sub_eq_zero] at h

def pair (f g : S →+* S) (hf : Preserves f) (hg : Preserves g) : Node k →+* Node k :=
  ((f.comp left).prod (g.comp right)).codRestrict _ fun a =>
    (hf _).trans ((residue a).trans (hg _).symm)

theorem end_ext (f g : S →+* S) (hc : ∀ a, f (C a) = g (C a)) (he : f X = g X)
    (hd : X ∣ g X) : f = g := by
  have aux (n : ℕ) (a : S) : X^n ∣ f a - g a := by
    induction n generalizing a with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      let b := mk (fun l => coeff (l+1) a)
      have hx : a = X*b+C (constantCoeff a) := eq_X_mul_shift_add_const _
      conv_rhs => rw [hx]
      rw [map_add,map_mul,map_add,map_mul,hc,he,add_sub_add_right_eq_sub,← mul_sub,pow_succ']
      exact mul_dvd_mul hd (ih b)
  apply RingHom.ext
  intro a
  apply PowerSeries.ext
  intro n
  have h := X_pow_dvd_iff.mp (aux (n+1) a) n (Nat.lt_succ_self n)
  rwa [map_sub,sub_eq_zero] at h

theorem preserves_sub {q : S} {d : ℕ} (hd : 0 < d) (hq : q.order = ↑d) :
    Preserves (Infinity.sub hd hq) := by
  apply preserves_of _ _ (Infinity.sub_C hd hq)
  rw [Infinity.sub_X,X_dvd_iff,← order_ne_zero_iff_constCoeff_eq_zero,hq]
  exact_mod_cast hd.ne'

end Node
end Mathieu.LocalTails.Marking
