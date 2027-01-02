import M23.Wewers.IntegralFunctions
import M23.Wewers.IntegralMatchOrbit

/-! Functions on the punctured central components. A single power of
the parameter clears denominators on every component. Reciprocation
preserves this subring and reverses the two affine descriptions. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
variable {k : Type} [Field k]
local notation "P" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "z" => (RatFunc.X : RatFunc k)

private theorem power_mem (n : ℕ) : z^n ∈ P :=
  (P).pow_mem (Algebra.self_mem_adjoin_singleton k _) _

theorem clear_mono {n m : ℕ} {x : RatFunc k} (h : z^n*x ∈ P) (hm : n ≤ m) :
    z^m*x ∈ P := by
  rw [← Nat.sub_add_cancel hm,pow_add,mul_assoc]
  exact (P).mul_mem (power_mem _) h

private theorem clear_add {n m : ℕ} {x y : RatFunc k}
    (h : z^n*x ∈ P) (g : z^m*y ∈ P) : z^(n+m)*(x+y) ∈ P := by
  rw [mul_add]
  exact (P).add_mem (clear_mono h (Nat.le_add_right _ _)) (clear_mono g (Nat.le_add_left _ _))

private theorem clear_mul {n m : ℕ} {x y : RatFunc k}
    (h : z^n*x ∈ P) (g : z^m*y ∈ P) : z^(n+m)*(x*y) ∈ P := by
  rw [pow_add,mul_mul_mul_comm]
  exact (P).mul_mem h g

def laurent (k : Type) [Field k] : Subring (Centre → RatFunc k) where
  carrier := {f | ∃ n : ℕ, ∀ c, RatFunc.X^n * f c ∈ Algebra.adjoin k {RatFunc.X}}
  zero_mem' := ⟨0,fun _ => by simp⟩
  one_mem' := ⟨0,fun _ => by simp⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,fun c => clear_add (h c) (g c)⟩
  mul_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,fun c => clear_mul (h c) (g c)⟩
  neg_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n,fun c => by rw [Pi.neg_apply,mul_neg]; exact neg_mem (h c)⟩

private theorem reciprocal_poly {x : RatFunc k} (hx : x ∈ P) :
    ∃ n : ℕ, z^n * invert k x ∈ P := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl : x = z := Set.mem_singleton_iff.mp h
    exact ⟨1,by rw [pow_one,invert_X,mul_inv_cancel₀ RatFunc.X_ne_zero]; exact one_mem _⟩
  | algebraMap r =>
    exact ⟨0,by rw [pow_zero,one_mul,(invert k).commutes]; exact (P).algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨m+n,by rw [map_add]; exact clear_add hm hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨m+n,by rw [map_mul]; exact clear_mul hm hn⟩

theorem invert_laurent (f : laurent k) : (fun c => invert k (f.val c)) ∈ laurent k := by
  obtain ⟨n,h⟩ := f.property
  choose d hd using fun c => reciprocal_poly (h c)
  obtain ⟨m,hm⟩ := Finite.exists_le d
  refine ⟨m,fun c => ?_⟩
  have hp := (P).mul_mem (power_mem n) (clear_mono (hd c) (hm c))
  rw [map_mul,map_pow,invert_X,inv_pow,mul_left_comm (z^n),← mul_assoc (z^n),
    mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),one_mul] at hp
  exact hp

def flipLaurent (k : Type) [Field k] : laurent k ≃+* laurent k where
  toFun f := ⟨_,invert_laurent f⟩
  invFun f := ⟨_,invert_laurent f⟩
  left_inv f := Subtype.ext (funext fun c => invert_involutive (f.val c))
  right_inv f := Subtype.ext (funext fun c => invert_involutive (f.val c))
  map_mul' f g := Subtype.ext (funext fun c => map_mul (invert k) (f.val c) (g.val c))
  map_add' f g := Subtype.ext (funext fun c => map_add (invert k) (f.val c) (g.val c))

theorem flipLaurent_apply (f : laurent k) (c : Centre) :
    (flipLaurent k f).val c = invert k (f.val c) := rfl

theorem flipLaurent_involutive (f : laurent k) : flipLaurent k (flipLaurent k f) = f :=
  (flipLaurent k).left_inv f

end Mathieu.LocalTails.Marking
