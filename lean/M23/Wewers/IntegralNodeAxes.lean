import M23.Wewers.IntegralNodeChange

/-! On the special fibre the two affine axes are glued exactly at
their origins. Restriction identifies a regular function with a pair
of polynomials whose constant coefficients agree. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial
variable (k : Type) [Field k]

def central : Chart (0 : k) →ₐ[k] k[X] := point 0 X 0 (by simp)
def outer : Chart (0 : k) →ₐ[k] k[X] := point 0 0 X (by simp)

local notation "ι" => AdjoinRoot.of (relation (0 : k))

private theorem form (a : Chart (0 : k)) :
    ∃ f g : k[X], a = ι f + ι g * u 0 := by
  have : Nontrivial (Chart (0 : k)) :=
    ⟨⟨0,1,show (0 : Chart (0 : k)) ≠ 1 from fun e =>
      zero_ne_one (by simpa using congrArg (central k) e : (0 : k[X]) = 1)⟩⟩
  obtain ⟨hm,hd⟩ := monic (0 : k)
  obtain ⟨p,hp,e⟩ := (AdjoinRoot.powerBasis' hm).exists_eq_aeval a
  rw [AdjoinRoot.powerBasis'_dim,hd] at hp
  refine ⟨p.coeff 0,p.coeff 1,?_⟩
  rw [e,AdjoinRoot.powerBasis'_gen]
  conv => lhs; arg 2; rw [as_sum_range_C_mul_X_pow' p hp]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
    mul_one,pow_one,map_add,map_mul,aeval_X,aeval_C,aeval_C]
  rfl

private theorem central_apply (f g : k[X]) :
    central k (ι f + ι g * u 0) = f + g * X := by
  rw [map_add,map_mul,central,point_u]
  unfold point
  rw [AdjoinRoot.liftAlgHom_of,AdjoinRoot.liftAlgHom_of,add_zero,aeval_X_left_apply,
    aeval_X_left_apply]

private theorem outer_apply (f g : k[X]) :
    outer k (ι f + ι g * u 0) = f := by
  rw [map_add,map_mul,outer,point_u,mul_zero,add_zero]
  unfold point
  rw [AdjoinRoot.liftAlgHom_of,zero_add,aeval_X_left_apply]

theorem axes_fibre (p q : k[X]) :
    (∃! a, central k a = p ∧ outer k a = q) ↔ p.coeff 0 = q.coeff 0 := by
  constructor
  · rintro ⟨a,⟨rfl,rfl⟩,_⟩
    obtain ⟨f,g,rfl⟩ := form k a
    rw [central_apply,outer_apply,coeff_add,coeff_mul_X_zero,add_zero]
  · intro h
    have h' : X ∣ (p-q) := X_dvd_iff.mpr (by rw [coeff_sub,h,sub_self])
    obtain ⟨g,hg⟩ := h'
    refine ⟨ι q + ι g * u 0,⟨?_,outer_apply _ _ _⟩,?_⟩
    · rw [central_apply,mul_comm,← hg,add_sub_cancel]
    · rintro a ⟨e,d⟩
      obtain ⟨f,b,rfl⟩ := form k a
      rw [outer_apply] at d
      subst f
      rw [central_apply] at e
      have eq : b = g := mul_right_cancel₀ X_ne_zero (by
        rw [mul_comm g,← hg,← e,add_sub_cancel_left])
      rw [eq]

end Mathieu.LocalTails.IntegralNode
