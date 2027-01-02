import M23.Wewers.IntegralSpecial
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-! The poles on the intermediate central coordinate a lift by relative
Frobenius a = Z^23. In particular, the location on the Z-line uses the
opposite label to that in the second pole orbit. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Central
variable {k : Type} [Field k] [CharP k 23] {ζ : k} (hz : IsPrimitiveRoot ζ 12) (j : Position)

def centralMark (ζ : k) (j : Position) (s : Bool × Fin 11) : k :=
  if s.1 then location ζ j * z s.2 else z s.2

private theorem square_inj : Function.Injective (fun l => (z l : k)) := by
  intro a b e
  apply (show ∀ a b : Fin 11, (z a : ZMod 23) = z b → a = b by decide) a b
  apply ZMod.castHom_injective k
  simpa only [map_natCast] using e

private theorem square_exhaust (x : k) (hx : x^11 = 1) : ∃ l, (z l : k) = x := by
  obtain ⟨m,hm,e⟩ := primitive_two.eq_pow_of_pow_eq_one hx
  obtain ⟨l,hl⟩ := (show ∀ a : Fin 11, ∃ b, index b = a.val by decide) ⟨m,hm⟩
  exact ⟨l,by rw [← two_index,hl];exact e⟩

include hz

theorem mark_eleven (s : Bool × Fin 11) :
    centralMark ζ j s ^ 11 = if s.1 then location ζ (flip j) else 1 := by
  have h := second_mark hz (flip j)
  rw [(show ∀ j, flip (flip j) = j by decide) j] at h
  rcases s with ⟨_|_,l⟩ <;> simp [centralMark,root,mul_pow,h]

theorem central_distinct : Function.Injective (centralMark ζ j) ∧
    ∀ s, centralMark ζ j s ≠ 0 := by
  have hn : location ζ j ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have hd (l m : Fin 11) : centralMark ζ j (false,l) ≠ centralMark ζ j (true,m) := by
    intro e
    have he := congrArg (· ^ 11) e
    rw [mark_eleven hz,mark_eleven hz] at he
    exact (location_signature hz (flip j)).1 he.symm
  constructor
  · rintro ⟨_|_,l⟩ ⟨_|_,m⟩ h
    · exact Prod.ext rfl (square_inj (k := k) h)
    · exact False.elim (hd l m h)
    · exact False.elim (hd m l h.symm)
    · exact Prod.ext rfl (square_inj (k := k) (mul_left_cancel₀ hn h))
  · rintro ⟨b,l⟩
    have hu : (z l : k) ≠ 0 := fun h => zero_ne_one (by
      simpa only [h,zero_pow (by decide : 11 ≠ 0)] using (root l (K := k)))
    cases b
    · exact hu
    · exact mul_ne_zero hn hu

theorem mark_frobenius (l : Fin 11) :
    centralMark ζ j (false,l)^23 = (z l : k) ∧
      centralMark ζ j (true,l)^23 = location ζ (flip j) * z l := by
  have h : (z l : k)^23 = z l := by
    rw [show 23 = 11*2+1 by decide,pow_succ,pow_mul,root,one_pow,one_mul]
  exact ⟨h,by simp only [centralMark,ite_true,mul_pow,h,(location_signature hz j).2.2]⟩

theorem central_fibre (x : k) :
    x ∈ Set.range (centralMark ζ j) ↔ x^253 = 1 ∨ x^253 = location ζ j := by
  have h (y : k) : y^253 = (y^11)^23 := by rw [← pow_mul]
  have hb : location ζ (flip j)^23 = location ζ j := by
    rw [(location_signature hz _).2.2,(show ∀ j, flip (flip j) = j by decide) j]
  constructor
  · rintro ⟨s,rfl⟩
    rw [h,mark_eleven hz];split
    · exact Or.inr hb
    · exact Or.inl (one_pow _)
  · have : Fact (Nat.Prime 23) := ⟨by decide⟩
    have hf := (frobenius k 23).injective
    rw [h]
    rintro (h1|h2)
    · obtain ⟨l,e⟩ := square_exhaust x (hf (h1.trans (map_one (frobenius k 23)).symm))
      exact ⟨(false,l),e⟩
    · have hn : location ζ j ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
      obtain ⟨l,e⟩ := square_exhaust (x / location ζ j) (by
        rw [div_pow,div_eq_iff (pow_ne_zero _ hn),one_mul]
        apply hf
        rw [frobenius_def,frobenius_def,h2]
        exact ((h _).symm.trans (by rw [show 253 = 12*21+1 by decide,pow_succ,pow_mul,
          show location ζ j^12 = 1 from by
            unfold location;rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow],
          one_pow,one_mul])).symm)
      exact ⟨(true,l),show location ζ j * z l = x by rw [e,mul_div_cancel₀ _ hn]⟩

structure CentralPoints (ζ : k) (j : Position) : Prop where
  reduction : CentralReduction ζ j
  distinct : Function.Injective (centralMark ζ j)
  nonzero : ∀ s, centralMark ζ j s ≠ 0
  count : Nat.card (Set.range (centralMark ζ j)) = 22
  poles : ∀ l, centralMark ζ j (false,l)^23 = (z l : k) ∧
      centralMark ζ j (true,l)^23 = location ζ (flip j) * z l
  fibre : ∀ x : k, x ∈ Set.range (centralMark ζ j) ↔ x^253 = 1 ∨ x^253 = location ζ j

theorem central_points : CentralPoints ζ j := by
  obtain ⟨hi,hn⟩ := central_distinct hz j
  exact ⟨central_reduction hz j,hi,hn,by
    rw [Nat.card_range_of_injective hi,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_bool],
    mark_frobenius hz j,central_fibre hz j⟩

omit hz in
theorem central_root (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    ∃ ζ : k, IsPrimitiveRoot ζ 12 := by
  have : NeZero (12 : k) := ⟨by
    rw [← Nat.cast_ofNat (n := 12),Ne,CharP.cast_eq_zero_iff k 23];decide⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 12

end Mathieu.LocalTails.Tail
