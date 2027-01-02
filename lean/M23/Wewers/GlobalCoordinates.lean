import M23.Wewers.GlobalBase
import M23.Wewers.IntegralAuxNode
import M23.Wewers.TwoTails

/-! Orientations and scalars for the two embeddings of the same
marked equation. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central Tail Polynomial
variable {A k L : Type} [CommRing A] [Field k] [Field L]

def side (rev : Bool) (j : Position) := if rev then fresh j else primitive j
def mark (rev : Bool) (j : Position) := if rev then flip j else j
def factor (rev : Bool) (j : Position) (z : L) := if rev then 1 else (location z j)^4

theorem factor_ne (rev : Bool) (j : Position) {z : L} (hz : z ≠ 0) :
    factor rev j z ≠ 0 := by
  cases rev <;> simp [factor,location,hz]

theorem oriented_rhs (rev : Bool) (j : Position) {η ζ : L}
    (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12) {x : L} (hx : x ≠ 0) :
    value (11-jump j) η (location ζ (flip j)) (oriented rev x) =
      factor rev j ζ ^23 * (side rev j).normalized η (location ζ (mark rev j)) x := by
  obtain ⟨ha,hb,hp,hf⟩ := (show ∀ l : Position,
      (primitive l).delta = 11-jump l ∧ (fresh l).delta = 11-jump l ∧
      (primitive l).conductor < 11 ∧ ¬ (fresh l).conductor < 11 by decide) j
  cases rev
  · simpa [oriented,side,mark,factor,normalized,denominator,numerator,direction,hp,ha] using
      marked_origin hη hz j x
  · simpa [oriented,side,mark,factor,normalized,denominator,numerator,direction,hf,hb] using
      marked_infinity η ζ j x hx

theorem solution_value (i : Tail) {φ : A →+* k} {e b a t Z : A}
    (h : i.NodeSolution φ e b a t Z) (l : A →+* L) :
    l (1+a^i.conductor)^23 = i.normalized (l e) (l b) (l (a^23*Z)) := by
  have hn : l ((i.denominator e b).eval (a^23*Z)) ≠ 0 := (h.denominator.map l).ne_zero
  have he := congrArg l h.kummer
  rw [map_mul,map_pow] at he
  have he' := (eq_div_iff hn).mpr he
  rw [← Polynomial.eval_map_apply,← Polynomial.eval_map_apply] at he'
  simpa [normalized,denominator,numerator,direction,localProduct,Polynomial.map_comp,
    Polynomial.map_prod,apply_ite l] using he'

theorem marked_solution (rev : Bool) (j : Position)
    {φ : A →+* k} {e z a t Z : A}
    (h : (side rev j).NodeSolution φ e (z ^ exponent (mark rev j)) a t Z) (l : A →+* L)
    (hη : IsPrimitiveRoot (l e) 11) (hz : IsPrimitiveRoot (l z) 12)
    (hx : l (a^23*Z) ≠ 0) :
    (factor rev j (l z) * l (1+a^(side rev j).conductor))^23 =
    value (11-jump j) (l e) (location (l z) (flip j)) (oriented rev (l (a^23*Z))) := by
  rw [oriented_rhs rev j hη hz hx,mul_pow,solution_value _ h l,map_pow]
  rfl

end Mathieu.LocalTails.Global
