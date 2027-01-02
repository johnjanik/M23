import M23.Geometric.Coordinates
import M23.Geometric.ResidueAction

/-!
The readout is a pair (y,z) reduced modulo Q. It is injective on the generic
points, including inside a double fibre. The two group actions are derived
from the integral equations on this same chart.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
variable {K : Type*} [Field K] [NumberField K]
abbrev Pt (K : Type*) [Field K] [Algebra ℚ K] := A →ₐ[ℚ] K

def coord (x : Pt K) : K := x (AdjoinRoot.root poly)

variable (Q : Ideal (𝓞 K)) (π : 𝓞 K)
local notation "κ" => 𝓞 K ⧸ Q
local notation "red" => Ideal.Quotient.mk Q

/-- The first alternative is the additional component x = 0. -/
def Reads (a : K) (t : κ × κ) : Prop :=
  (a = 0 ∧ t = (0,0)) ∨
  ∃ b : Branch π, (b.x:K) = a ∧ (red b.y,red b.z) = t

section
variable [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23]
local instance : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
omit [NumberField K] in
theorem separates (rp : red π = 0) {a c : K} {v : κ × κ}
    (h : Reads Q π a v) (h' : Reads Q π c v) : a = c := by
  have hn (b : Branch π) : red b.y ≠ 0 :=
    nonzero _ ((alternatives red rp b).imp (·.2.1) (·.2.1))
  rcases h with ⟨rfl,rfl⟩|⟨b,rfl,rfl⟩ <;> rcases h' with ⟨rfl,e⟩|⟨d,rfl,e⟩
  · rfl
  · exact (hn _ (congrArg Prod.fst e)).elim
  · exact (hn _ (congrArg Prod.fst e)).elim
  · rw [injective_branch red rp d b (congrArg Prod.fst e) (congrArg Prod.snd e)]

theorem labels (hp : π^4 = -23) (i : κ) (hi : i^2 = -1)
    (spl : (poly.map (algebraMap ℚ K)).Splits) :
    ∃ e : Pt K ≃ Fin 7, ∀ x, Reads Q π (coord x) (symbols i (e x)) := by
  have rp : red π = 0 := by
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    rw [← map_pow,hp,map_neg,map_ofNat,pzero,neg_zero]
  have tot (x : Pt K) : ∃ j, Reads Q π (coord x) (symbols i j) := by
    rcases (homEquiv K x).property with h|h
    · exact ⟨0,Or.inl ⟨h,rfl⟩⟩
    · obtain ⟨b,hb⟩ := lift_branch hp _ h
      obtain ⟨j,hj⟩ := in_list hi (y:=red b.y) (z:=red b.z)
        (Or.inr ((alternatives red rp b).imp (·.2) (·.2)))
      exact ⟨j, Or.inr ⟨b,hb,hj⟩⟩
  choose lab hl using tot
  have inj : Function.Injective lab := by
    intro x y h
    apply (homEquiv K).injective
    exact Subtype.ext (separates Q π rp (hl x) (h.symm ▸ hl y))
  have fin : Finite (Pt K) := Finite.of_injective lab inj
  refine ⟨Equiv.ofBijective lab (inj.bijective_of_nat_card_le ?_),hl⟩
  rw [Nat.card_fin,card K spl]

theorem identify (rp : red π = 0) {i : κ} {e : Pt K ≃ Fin 7}
    (he : ∀ x, Reads Q π (coord x) (symbols i (e x)))
    (x : Pt K) (j : Fin 7) (h : Reads Q π (coord x) (symbols i j)) : e x = j := by
  have a := he (e.symm j)
  rw [Equiv.apply_symm_apply] at a
  exact e.eq_symm_apply.mp
    ((homEquiv K).injective (Subtype.ext (separates Q π rp h a)))
end

/-- Apply a field automorphism. The sign compensates for its action on π. -/
def transport (b : Branch π) (σ : Gal(K/ℚ)) (s : 𝓞 K)
    (hs : s^2 = 1) (hπ : σ (π:K) = s * (π:K)) : Branch π := by
  let m := MulSemiringAction.toAlgHom ℤ (𝓞 K) σ
  have he : m π = s * π := RingOfIntegers.ext hπ
  refine ⟨m b.x,m b.y,m b.z * s,?_,?_,?_,?_⟩
  · have h := congrArg m b.hy
    rw [map_mul,map_mul,map_sub,map_ofNat,map_pow,map_pow,map_add,map_ofNat,he,mul_pow,
        hs,one_mul] at h
    exact h
  · have h := congrArg m b.hz
    rw [map_mul,map_mul,map_sub,map_ofNat,map_add,map_ofNat,he] at h
    rw [mul_assoc]; exact h
  · simpa only [g,map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat] using congrArg m b.gy
  · rw [mul_pow,hs,mul_one]
    simpa only [map_pow,map_mul,map_sub,map_ofNat] using congrArg m b.gz

theorem read_i {τ : Gal(K/ℚ)} (hτ : τ ∈ Q.inertia Gal(K/ℚ))
    (hπ : τ (π:K) = -(π:K)) {a : K} {t : κ × κ} (h : Reads Q π a t) :
    Reads Q π (τ a) (t.1,-t.2) := by
  rcases h with ⟨rfl,rfl⟩|⟨b,rfl,rfl⟩
  · exact Or.inl ⟨map_zero _,by simp⟩
  let c := transport π b τ (-1) (by simp) (by simpa using hπ)
  refine Or.inr ⟨c,rfl,Prod.ext ?_ ?_⟩
  · exact inertia_eval Q hτ b.y c.y rfl
  · let m := MulSemiringAction.toAlgHom ℤ (𝓞 K) τ
    change red (m b.z * -1) = -red b.z
    rw [mul_neg_one,map_neg,inertia_eval Q hτ b.z (m b.z) rfl]

theorem read_f [Q.LiesOver (span {(23:ℤ)})] {φ : Gal(K/ℚ)}
    (hφ : IsArithFrobAt ℤ φ Q) (hπ : φ (π:K) = (π:K))
    {a : K} {t : κ × κ} (h : Reads Q π a t) :
    Reads Q π (φ a) (t.1^23,t.2^23) := by
  rcases h with ⟨rfl,rfl⟩|⟨b,rfl,rfl⟩
  · exact Or.inl ⟨map_zero _,by simp⟩
  let c := transport π b φ 1 (by simp) (by simpa using hπ)
  refine Or.inr ⟨c,rfl,Prod.ext ?_ ?_⟩
  · exact frob_eval Q hφ b.y c.y rfl
  · let m := MulSemiringAction.toAlgHom ℤ (𝓞 K) φ
    change red (m b.z * 1) = red b.z ^ 23
    rw [mul_one,frob_eval Q hφ b.z (m b.z) rfl]
end M23Audit.Chart
