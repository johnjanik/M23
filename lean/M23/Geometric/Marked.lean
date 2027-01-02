import M23.Geometric.Alignment
import M23.Geometric.Pointed

/-!
The coordinate of each marked singular point is specified by the ratio of
map sections. This predicate contains no labelling or group action.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
open Mathieu.LocalTails M23Audit.Joint
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private theorem unique_value {k : Type*} [Field k] [CharP k 23] {y u v : k}
    {c : Pointed.Chart} (hu : Pointed.Checked y c u) (hv : Pointed.Checked y c v) : u = v := by
  have den := hu.2.2.2.2.1
  have nz : (c.scale : k) * Pointed.value y c c.den ≠ 0 := by
    intro h
    rw [h,mul_zero] at den
    exact zero_ne_one den
  exact frobenius_inj k 23 (mul_right_cancel₀ nz
    (hu.2.2.2.2.2.trans hv.2.2.2.2.2.symm))

variable {K : Type*} [Field K] [NumberField K] {Q : Ideal (𝓞 K)} {π i : 𝓞 K}
local notation "κ" => 𝓞 K ⧸ Q
local notation "red" => Ideal.Quotient.mk Q

def Marked (Q : Ideal (𝓞 K)) (π : 𝓞 K) (x : Pt K) (u : 𝓞 K ⧸ Q) : Prop :=
  (coord x = 0 ∧ Pointed.Checked 0 Pointed.zero u) ∨
  ∃ b : Branch π, (b.x:K) = coord x ∧
    ((Ideal.Quotient.mk Q b.x = 5 ∧ Pointed.Checked (Ideal.Quotient.mk Q b.y) Pointed.five u) ∨
     (Ideal.Quotient.mk Q b.x = -8 ∧ Pointed.Checked (Ideal.Quotient.mk Q b.y) Pointed.negEight u))

section
variable [Q.IsMaximal] [CharP (𝓞 K ⧸ Q) 23]
local instance : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q

private theorem marked_exists (hp : π^4 = -23) (x : Pt K) :
    ∃ u, Marked Q π x u := by
  rcases (homEquiv K x).property with h|h
  · exact ⟨-1,Or.inl ⟨h,Pointed.chart_zero⟩⟩
  have rp : red π = 0 := by
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    rw [← map_pow,hp,map_neg,map_ofNat,pzero,neg_zero]
  obtain ⟨b,hb⟩ := lift_branch hp _ h
  rcases alternatives red rp b with ⟨hx,hy,_⟩|⟨hx,hy,_⟩
  · exact ⟨_,Or.inr ⟨b,hb,Or.inl ⟨hx,Pointed.chart_five _ hy⟩⟩⟩
  · exact ⟨_,Or.inr ⟨b,hb,Or.inr ⟨hx,Pointed.chart_negEight _ hy⟩⟩⟩

private theorem marked_value (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1)
    (x : Pt K) (u : κ) (h : Marked Q π x u) :
    u = markedValue (red i) (R.order x) := by
  have rp : red π = 0 := by
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    rw [← map_pow,hp,map_neg,map_ofNat,pzero,neg_zero]
  have ri : (red i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have p : (23:κ) = 0 := pzero
  have read : ∀ a, Reads Q π (coord a) (symbols (red i) (R.order a)) := R.read
  have hne : (5:κ) ≠ -8 := by
    intro he
    apply one_ne_zero (α:=κ)
    linear_combination 16*he - 9*p
  rcases h with ⟨hx,hu⟩|⟨b,hb,hc⟩
  · have e : R.order x = 0 := identify Q π rp read x 0 (Or.inl ⟨hx,rfl⟩)
    rw [e]
    exact unique_value hu Pointed.chart_zero
  have find (j : Fin 7) (e : (red b.y,red b.z) = symbols (red i) j) : R.order x = j :=
    identify Q π rp read x j (Or.inr ⟨b,hb,e⟩)
  rcases hc with ⟨hx,hu⟩|⟨hx,hu⟩
  · have hyz := (alternatives red rp b).resolve_right (fun t => hne (hx.symm.trans t.1))
    have hy := hyz.2.1
    have hz := hyz.2.2
    have ey : (red b.y)^2 = (9*red i)^2 := by linear_combination hy - 81 * ri + 4 * p
    rw [unique_value hu (Pointed.chart_five _ hy)]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ey with e|e
    · rw [find 1 (by rw [e,hz]; rfl),e]; rfl
    · rw [find 2 (by rw [e,hz]; rfl),e]; rfl
  · have hyz := (alternatives red rp b).resolve_left (fun t => hne (t.1.symm.trans hx))
    have hy := hyz.2.1
    have hz := hyz.2.2
    have ey : (red b.y)^2 = (8*red i)^2 := by linear_combination hy - 64 * ri + 3 * p
    rw [unique_value hu (Pointed.chart_negEight _ hy)]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ey with e|e
    · rw [e] at hz
      have a : (red b.z)^2 = (11*(1-red i))^2 := by linear_combination hz - 121 * ri + 6 * red i * p
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ a with z|z
      · rw [find 3 (by rw [e,z]; rfl),e]; rfl
      · rw [find 4 (by rw [e,z]; rfl),e]; rfl
    · rw [e] at hz
      have a : (red b.z)^2 = (11*(1+red i))^2 := by linear_combination hz - 121 * ri - 6 * red i * p
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ a with z|z
      · rw [find 5 (by rw [e,z]; rfl),e]; rfl
      · rw [find 6 (by rw [e,z]; rfl),e]; rfl

theorem marked_iff (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1)
    (x : Pt K) (u : κ) :
    Marked Q π x u ↔ u = location (zeta (red i)) (pos (R.order x)) := by
  have ri : (red i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  rw [location_pos ri]
  obtain ⟨v,hv⟩ := marked_exists (Q:=Q) hp x
  exact ⟨marked_value R hp hi x u, fun h => (h.trans (marked_value R hp hi x v hv).symm).symm ▸ hv⟩

/-- A criterion for arbitrary previously constructed patch data. Only the
geometric evaluations and a square condition are required. -/
theorem marked_compatible (R : Realization Q π i) (hp : π^4 = -23) (hi : i^2 = -1)
    (D : PatchData) (e : Pt K ≃ Points)
    (mark : ∀ j t, Marked Q π (e.symm (D.patch j t)) (location (zeta (red i)) j))
    (sq : ∀ x, D.frob (D.frob x) = x) : Nonempty (AtPlace Q π D e) := by
  have ri : (red i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  apply aligned_at_place R D e _ sq
  intro j t
  exact locations_injective (primitive ri) (((marked_iff R hp hi _ _).mp (mark j t)).symm)
end

end M23Audit.Chart
