import M23.Wewers.GlobalFiniteSign
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! Finite inertia acts on every critical pair through the same sign.
A nonidentity element must move every sheet reducing to the critical
divisor, and two such movements on a given sheet always coincide. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.FinitePlace
variable {k B G : Type} [Field k] [CharP k 23] [CommRing B] [Algebra k B]
    [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B] [Group G] [MulSemiringAction G B]
    {i : Tail} {t : B} (ht : t ≠ 0) (q : Ideal B) [q.IsMaximal]
    {S : Type} [MulAction G S] (f : S → Sheet i k t)
    (hf : Function.Injective f)
    (hh : ∀ g : G, ∀ a x, (f (g • a)).val x = g • (f a).val x)
    (faith : ∀ g h : G, (∀ a : S, g • a = h • a) → g = h)
local notation "ρ" => Ideal.Quotient.mk q

include hh in
omit [CharP k 23] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B] [q.IsMaximal] in
theorem red {g : G} (hg : g ∈ q.inertia G) (a : S) (x : i.Source k) :
    ρ ((f (g • a)).val x) = ρ ((f a).val x) := by
  rw [hh]; exact Ideal.Quotient.eq.mpr (hg _)

include ht hh in
omit [CharP k 23] [IsNoetherianRing B] [q.IsMaximal] in
theorem invariant {g : G} (hg : g ∈ q.inertia G) (a b : S) :
    ρ (sign ht (f (g • a)) (f (g • b))) = ρ (sign ht (f a) (f b)) := by
  have he : sign ht (f (g • a)) (f (g • b)) = g • sign ht (f a) (f b) := by
    apply mul_right_cancel₀ (dn ht (f (g • a)))
    rw [sign_mul]
    unfold d u
    rw [hh,hh,hh,← smul_mul',← smul_mul']
    exact congrArg (g • ·) (sign_mul ht (f a) (f b)).symm
  rw [he]; exact Ideal.Quotient.eq.mpr (hg _)

include ht hf hh in
theorem moving {g : G} (hg : g ∈ q.inertia G) {a : S} (ha : g • a ≠ a) :
    d (f a) ∈ q ∧ ρ (sign ht (f a) (f (g • a))) = -ρ (u (f a)) :=
  opposite ht q _ _ (fun x => (red q f hh hg a x).symm) (hf.ne ha.symm)

include ht hf hh faith in
theorem moves_all {g : G} (hg : g ∈ q.inertia G) (hne : g ≠ 1)
    {b : S} (hb : d (f b) ∈ q) : g • b ≠ b := by
  let := Ideal.Quotient.field q
  intro hfix
  obtain ⟨a,ha⟩ : ∃ a : S, g • a ≠ a := by
    by_contra! e
    exact hne (faith g 1 (by intro z; rw [one_smul,e]))
  obtain ⟨hd,hs⟩ := moving ht q f hf hh hg ha
  obtain ⟨h2,hua⟩ := units q (f a) hd
  have hu : ρ (sign ht (f a) (f b)) ≠ 0 := by
    have e := congrArg ρ (triangle ht (f a) (f b) (f a))
    rw [diag,map_mul,map_mul] at e
    exact left_ne_zero_of_mul (e.trans_ne ((units q (f b) hb).2.mul hua).ne_zero)
  have e := congrArg ρ (triangle ht (f (g • a)) (f a) (f b))
  have h := invariant ht q f hh hg a b
  rw [hfix] at h
  rw [map_mul,map_mul,h,sign_flip,hs] at e
  have hh' : (2 : B ⧸ q) * ρ (u (f a)) * ρ (sign ht (f a) (f b)) = 0 := by
    linear_combination -e
  exact (mul_ne_zero (h2.mul hua).ne_zero hu) hh'

include ht hf hh faith in
theorem common_move {g h : G} (hg : g ∈ q.inertia G) (hh' : h ∈ q.inertia G)
    (ng : g ≠ 1) (nh : h ≠ 1) : g = h := by
  let := Ideal.Quotient.field q
  apply faith
  intro a
  by_cases hda : d (f a) ∈ q
  · have gmove := moves_all ht q f hf hh faith hg ng hda
    have hmove := moves_all ht q f hf hh faith hh' nh hda
    have lg := (moving ht q f hf hh hg gmove).2
    have lh := (moving ht q f hf hh hh' hmove).2
    by_contra hbad
    have lm := (opposite ht q _ _ (fun x => (red q f hh hg a x).trans
      (red q f hh hh' a x).symm) (hf.ne hbad)).2
    have ru : ρ (u (f (g • a))) = ρ (u (f a)) := red q f hh hg a _
    have e := congrArg ρ (triangle ht (f (g • a)) (f a) (f (h • a)))
    rw [map_mul,map_mul,lm,ru,sign_flip,lg,lh] at e
    have hu := units q (f a) hda
    exact ((hu.1.mul hu.2).mul hu.2).ne_zero (by linear_combination e)
  · have gfix : g • a = a := by
      by_contra he
      exact hda (moving ht q f hf hh hg he).1
    have hfix : h • a = a := by
      by_contra he
      exact hda (moving ht q f hf hh hh' he).1
    exact gfix.trans hfix.symm

include ht hf hh faith in
theorem finite_bound : Nat.card (q.inertia G) ≤ 2 ∧
    (q.inertia G ≠ ⊥ → (i = prim7 ∨ i = prim8) ∧ t ∈ q) := by
  by_cases he : q.inertia G = ⊥
  · simp [he]
  obtain ⟨g,hg,hne⟩ : ∃ g ∈ q.inertia G, g ≠ 1 := by
    by_contra! e
    exact he (bot_unique (fun g hg => Subgroup.mem_bot.mpr (e g hg)))
  have hs : (q.inertia G : Set G) ⊆ {g,1} := by
    intro h hh'
    by_cases hn : h = 1
    · exact Or.inr hn
    exact Or.inl (common_move ht q f hf hh faith hh' hg hn hne)
  refine ⟨?_, fun _ => ?_⟩
  · change Nat.card (↥(q.inertia G : Set G)) ≤ 2
    rw [Nat.card_coe_set_eq]
    apply (Set.ncard_le_ncard hs).trans
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le g ({1} : Set G)
  obtain ⟨a,ha⟩ : ∃ a : S, g • a ≠ a := by
    by_contra! e
    exact hne (faith g 1 (by intro z; rw [one_smul,e]))
  have hd := (moving ht q f hf hh hg ha).1
  refine ⟨?_,?_⟩
  case refine_2 =>
    have h := q.mul_mem_right (u (f a)) (Ideal.pow_mem_of_mem q hd 2 (by decide))
    rwa [product] at h
  by_contra hp
  have he : i.critical k = 1 := by
    cases i
    · exact False.elim (hp (Or.inl rfl))
    · exact False.elim (hp (Or.inr rfl))
    · rfl
    · rfl
  unfold d D at hd
  rw [he,map_one,map_one] at hd
  exact (Ideal.IsMaximal.ne_top ‹q.IsMaximal›) (q.eq_top_iff_one.mpr hd)

end Mathieu.LocalTails.Tail.FinitePlace
