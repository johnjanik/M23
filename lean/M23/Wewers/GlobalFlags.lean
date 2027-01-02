import M23.Wewers.GlobalCharacter

/-! Identify the two abstract wild orbits in the marked graph with
distinct closed points of the actual crossing chart. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity M23.Kit M23.Data
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {ζ : k} {j : Position}

theorem Aligned.mark_eq (h : p.Aligned P H F) (r s : M23) (u : k) (hu : u ≠ 0) :
    RingHom.ker (p.readMark F r u) = RingHom.ker (p.readMark F s u) ↔
      (QuotientGroup.mk r : WildOrbit) = QuotientGroup.mk s := by
  have eq := h.mark_stabilizer s u hu (s*r⁻¹)
  change RingHom.ker (p.readMark F ((s*r⁻¹)⁻¹*s) u) = RingHom.ker (p.readMark F s u) ↔ _ at eq
  rw [show (s*r⁻¹)⁻¹*s = r by group,show s⁻¹*(s*r⁻¹)*s = r⁻¹*s by group] at eq
  rw [QuotientGroup.eq]
  exact eq

theorem Aligned.same_orbit (h : p.Aligned P H F) (r s : M23) (u v : k)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (e : RingHom.ker (p.readMark F r u) = RingHom.ker (p.readMark F s v)) :
    u^11 = v^11 := by
  let d : inertia := ⟨r⁻¹*s,QuotientGroup.eq.mp (h.mark_component r s u v hu e)⟩
  have eq : p.readMark F s v = p.readMark F r (h.markedCharacter d*v) := by
    have hd : s = r*d.val := (mul_inv_cancel_left _ _).symm
    rw [hd]
    exact RingHom.ext fun x => value_scaled _ (h.nonzero d) _ _ (h.coordinate d r x)
  rw [eq] at e
  have hd : h.markedCharacter d ^ 11 = 1 := (p.character_spec (h.pull d)).1
  rw [h.distinct_marks _ _ _ (mul_ne_zero (h.nonzero _) hv) e,mul_pow,hd,one_mul]

theorem wild_card : Nat.card WildOrbit = 443520 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h := wild.card_mul_index
  rw [show Nat.card wild = 23 from by
    rw [wild,Nat.card_zpowers,orderOf_eq_prime wild_power wild_nontrivial],
    Subgroup.index_eq_card,card_M23] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 23) h

def wildIdeal (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) (ζ : k) (j : Position)
    (w : Bool × WildOrbit) : Ideal (p.chart F) :=
  RingHom.ker (p.readMark F w.2.out (centralMark ζ j (w.1,0)))

theorem Aligned.wild_mk (h : p.Aligned P H F) (hz : IsPrimitiveRoot ζ 12)
    (j : Position) (s : Bool) (r : M23) :
    p.wildIdeal F ζ j (s,QuotientGroup.mk r) =
      RingHom.ker (p.readMark F r (centralMark ζ j (s,0))) := by
  exact (h.mark_eq _ _ _ ((central_distinct hz j).2 _)).mpr (Quotient.out_eq' _)

theorem Aligned.wild_injective (h : p.Aligned P H F) (hz : IsPrimitiveRoot ζ 12)
    (j : Position) : Function.Injective (p.wildIdeal F ζ j) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ e
  have ne := (central_distinct hz j).2
  have he := h.same_orbit a.out b.out _ _ (ne (s,0)) (ne (t,0)) e
  rw [mark_eleven hz,mark_eleven hz] at he
  have st : s = t := by
    cases s <;> cases t <;> first | rfl | exact ((location_signature hz (flip j)).1 he).elim |
      exact ((location_signature hz (flip j)).1 he.symm).elim
  subst t
  have eq := (h.mark_eq a.out b.out _ (ne (s,0))).mp e
  rw [show (QuotientGroup.mk a.out : WildOrbit) = a from Quotient.out_eq' _,
    show (QuotientGroup.mk b.out : WildOrbit) = b from Quotient.out_eq' _] at eq
  rw [eq]

theorem Special.all_marks (a : p.Special P H F j (2 : k)⁻¹) (hz : IsPrimitiveRoot ζ 12)
    (s : Bool) (l : Fin 11) (r : M23) :
    RingHom.ker (p.readMark F r (centralMark ζ j (s,l))) ∈ Set.range (p.wildIdeal F ζ j) := by
  have step (m : Fin 11) (b : M23) :
      RingHom.ker (p.readMark F b (centralMark ζ j (s,Central.rotate m))) =
      RingHom.ker (p.readMark F ((b*horizontal j*b⁻¹)⁻¹*b) (centralMark ζ j (s,m))) :=
    congrArg RingHom.ker (RingHom.ext fun x => (a.read_horizontal hz b s m x).symm)
  obtain ⟨n,hn⟩ := (show ∀ l : Fin 11, ∃ n : Fin 11,
      (Central.rotate : Fin 11 → Fin 11)^[n.val] 0 = l by decide +kernel) l
  rw [← hn]
  generalize n.val = t
  induction t generalizing r with
  | zero => exact ⟨_,a.aligned.wild_mk hz j s r⟩
  | succ t ih =>
      rw [Function.iterate_succ_apply',step]
      exact ih _

structure WildFlags (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) (ζ : k) (j : Position) : Prop where
  distinct : Function.Injective (p.wildIdeal F ζ j)
  closed : ∀ w, (p.wildIdeal F ζ j w).IsMaximal
  translate : ∀ (s : Bool) (w : WildOrbit) (g : M23),
    (p.wildIdeal F ζ j (s,g • w)).comap (p.chartAction F g) = p.wildIdeal F ζ j (s,w)
  component : ∀ w r u, p.wildIdeal F ζ j w = RingHom.ker (p.readMark F r u) →
    overCentre w.2 = QuotientGroup.mk r
  count : Nat.card (Set.range (p.wildIdeal F ζ j)) = 887040
  fibre : ∀ r u, u^253 = 1 ∨ u^253 = location ζ j →
    RingHom.ker (p.readMark F r u) ∈ Set.range (p.wildIdeal F ζ j)

theorem Special.wild_flags (a : p.Special P H F j (2:k)⁻¹) (hz : IsPrimitiveRoot ζ 12) :
    p.WildFlags F ζ j := by
  have hi := a.aligned.wild_injective hz j
  have hn := (central_distinct hz j).2
  refine ⟨hi,fun w => RingHom.ker_isMaximal_of_surjective _
    (a.aligned.read_surjective _ _ (hn _)),?_,?_,?_,?_⟩
  · intro s w g
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective w
    change (p.wildIdeal F ζ j (s,QuotientGroup.mk (g*b))).comap _ = _
    rw [a.aligned.wild_mk hz,a.aligned.wild_mk hz]
    change RingHom.ker (p.readMark F (g⁻¹*(g*b)) _) = _
    rw [inv_mul_cancel_left]
  · rintro ⟨s,w⟩ r u he
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective w
    rw [a.aligned.wild_mk hz] at he
    exact a.aligned.mark_component b r _ u (hn _) he
  · rw [Nat.card_range_of_injective hi,Nat.card_prod,wild_card,Nat.card_eq_fintype_card,
      Fintype.card_bool]
  · intro r u hu
    obtain ⟨⟨s,l⟩,rfl⟩ := (central_fibre hz j u).mpr hu
    exact a.all_marks hz s l r

end Mathieu.LocalTails.Tail.InfinityChart
