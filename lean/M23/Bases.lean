/-
Explicit bases of `H¹par(P0)` and of the Golay Lagrangian `W` for the triple
`(g₁, g₂, g₃)` of [HJLPPZ] ([GM, Theorem 4.8, Remark 4.6]).

`M23.Data.basisH` lists eight triples of vectors `v` with eight linear forms `μ`.  For
each entry, `dif v = (gⱼ vⱼ + vⱼ)` is a parabolic cocycle with values in `P0`, and the
forms vanish on coboundaries and are dual to the cocycles; the kernel checks this
(`basisH_check`).  So the eight classes are linearly independent, and since `H¹par(P0)` has
dimension `8` (`M23.ResultA`) they are a basis (`basisH1par`).

The first four triples have their entries in the Golay code (`basisW` gives their
coordinates, `basisW_check`), so their classes lie in `W`.  As `W` has dimension `4`,
they are a basis of `W` (`basisWG`), and `W` is the span of the first four vectors of the
basis of `H¹par(P0)` (`WG_eq_span`).

[GM] J. A. Janik, The Golay code and the arithmetic of the Mathieu M23 cover.
-/
import M23.ConjCohomology
import M23.Data.Bases

namespace Mathieu

open M23.Kit M23.Data PermModule PerfectCode Parabolic Module Nielsen

local notation "𝔽" => ZMod 2

/-! ### Independence by duality -/

/-- Classes of cocycles given by primitives are linearly independent when there are even
linear forms, vanishing on coboundaries, that are dual to the cocycles. -/
theorem cls_linearIndependent (g : Fin 3 → M23) {m : ℕ} (v : Fin m → M3) (μ : Fin m → M3)
    (hrel : ∀ i, relM (invC g) (difM (invC g) (v i)) = 0)
    (hev : ∀ i, even3 (μ i) = true) (hco : ∀ i, coM (fwdC g) (μ i) = 0)
    (hpair : ∀ i j, pairM (μ j) (difM (invC g) (v i)) = if i = j then 1 else 0) :
    LinearIndependent 𝔽 (fun i => cls g (v i)) := by
  let zz : Fin m → Zpar (rep0 M23) g := fun i =>
    ⟨pt (difM (invC g) (v i)), pt_mem_Zpar g (hrel i)⟩
  have e : (fun i => cls g (v i)) =
      fun i => (Submodule.Quotient.mk (zz i) : H1par (rep0 M23) g) :=
    funext fun i => cls_eq g (hrel i)
  rw [e]
  refine linearIndependent_mk (rep0 M23) zz (fun j => form (μ j))
    (fun j c hc => form_Bpar g (hco j) hc) fun i j => ?_
  show form (μ j) (pt (difM (invC g) (v i))) = _
  rw [form_pt (hev j), hpair i j]
  split_ifs <;> simp

/-- The tests on a list of entries `(v, μ)`: the triple `dif v` satisfies the cocycle
relation, the linear form of `μ` is even and vanishes on coboundaries, and the forms are
dual to the cocycles. -/
def basOK (y f : M3) (L : List (M3 × M3)) : Bool :=
  (List.range L.length).all fun i =>
    Nat.beq (relM y (difM y (L.getD i dR).1)) 0 &&
    even3 (L.getD i dR).2 && Nat.beq (coM f (L.getD i dR).2) 0 &&
    (List.range L.length).all fun j =>
      Nat.beq (pairM (L.getD j dR).2 (difM y (L.getD i dR).1)) (cond (Nat.beq i j) 1 0)

theorem basOK_spec {y f : M3} {L : List (M3 × M3)} (h : basOK y f L = true) :
    (∀ i : Fin L.length, relM y (difM y (L.getD i dR).1) = 0) ∧
    (∀ i : Fin L.length, even3 (L.getD i dR).2 = true) ∧
    (∀ i : Fin L.length, coM f (L.getD i dR).2 = 0) ∧
    (∀ i j : Fin L.length,
      pairM (L.getD j dR).2 (difM y (L.getD i dR).1) = if i = j then 1 else 0) := by
  have key := fun i : Fin L.length => all_range h i.isLt
  simp only [Bool.and_eq_true, nat_beq_iff] at key
  refine ⟨fun i => (key i).1.1.1, fun i => (key i).1.1.2, fun i => (key i).1.2, fun i j => ?_⟩
  have h1 := all_range (key i).2 j.isLt
  rw [nat_beq_iff, cond_beq] at h1
  rw [h1]
  simp only [Fin.val_inj]

/-! ### The triple of Huang et al. -/

/-- The triple `(g₁, g₂, g₃)` as a tuple. -/
abbrev gH : Fin 3 → M23 := tuple hjlppz

theorem invC_hjlppz : invC gH = (c1inv, c2inv, c3inv) := by
  show (code g₁⁻¹, code g₂⁻¹, code g₃⁻¹) = _
  rw [code_g₁_inv, code_g₂_inv, code_g₃_inv]

theorem fwdC_hjlppz : fwdC gH = (c1, c2, c3) := by
  show (code g₁, code g₂, code g₃) = _
  rw [code_g₁, code_g₂, code_g₃]

theorem basisH_check : basOK (c1inv, c2inv, c3inv) (c1, c2, c3) basisH = true := by
  decide +kernel

theorem basisH_length : basisH.length = 8 := by decide

/-- The first four primitives are the Golay words with the coordinates `basisW`. -/
theorem basisW_check :
    (List.range 4).all (fun i =>
      eq3 (comb3 golayBasis (basisW.getD i (0, 0, 0))) (basisH.getD i dR).1) = true := by
  decide +kernel

/-- The primitives of the eight cocycles. -/
def hPrim (i : Fin 8) : M3 := (basisH.getD i dR).1

/-- The eight linear forms. -/
def hForm (i : Fin 8) : M3 := (basisH.getD i dR).2

/-- The classes of the eight cocycles. -/
def hClass (i : Fin 8) : H1par (rep0 M23) gH := cls gH (hPrim i)

theorem hPrim_rel (i : Fin 8) : relM (invC gH) (difM (invC gH) (hPrim i)) = 0 := by
  rw [invC_hjlppz]
  exact (basOK_spec basisH_check).1 (Fin.cast basisH_length.symm i)

theorem hClass_linearIndependent : LinearIndependent 𝔽 hClass := by
  obtain ⟨-, r2, r3, r4⟩ := basOK_spec basisH_check
  refine cls_linearIndependent gH hPrim hForm hPrim_rel
    (fun i => r2 (Fin.cast basisH_length.symm i))
    (fun i => by rw [fwdC_hjlppz]; exact r3 (Fin.cast basisH_length.symm i)) fun i j => ?_
  rw [invC_hjlppz]
  have := r4 (Fin.cast basisH_length.symm i) (Fin.cast basisH_length.symm j)
  simp only [Fin.cast_inj] at this
  exact this

/-- **An explicit basis of `H¹par(P0)`** for the triple `(g₁, g₂, g₃)`. -/
noncomputable def basisH1par : Basis (Fin 8) 𝔽 (H1par (rep0 M23) gH) :=
  basisOfLinearIndependentOfCardEqFinrank hClass_linearIndependent
    (by rw [Fintype.card_fin]; exact (finrank_H1par_Ni hjlppz_mem).symm)

theorem basisH1par_apply (i : Fin 8) : basisH1par i = hClass i := by
  rw [basisH1par, coe_basisOfLinearIndependentOfCardEqFinrank]

/-! ### The Lagrangian -/

/-- The inclusion of the first four indices. -/
abbrev low (i : Fin 4) : Fin 8 := Fin.castLE (by norm_num) i

theorem hPrim_golay (i : Fin 4) :
    hPrim (low i) = comb3 golayBasis (basisW.getD i (0, 0, 0)) :=
  (eq3_spec (all_range basisW_check i.isLt)).symm

/-- The first four classes lie in `W`. -/
theorem hClass_mem_WG (i : Fin 4) : hClass (low i) ∈ WG gH := by
  have h := hPrim_rel (low i)
  unfold hClass
  rw [hPrim_golay] at h ⊢
  exact cls_mem_WG gH _ h

/-- The first four classes, as elements of `W`. -/
def wClass (i : Fin 4) : WG gH := ⟨hClass (low i), hClass_mem_WG i⟩

theorem wClass_linearIndependent : LinearIndependent 𝔽 wClass := by
  have h : LinearIndependent 𝔽 (fun i : Fin 4 => hClass (low i)) :=
    hClass_linearIndependent.comp _ (Fin.castLE_injective _)
  exact LinearIndependent.of_comp (WG gH).subtype h

/-- **An explicit basis of the Golay Lagrangian `W`** for the triple `(g₁, g₂, g₃)`. -/
noncomputable def basisWG : Basis (Fin 4) 𝔽 (WG gH) :=
  basisOfLinearIndependentOfCardEqFinrank wClass_linearIndependent
    (by rw [Fintype.card_fin]; exact (finrank_WG_Ni hjlppz_mem).symm)

theorem basisWG_apply (i : Fin 4) : basisWG i = wClass i := by
  rw [basisWG, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The basis of `W` consists of the first four vectors of the basis of `H¹par(P0)`. -/
theorem basisWG_coe (i : Fin 4) :
    (basisWG i : H1par (rep0 M23) gH) = basisH1par (low i) := by
  rw [basisWG_apply, basisH1par_apply]
  rfl

/-- **`W` is the span of the first four vectors of the basis of `H¹par(P0)`.** -/
theorem WG_eq_span :
    WG gH = Submodule.span 𝔽 (Set.range fun i : Fin 4 => basisH1par (low i)) := by
  have h := congrArg (Submodule.map (WG gH).subtype) basisWG.span_eq
  rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp] at h
  rw [← h]
  congr 2
  funext i
  exact basisWG_coe i

end Mathieu
