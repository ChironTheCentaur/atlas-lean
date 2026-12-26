/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CutMix
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24C.SideTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24C.K001_side_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24C.K001_side_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24C.K001_side_c2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24C.K001_side_c3

/-!
# The all-tight chart of type 001 of `F27_24C` from the four boxes of `SideTab`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b.Cut.F27_24C.Side

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.CutMix
open D4Packing.CasePairs.T2b D4Packing.CasePairs.T2b.F27_24C
open D4Packing.CasePairs.T2b.Triples.F27_24C.Tab

/-- The row. -/
noncomputable def row : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  rowT sys_F27_24C F27_24C.tab.fd F27_24C.tab.md t001

theorem hbox : ∀ (i : Fin 4) (e : Fin 3), (SideTab.bx i).lo e < (SideTab.bx i).hi e := by
  decide +kernel

theorem kap_pos : (0 : ℝ) < (SideTab.kap : ℚ) := by
  have : 0 < SideTab.kap := by decide +kernel
  exact_mod_cast this

theorem ubar1_pos : (0 : ℝ) < (ubar 1 : ℚ) := by
  have : 0 < ubar 1 := by decide +kernel
  exact_mod_cast this

/-- `κ` is the ratio of the slopes. -/
theorem kap_mul : ((wQ 0 1 : ℚ) : ℝ) * (SideTab.kap : ℚ) = (wQ 1 0 : ℚ) := by
  have : wQ 0 1 * SideTab.kap = wQ 1 0 := by decide +kernel
  exact_mod_cast this

/-- The largest value of `y 1` and `y 2`. -/
theorem top_le : ((ubar 0 : ℚ) : ℝ) + (SideTab.kap : ℚ) * (ubar 1 : ℚ) ≤ 27 / 10 := by
  have h : ubar 0 + SideTab.kap * ubar 1 ≤ 27 / 10 := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  exact h'

/-- The cube coordinates of the point `y` of a box. -/
noncomputable def zz (B : SideTab.Box) (y : Fin 3 → ℝ) (e : Fin 3) : ℝ :=
  (y e - B.lo e) / (B.hi e - B.lo e)

theorem zz_mul {B : SideTab.Box} (hB : ∀ e, B.lo e < B.hi e) (y : Fin 3 → ℝ) (e : Fin 3) :
    ((B.hi e : ℝ) - B.lo e) * zz B y e = y e - B.lo e := by
  have h : (0 : ℝ) < (B.hi e : ℝ) - B.lo e := by
    have : (B.lo e : ℝ) < B.hi e := by exact_mod_cast hB e
    linarith
  unfold zz; field_simp

theorem ev_aff {B : SideTab.Box} (hB : ∀ e, B.lo e < B.hi e) (c : ℚ) (a : Fin 3 → ℚ)
    (y : Fin 3 → ℝ) :
    (SideTab.aff B c a).ev (zz B y) = c + a 0 * y 0 + a 1 * y 1 + a 2 * y 2 := by
  have h0 := zz_mul hB y 0
  have h1 := zz_mul hB y 1
  have h2 := zz_mul hB y 2
  simp only [SideTab.aff, QE.ev, QE.zv]
  push_cast
  linear_combination (a 0 : ℝ) * h0 + (a 1 : ℝ) * h1 + (a 2 : ℝ) * h2

theorem ev_X {B : SideTab.Box} (hB : ∀ e, B.lo e < B.hi e) (y : Fin 3 → ℝ) (e : Fin 3) :
    (SideTab.X B e).ev (zz B y) = SideTab.sb e + SideTab.sw e * y e := by
  have h := zz_mul hB y e
  have hv : QE.ev (zz B y) (.v e.val) = zz B y e := by fin_cases e <;> rfl
  simp only [SideTab.X, QE.ev] at hv ⊢
  rw [hv]
  push_cast
  linear_combination (SideTab.sw e : ℝ) * h

/-- The mark at the vertex `a` of the point `y`. -/
noncomputable def mk (y : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  SideTab.sg a 0 * y 0 + SideTab.sg a 1 * y 1 + SideTab.sg a 2 * y 2

theorem mk0 (y : Fin 3 → ℝ) : mk y 0 = (y 0 + y 1 - y 2) / 2 := by
  simp [mk, SideTab.sg]; ring
theorem mk1 (y : Fin 3 → ℝ) : mk y 1 = (y 0 - y 1 + y 2) / 2 := by
  simp [mk, SideTab.sg]; ring
theorem mk2 (y : Fin 3 → ℝ) : mk y 2 = (y 1 + y 2 - y 0) / (2 * (SideTab.kap : ℚ)) := by
  simp [mk, SideTab.sg]; ring

/-- One box: the row is at most `L` at the marks and caps of the point `y`. -/
theorem box_le (i : Fin 4) (y : Fin 3 → ℝ)
    (hy : ∀ e, ((SideTab.bx i).lo e : ℝ) ≤ y e ∧ y e ≤ (SideTab.bx i).hi e)
    (hcell : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) → 0 ≤ (SideTab.gg i).ev z →
      row ((SideTab.X (SideTab.bx i) 0).ev z) ((SideTab.X (SideTab.bx i) 1).ev z)
        ((SideTab.X (SideTab.bx i) 2).ev z) ((SideTab.U (SideTab.bx i) 0).ev z)
        ((SideTab.U (SideTab.bx i) 1).ev z) ((SideTab.U (SideTab.bx i) 2).ev z) ≤
          (CutTab.L t001 : ℝ))
    (hg : 0 ≤ (SideTab.gg i).ev (zz (SideTab.bx i) y)) :
    row (SideTab.sb 0 + SideTab.sw 0 * y 0) (SideTab.sb 1 + SideTab.sw 1 * y 1)
      (SideTab.sb 2 + SideTab.sw 2 * y 2) (mk y 0) (mk y 1) (mk y 2) ≤ (CutTab.L t001 : ℝ) := by
  have hB := hbox i
  have h := hcell (zz (SideTab.bx i) y) (fun e => by
    have hp : (0 : ℝ) < ((SideTab.bx i).hi e : ℝ) - (SideTab.bx i).lo e := by
      have : ((SideTab.bx i).lo e : ℝ) < (SideTab.bx i).hi e := by exact_mod_cast hB e
      linarith
    exact ⟨div_nonneg (by linarith [(hy e).1]) hp.le,
      div_le_one_of_le₀ (by linarith [(hy e).2]) hp.le⟩) hg
  simp only [ev_X hB, SideTab.U, ev_aff hB, Rat.cast_zero, zero_add] at h
  exact h

/-- The value of the row at the caps of the marks `a`, `b`, `c`. -/
noncomputable def tight (a b c : ℝ) : ℝ :=
  row (bQ 0 0 + wQ 0 0 * a + wQ 0 0 * b) (bQ 0 1 + wQ 0 1 * a + wQ 1 0 * c)
    (bQ 0 1 + wQ 0 1 * b + wQ 1 0 * c) a b c

/-- Ordered marks: the four boxes cover them. -/
theorem tight_le_sorted {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (ubar 0 : ℚ))
    (hc0 : 0 ≤ c) (hc : c ≤ (ubar 1 : ℚ)) (hs : a + b + c ≤ 1) :
    tight a b c ≤ (CutTab.L t001 : ℝ) := by
  have hk := kap_pos
  have hkw := kap_mul
  have htop := top_le
  have hu1 := ubar1_pos
  set k : ℝ := ((SideTab.kap : ℚ) : ℝ) with hkdef
  have hkc : 0 ≤ k * c := mul_nonneg hk.le hc0
  have hkc' : k * c ≤ k * (ubar 1 : ℚ) := mul_le_mul_of_nonneg_left hc hk.le
  set y : Fin 3 → ℝ := ![a + b, a + k * c, b + k * c] with hy
  have y0 : y 0 = a + b := rfl
  have y1 : y 1 = a + k * c := rfl
  have y2 : y 2 = b + k * c := rfl
  have u0 : mk y 0 = a := by rw [mk0, y0, y1, y2]; ring
  have u1 : mk y 1 = b := by rw [mk1, y0, y1, y2]; ring
  have u2 : mk y 2 = c := by
    rw [mk2, y0, y1, y2, ← hkdef]; field_simp; ring
  have key : tight a b c = row (SideTab.sb 0 + SideTab.sw 0 * y 0)
      (SideTab.sb 1 + SideTab.sw 1 * y 1) (SideTab.sb 2 + SideTab.sw 2 * y 2)
      (mk y 0) (mk y 1) (mk y 2) := by
    rw [u0, u1, u2, y0, y1, y2]
    unfold tight
    congr 1
    · simp [SideTab.sb, SideTab.sw]; ring
    · simp only [SideTab.sb, SideTab.sw, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination -c * hkw
    · simp only [SideTab.sb, SideTab.sw, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -c * hkw
  rw [key]
  have r0 : 0 ≤ y 0 := by rw [y0]; linarith
  have r1 : y 0 ≤ 1 := by rw [y0]; linarith
  have r2 : 0 ≤ y 1 := by rw [y1]; linarith
  have r3 : y 1 ≤ y 2 := by rw [y1, y2]; linarith
  have r4 : y 2 ≤ 27 / 10 := by rw [y2]; linarith
  rcases le_total (y 1) 1 with c1 | c1
  · refine box_le 0 y (fun e => ?_) K001_side_c0.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · simp [SideTab.gg, QE.ev]
  rcases le_total (y 1) 2 with c2 | c2
  · refine box_le 1 y (fun e => ?_) K001_side_c1.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · simp [SideTab.gg, QE.ev]
  rcases le_total (y 0) (2 / 3) with c3 | c3
  · refine box_le 2 y (fun e => ?_) K001_side_c2.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · change 0 ≤ (SideTab.gV (SideTab.bx 2)).ev _
      simp only [SideTab.gV, ev_aff (hbox 2)]
      have h : ((1 : ℚ) : ℝ) + ((-(SideTab.sg 2 0 / ubar 1) : ℚ) : ℝ) * y 0 +
          ((-(SideTab.sg 2 1 / ubar 1) : ℚ) : ℝ) * y 1 +
          ((-(SideTab.sg 2 2 / ubar 1) : ℚ) : ℝ) * y 2 = 1 - mk y 2 / (ubar 1 : ℚ) := by
        simp only [mk]; push_cast; ring
      rw [h, u2, sub_nonneg]
      exact div_le_one_of_le₀ hc hu1.le
  · refine box_le 3 y (fun e => ?_) K001_side_c3.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · change 0 ≤ (SideTab.gS (SideTab.bx 3)).ev _
      simp only [SideTab.gS, ev_aff (hbox 3)]
      have h : ((1 : ℚ) : ℝ) +
          ((-(SideTab.sg 0 0 + SideTab.sg 1 0 + SideTab.sg 2 0) : ℚ) : ℝ) * y 0 +
          ((-(SideTab.sg 0 1 + SideTab.sg 1 1 + SideTab.sg 2 1) : ℚ) : ℝ) * y 1 +
          ((-(SideTab.sg 0 2 + SideTab.sg 1 2 + SideTab.sg 2 2) : ℚ) : ℝ) * y 2 =
          1 - (mk y 0 + mk y 1 + mk y 2) := by
        simp only [mk]; push_cast; ring
      rw [h, u0, u1, u2]
      linarith

theorem row01 (X Y Z A B D : ℝ) : row X Z Y B A D = row X Y Z A B D :=
  rowT_swap01 F27_24C.tab sys_F27_24C (t := t001) rfl flow_sym_001_01 X Y Z A B D

theorem tight01 (a b c : ℝ) : tight b a c = tight a b c := by
  unfold tight
  rw [← row01]; congr 1; ring

theorem tight_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : a ≤ (ubar 0 : ℚ))
    (hb' : b ≤ (ubar 0 : ℚ)) (hc' : c ≤ (ubar 1 : ℚ)) (hs : a + b + c ≤ 1) :
    tight a b c ≤ (CutTab.L t001 : ℝ) := by
  rcases le_total a b with h1 | h1
  · exact tight_le_sorted ha h1 hb' hc hc' hs
  · rw [← tight01]; exact tight_le_sorted hb h1 ha' hc hc' (by linarith)

/-- **The chart with every mark free and every side at its cap.** -/
theorem cut_mmm_j012 {hA : Fin 3 → ℚ} (h0 : hA 0 = ubar 0) (h1 : hA 1 = ubar 0)
    (h2 : hA 2 = ubar 1) : CutOK (fun a => (hA a : ℝ)) (fun e => (CutTab.bq t001 e : ℝ))
    (fun e a => (CutTab.wq t001 e a : ℝ)) (CutTab.L t001 : ℝ) row ![none, none, none]
    {0, 1, 2} := by
  intro x u hu _ _ _ hJx hs _ _
  have x0 := hJx 0 (by decide)
  have x1 := hJx 1 (by decide)
  have x2 := hJx 2 (by decide)
  have v0 := hu 0
  have v1 := hu 1
  have v2 := hu 2
  simp only [h0, h1, h2] at v0 v1 v2
  have e0 : capS (fun e => (CutTab.bq t001 e : ℝ)) (fun e a => (CutTab.wq t001 e a : ℝ)) u 0 =
      bQ 0 0 + wQ 0 0 * u 0 + wQ 0 0 * u 1 := rfl
  have e1 : capS (fun e => (CutTab.bq t001 e : ℝ)) (fun e a => (CutTab.wq t001 e a : ℝ)) u 1 =
      bQ 0 1 + wQ 0 1 * u 0 + wQ 1 0 * u 2 := rfl
  have e2 : capS (fun e => (CutTab.bq t001 e : ℝ)) (fun e a => (CutTab.wq t001 e a : ℝ)) u 2 =
      bQ 0 1 + wQ 0 1 * u 1 + wQ 1 0 * u 2 := rfl
  rw [x0, x1, x2, e0, e1, e2]
  exact tight_le v0.1 v1.1 v2.1 v0.2 v1.2 v2.2 hs

end D4Packing.CasePairs.T2b.Cut.F27_24C.Side
