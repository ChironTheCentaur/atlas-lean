/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CutMix
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_3.SideTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_3.K000_side_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_3.K000_side_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_3.K000_side_c2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_3.K000_side_c3

/-!
# The all-tight chart of type 000 of `F27_24B_3` from the four boxes of `SideTab`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b.Cut.F27_24B_3.Side

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.CutMix
open D4Packing.CasePairs.T2b D4Packing.CasePairs.T2b.F27_24B_3
open D4Packing.CasePairs.T2b.Triples.F27_24B_3.Tab

/-- The row. -/
noncomputable def row : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  rowT sys_F27_24B_3 F27_24B_3.tab.fd F27_24B_3.tab.md t000

theorem hbox : ∀ (i : Fin 4) (e : Fin 3), (SideTab.bx i).lo e < (SideTab.bx i).hi e := by
  decide +kernel

theorem ubar_pos : (0 : ℝ) < (ubar 0 : ℚ) := by
  have : 0 < ubar 0 := by decide +kernel
  exact_mod_cast this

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
    (SideTab.X B e).ev (zz B y) = bQ 0 0 + 2 * ubar 0 * wQ 0 0 * y e := by
  have h := zz_mul hB y e
  have hv : QE.ev (zz B y) (.v e.val) = zz B y e := by fin_cases e <;> rfl
  simp only [SideTab.X, QE.ev] at hv ⊢
  rw [hv]
  push_cast
  linear_combination (2 * ubar 0 * wQ 0 0 : ℝ) * h

/-- One box: the row is at most `L` at the marks and caps of the point `y`. -/
theorem box_le (i : Fin 4) (y : Fin 3 → ℝ)
    (hy : ∀ e, ((SideTab.bx i).lo e : ℝ) ≤ y e ∧ y e ≤ (SideTab.bx i).hi e)
    (hcell : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) → 0 ≤ (SideTab.gg i).ev z →
      row ((SideTab.X (SideTab.bx i) 0).ev z) ((SideTab.X (SideTab.bx i) 1).ev z)
        ((SideTab.X (SideTab.bx i) 2).ev z) ((SideTab.U (SideTab.bx i) 0).ev z)
        ((SideTab.U (SideTab.bx i) 1).ev z) ((SideTab.U (SideTab.bx i) 2).ev z) ≤
          (CutTab.L t000 : ℝ))
    (hg : 0 ≤ (SideTab.gg i).ev (zz (SideTab.bx i) y)) :
    row (bQ 0 0 + 2 * ubar 0 * wQ 0 0 * y 0) (bQ 0 0 + 2 * ubar 0 * wQ 0 0 * y 1)
      (bQ 0 0 + 2 * ubar 0 * wQ 0 0 * y 2) (ubar 0 * (y 0 + y 1 - y 2))
      (ubar 0 * (y 0 + y 2 - y 1)) (ubar 0 * (y 1 + y 2 - y 0)) ≤ (CutTab.L t000 : ℝ) := by
  have hB := hbox i
  have h := hcell (zz (SideTab.bx i) y) (fun e => by
    have hp : (0 : ℝ) < ((SideTab.bx i).hi e : ℝ) - (SideTab.bx i).lo e := by
      have : ((SideTab.bx i).lo e : ℝ) < (SideTab.bx i).hi e := by exact_mod_cast hB e
      linarith
    exact ⟨div_nonneg (by linarith [(hy e).1]) hp.le,
      div_le_one_of_le₀ (by linarith [(hy e).2]) hp.le⟩) hg
  simp only [ev_X hB, SideTab.U, ev_aff hB] at h
  have e0 : ((0 : ℚ) : ℝ) + ((ubar 0 * SideTab.sg 0 0 : ℚ) : ℝ) * y 0 +
      ((ubar 0 * SideTab.sg 0 1 : ℚ) : ℝ) * y 1 + ((ubar 0 * SideTab.sg 0 2 : ℚ) : ℝ) * y 2 =
      ubar 0 * (y 0 + y 1 - y 2) := by simp [SideTab.sg]; ring
  have e1 : ((0 : ℚ) : ℝ) + ((ubar 0 * SideTab.sg 1 0 : ℚ) : ℝ) * y 0 +
      ((ubar 0 * SideTab.sg 1 1 : ℚ) : ℝ) * y 1 + ((ubar 0 * SideTab.sg 1 2 : ℚ) : ℝ) * y 2 =
      ubar 0 * (y 0 + y 2 - y 1) := by simp [SideTab.sg]; ring
  have e2 : ((0 : ℚ) : ℝ) + ((ubar 0 * SideTab.sg 2 0 : ℚ) : ℝ) * y 0 +
      ((ubar 0 * SideTab.sg 2 1 : ℚ) : ℝ) * y 1 + ((ubar 0 * SideTab.sg 2 2 : ℚ) : ℝ) * y 2 =
      ubar 0 * (y 1 + y 2 - y 0) := by simp [SideTab.sg]; ring
  rwa [e0, e1, e2] at h

/-- The value of the row at the caps of the marks `a`, `b`, `c`. -/
noncomputable def tight (a b c : ℝ) : ℝ :=
  row (bQ 0 0 + wQ 0 0 * a + wQ 0 0 * b) (bQ 0 0 + wQ 0 0 * a + wQ 0 0 * c)
    (bQ 0 0 + wQ 0 0 * b + wQ 0 0 * c) a b c

/-- Ordered marks: the four boxes cover them. -/
theorem tight_le_sorted {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (ubar 0 : ℚ)) (hs : a + b + c ≤ 1) : tight a b c ≤ (CutTab.L t000 : ℝ) := by
  have hu := ubar_pos
  set h : ℝ := ((ubar 0 : ℚ) : ℝ) with hh
  set y : Fin 3 → ℝ := ![(a + b) / (2 * h), (a + c) / (2 * h), (b + c) / (2 * h)] with hy
  have y0 : 2 * h * y 0 = a + b := by simp [hy]; field_simp
  have y1 : 2 * h * y 1 = a + c := by simp [hy]; field_simp
  have y2 : 2 * h * y 2 = b + c := by simp [hy]; field_simp
  have u0 : h * (y 0 + y 1 - y 2) = a := by linarith
  have u1 : h * (y 0 + y 2 - y 1) = b := by linarith
  have u2 : h * (y 1 + y 2 - y 0) = c := by linarith
  have key : tight a b c = row (bQ 0 0 + 2 * ubar 0 * wQ 0 0 * y 0)
      (bQ 0 0 + 2 * ubar 0 * wQ 0 0 * y 1) (bQ 0 0 + 2 * ubar 0 * wQ 0 0 * y 2)
      (ubar 0 * (y 0 + y 1 - y 2)) (ubar 0 * (y 0 + y 2 - y 1)) (ubar 0 * (y 1 + y 2 - y 0)) := by
    unfold tight
    rw [u0, u1, u2]
    congr 1
    · linear_combination -(wQ 0 0 : ℝ) * y0
    · linear_combination -(wQ 0 0 : ℝ) * y1
    · linear_combination -(wQ 0 0 : ℝ) * y2
  rw [key]
  have p0 : 0 ≤ y 0 := by by_contra hn; push Not at hn; nlinarith
  have p01 : y 0 ≤ y 1 := by by_contra hn; push Not at hn; nlinarith
  have p12 : y 1 ≤ y 2 := by by_contra hn; push Not at hn; nlinarith
  have p2 : y 2 ≤ 1 := by by_contra hn; push Not at hn; nlinarith
  have q0 : 0 ≤ y 0 + y 1 - y 2 := by by_contra hn; push Not at hn; nlinarith
  have q1 : 0 ≤ y 0 + y 2 - y 1 := by linarith
  have q2 : 0 ≤ y 1 + y 2 - y 0 := by linarith
  have r2 : y 1 + y 2 - y 0 ≤ 1 := by by_contra hn; push Not at hn; nlinarith
  have rs : h * y 0 + h * y 1 + h * y 2 ≤ 1 := by linarith
  rcases le_total (y 1) (1 / 2) with c1 | c1
  · refine box_le 0 y (fun e => ?_) K000_side_c0.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · change 0 ≤ (SideTab.gU (SideTab.bx 0)).ev _
      simp only [SideTab.gU, QE.ev, ev_aff (hbox 0)]
      refine mul_nonneg ?_ (mul_nonneg ?_ ?_) <;> simp [SideTab.sg] <;> linarith
  rcases le_total (y 0) (1 / 2) with c0 | c0
  · refine box_le 1 y (fun e => ?_) K000_side_c1.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · change 0 ≤ (SideTab.gV (SideTab.bx 1)).ev _
      simp only [SideTab.gV, ev_aff (hbox 1)]
      simp [SideTab.sg]; linarith
  rcases le_total (y 0) (3 / 4) with c2 | c2
  · refine box_le 2 y (fun e => ?_) K000_side_c2.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · change 0 ≤ (SideTab.gV (SideTab.bx 2)).ev _
      simp only [SideTab.gV, ev_aff (hbox 2)]
      simp [SideTab.sg]; linarith
  · refine box_le 3 y (fun e => ?_) K000_side_c3.cell ?_
    · fin_cases e <;> simp [SideTab.bx] <;> constructor <;> linarith
    · change 0 ≤ (SideTab.gS (SideTab.bx 3)).ev _
      simp only [SideTab.gS, ev_aff (hbox 3)]
      push_cast; linarith

theorem row01 (X Y Z A B D : ℝ) : row X Z Y B A D = row X Y Z A B D :=
  rowT_swap01 F27_24B_3.tab sys_F27_24B_3 (t := t000) rfl flow_sym_000_01 X Y Z A B D

theorem row12 (X Y Z A B D : ℝ) : row Y X Z A D B = row X Y Z A B D :=
  rowT_swap12 F27_24B_3.tab sys_F27_24B_3 (t := t000) rfl flow_sym_000_12 X Y Z A B D

theorem tight01 (a b c : ℝ) : tight b a c = tight a b c := by
  unfold tight
  rw [← row01]; congr 1; ring

theorem tight12 (a b c : ℝ) : tight a c b = tight a b c := by
  unfold tight
  rw [← row12]; congr 1; ring

theorem tight_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : a ≤ (ubar 0 : ℚ))
    (hb' : b ≤ (ubar 0 : ℚ)) (hc' : c ≤ (ubar 0 : ℚ)) (hs : a + b + c ≤ 1) :
    tight a b c ≤ (CutTab.L t000 : ℝ) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact tight_le_sorted ha h1 h2 hc' hs
  · exact tight_le_sorted ha h1 h2 hc' hs
  · rw [← tight12]; exact tight_le_sorted ha h3 h2 hb' (by linarith)
  · rw [← tight12, ← tight01]; exact tight_le_sorted hc h3 h1 hb' (by linarith)
  · rw [← tight01]; exact tight_le_sorted hb h1 h3 hc' (by linarith)
  · rw [← tight01, ← tight12]; exact tight_le_sorted hb h2 h3 ha' (by linarith)
  · rw [← tight01, ← tight12, ← tight01]; exact tight_le_sorted hc h2 h1 ha' (by linarith)
  · rw [← tight01, ← tight12, ← tight01]; exact tight_le_sorted hc h2 h1 ha' (by linarith)

/-- **The chart with every mark free and every side at its cap.** -/
theorem cut_mmm_j012 : CutOK (fun _ => (ubar 0 : ℝ)) (fun _ => (bQ 0 0 : ℝ))
    (fun _ _ => (wQ 0 0 : ℝ)) (CutTab.L t000 : ℝ) row ![none, none, none] {0, 1, 2} := by
  intro x u hu _ _ _ hJx hs _ _
  have x0 := hJx 0 (by decide)
  have x1 := hJx 1 (by decide)
  have x2 := hJx 2 (by decide)
  simp only [capS, ends, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at x0 x1 x2
  rw [x0, x1, x2]
  exact tight_le (hu 0).1 (hu 1).1 (hu 2).1 (hu 0).2 (hu 1).2 (hu 2).2 hs

end D4Packing.CasePairs.T2b.Cut.F27_24B_3.Side
