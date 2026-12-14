/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanExteriorClosure
public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris
public import MathlibExt.Probability.Percolation.Exploration
public import MathlibExt.Probability.Percolation.RSW.Strip
public import MathlibExt.Probability.Percolation.TwoDimensional.PlanarCrossingDuality
public import MathlibExt.Probability.Percolation.Universality.BXPAllAspect
public import MathlibExt.Probability.Percolation.Universality.CrossingReflection
public import MathlibExt.Probability.Percolation.Universality.CrossingSeparation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rectangular Planar Crossing Duality and Finite-Cylinder RSW Gluing on `ℤ²`

Generalizes the core dart-path and winding-number duality lemmas of
`MathlibExt.Probability.Percolation.TwoDimensional.PlanarCrossingDuality` from `[0, n + 1] × [0, n]`
to arbitrary rectangles `[0, m + 1] × [0, n]`, and establishes finite-cylinder Harris–FKG strip
gluing (`halfMeasure_strip_glue`) and square/segment crossing lower bounds for critical bond
percolation `halfMeasure` without requiring a global `PositivelyAssociated` instance.

## Main results

* `StatMech.RSW.PlanarDualityRect.exists_dartPath_bottom_to_top_rect`: directed Euler dart path
  from `[0, m] × {-1}` to `[0, m] × {n}` for any two-coloring of `[0, m + 1] × [0, n]` that is
  `true` on the left side and `false` on the right side.
* `StatMech.RSW.PlanarDualityRect.not_dualVerticalCrossing_of_horizontalCrossing_rect`: a primal
  horizontal crossing of `[0, m + 1] × [0, n]` and a face-open dual vertical crossing of
  `[0, m] × [-1, n]` are mutually exclusive.
* `StatMech.RSW.PlanarDualityRect.halfMeasure_strip_glue`: finite-cylinder Harris gluing
  `ℙ_{1/2}(H[a, m']) · ℙ_{1/2}(V[m, m']) · ℙ_{1/2}(H[m, b]) ≤ ℙ_{1/2}(H[a, b])`.
* `StatMech.RSW.PlanarDualityRect.halfMeasure_horizontalCrossing_square_ge_half`,
  `halfMeasure_verticalCrossing_square_ge_half`, and `halfMeasure_horizontalCrossing_segment_ge`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Finset SimpleGraph
open scoped ENNReal NNReal BigOperators

namespace StatMech.RSW.PlanarDualityRect

open StatMech StatMech.Lattice StatMech.Percolation StatMech.Universality
open StatMech.RSW.Box StatMech.RSW.Strip StatMech.TwoDim

/-! ## Section 1: Rectangular Euler dart path -/

/-- Dual-face box `[0, m] × [-1, n]` as a `Finset (Site 2)`. -/
def dualBoxFinsetRect (m n : ℕ) : Finset (Site 2) :=
  ((Finset.Icc (0 : ℤ) (m : ℤ)) ×ˢ (Finset.Icc (-1 : ℤ) (n : ℤ))).image
    (fun p => ![p.1, p.2])

lemma mem_dualBoxFinsetRect {m n : ℕ} {f : Site 2} :
    f ∈ dualBoxFinsetRect m n ↔ 0 ≤ f 0 ∧ f 0 ≤ m ∧ -1 ≤ f 1 ∧ f 1 ≤ n := by
  unfold dualBoxFinsetRect
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hab.1.1, hab.1.2, hab.2.1, hab.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(f 0, f 1), ?_, (site2_eta f).symm⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Directed dart adjacency on `[0, m] × [-1, n]` keeping `true` vertices of `c` on the left and
`false` vertices on the right. -/
def dartAdjRect (c : Site 2 → Bool) (m n : ℕ) (f g : Site 2) : Prop :=
  f ∈ dualBoxFinsetRect m n ∧ g ∈ dualBoxFinsetRect m n ∧
    ((g = ![f 0, f 1 + 1] ∧ c ![f 0, f 1 + 1] = true ∧ c ![f 0 + 1, f 1 + 1] = false) ∨
     (g = ![f 0, f 1 - 1] ∧ c ![f 0 + 1, f 1] = true ∧ c ![f 0, f 1] = false) ∨
     (g = ![f 0 + 1, f 1] ∧ 0 ≤ f 1 ∧ f 1 < n ∧
        c ![f 0 + 1, f 1 + 1] = true ∧ c ![f 0 + 1, f 1] = false) ∨
     (g = ![f 0 - 1, f 1] ∧ 0 ≤ f 1 ∧ f 1 < n ∧
        c ![f 0, f 1] = true ∧ c ![f 0, f 1 + 1] = false))

lemma dartAdjRect_latAdj {c : Site 2 → Bool} {m n : ℕ} {f g : Site 2}
    (h : dartAdjRect c m n f g) : (hypercubicLattice 2).Adj f g := by
  rcases h with ⟨_, _, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩⟩ <;>
    (rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp)

private lemma four_bool_balance_rect (c00 c10 c11 c01 : Bool) :
    ((if c01 = true ∧ c11 = false then (1 : ℤ) else 0) +
      (if c10 = true ∧ c00 = false then 1 else 0) +
      (if c11 = true ∧ c10 = false then 1 else 0) +
      (if c00 = true ∧ c01 = false then 1 else 0)) -
    ((if c00 = true ∧ c10 = false then (1 : ℤ) else 0) +
      (if c11 = true ∧ c01 = false then 1 else 0) +
      (if c01 = true ∧ c00 = false then 1 else 0) +
      (if c10 = true ∧ c11 = false then 1 else 0)) = 0 := by
  cases c00 <;> cases c10 <;> cases c11 <;> cases c01 <;> decide

private lemma bool_diff_balance_rect (a b : Bool) :
    (if a = true ∧ b = false then (1 : ℤ) else 0) -
      (if b = true ∧ a = false then (1 : ℤ) else 0) =
    (if a = true then (1 : ℤ) else 0) - (if b = true then (1 : ℤ) else 0) := by
  cases a <;> cases b <;> decide

private noncomputable def outDegZRect (c : Site 2 → Bool) (m n : ℕ) (f : Site 2) : ℤ := by
  classical
  exact (((dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n f g)).card : ℤ)

private noncomputable def inDegZRect (c : Site 2 → Bool) (m n : ℕ) (f : Site 2) : ℤ := by
  classical
  exact (((dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n g f)).card : ℤ)

private lemma deg_balance_interior_rect (c : Site 2 → Bool) (m n : ℕ)
    (hL : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![0, y] = true)
    (hR : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![(m : ℤ) + 1, y] = false)
    {f : Site 2} (hf : f ∈ dualBoxFinsetRect m n) (hbot : 0 ≤ f 1) (htop : f 1 < n) :
    outDegZRect c m n f - inDegZRect c m n f = 0 := by
  classical
  have hfm := mem_dualBoxFinsetRect.mp hf
  set a : ℤ := f 0
  set b : ℤ := f 1
  have hf_eq : f = ![a, b] := site2_eta f
  let fN : Site 2 := ![a, b + 1]
  let fS : Site 2 := ![a, b - 1]
  let fE : Site 2 := ![a + 1, b]
  let fW : Site 2 := ![a - 1, b]
  have hNE : fN ≠ fE := fun h => by have := congrFun h 0; simp [fN, fE] at this
  have hNS : fN ≠ fS := fun h => by have := congrFun h 1; simp [fN, fS] at this; omega
  have hNW : fN ≠ fW := fun h => by have := congrFun h 0; simp [fN, fW] at this; omega
  have hES : fE ≠ fS := fun h => by have := congrFun h 0; simp [fE, fS] at this
  have hEW : fE ≠ fW := fun h => by have := congrFun h 0; simp [fE, fW] at this; omega
  have hSW : fS ≠ fW := fun h => by have := congrFun h 0; simp [fS, fW] at this; omega
  have hN_in : fN ∈ dualBoxFinsetRect m n := by rw [mem_dualBoxFinsetRect]; simp [fN]; omega
  have hS_in : fS ∈ dualBoxFinsetRect m n := by rw [mem_dualBoxFinsetRect]; simp [fS]; omega
  have hout_sub : (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n f g) ⊆
      {fN, fS, fE, fW} := by
    intro g hg
    rw [Finset.mem_filter] at hg
    rcases hg.2.2.2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩ <;>
      simp [fN, fS, fE, fW, a, b]
  have hin_sub : (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n g f) ⊆
      {fN, fS, fE, fW} := by
    intro g hg
    rw [Finset.mem_filter] at hg
    set gx : ℤ := g 0
    set gy : ℤ := g 1
    have hg_eq : g = ![gx, gy] := site2_eta g
    rcases hg.2.2.2 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _⟩
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fS := by rw [hg_eq]; ext i; fin_cases i <;> simp [fS] <;> omega
      simp [this]
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fN := by rw [hg_eq]; ext i; fin_cases i <;> simp [fN] <;> omega
      simp [this]
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fW := by rw [hg_eq]; ext i; fin_cases i <;> simp [fW] <;> omega
      simp [this]
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fE := by rw [hg_eq]; ext i; fin_cases i <;> simp [fE] <;> omega
      simp [this]
  have hcard_eq : ∀ S : Finset (Site 2), S ⊆ {fN, fS, fE, fW} →
      (S.card : ℤ) = (if fN ∈ S then 1 else 0) + (if fS ∈ S then 1 else 0) +
        (if fE ∈ S then 1 else 0) + (if fW ∈ S then 1 else 0) := by
    intro S hS
    have h1 : S = ({fN, fS, fE, fW} : Finset (Site 2)).filter (· ∈ S) := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => ⟨hS hx, hx⟩, fun hx => hx.2⟩
    conv_lhs => rw [h1]
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_insert (by simp [hNS, hNE, hNW]),
      Finset.sum_insert (by simp [hES.symm, hSW]),
      Finset.sum_insert (by simp [hEW]), Finset.sum_singleton]
    ring
  unfold outDegZRect inDegZRect
  rw [hcard_eq _ hout_sub, hcard_eq _ hin_sub]
  have houtN : (fN ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n f g)) ↔
      (c ![a, b + 1] = true ∧ c ![a + 1, b + 1] = false) := by
    simp only [Finset.mem_filter, hN_in, true_and, dartAdjRect, hf]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · exact ⟨h1, h2⟩
      · exact absurd h hNS
      · exact absurd h hNE
      · exact absurd h hNW
    · exact fun h => Or.inl ⟨rfl, h.1, h.2⟩
  have houtS : (fS ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n f g)) ↔
      (c ![a + 1, b] = true ∧ c ![a, b] = false) := by
    simp only [Finset.mem_filter, hS_in, true_and, dartAdjRect, hf]
    constructor
    · rintro (⟨h, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · exact absurd h hNS.symm
      · exact ⟨h1, h2⟩
      · exact absurd h hES.symm
      · exact absurd h hSW
    · exact fun h => Or.inr (Or.inl ⟨rfl, h.1, h.2⟩)
  have houtE : (fE ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n f g)) ↔
      (c ![a + 1, b + 1] = true ∧ c ![a + 1, b] = false) := by
    simp only [Finset.mem_filter, dartAdjRect, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, _, h1, h2⟩ | ⟨h, _, _, _, _⟩⟩
      · exact absurd h hNE.symm
      · exact absurd h hES
      · exact ⟨h1, h2⟩
      · exact absurd h hEW
    · rintro ⟨h1, h2⟩
      have ha_lt : a < m := by
        by_contra hge
        have ha_eq : a = m := by omega
        have hfalse := hR (b + 1) (by omega) (by omega)
        rw [ha_eq] at h1
        exact Bool.noConfusion (h1.symm.trans hfalse)
      have hEin : fE ∈ dualBoxFinsetRect m n := by rw [mem_dualBoxFinsetRect]; simp [fE]; omega
      exact ⟨hEin, Or.inr (Or.inr (Or.inl ⟨rfl, hbot, htop, h1, h2⟩))⟩
  have houtW : (fW ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n f g)) ↔
      (c ![a, b] = true ∧ c ![a, b + 1] = false) := by
    simp only [Finset.mem_filter, dartAdjRect, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, _, _, h1, h2⟩⟩
      · exact absurd h hNW.symm
      · exact absurd h hSW.symm
      · exact absurd h hEW.symm
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have ha_pos : 0 < a := by
        by_contra hle
        have ha_eq : a = 0 := by omega
        have htrue := hL (b + 1) (by omega) (by omega)
        rw [ha_eq] at h2
        exact Bool.noConfusion (h2.symm.trans htrue)
      have hWin : fW ∈ dualBoxFinsetRect m n := by rw [mem_dualBoxFinsetRect]; simp [fW]; omega
      exact ⟨hWin, Or.inr (Or.inr (Or.inr ⟨rfl, hbot, htop, h1, h2⟩))⟩
  have hinS : (fS ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n g f)) ↔
      (c ![a, b] = true ∧ c ![a + 1, b] = false) := by
    simp only [Finset.mem_filter, hS_in, true_and, dartAdjRect, hf]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · simpa [fS] using And.intro h1 h2
      · exfalso; have := congrFun h 1; simp [fS] at this; omega
      · exfalso; have := congrFun h 0; simp [fS] at this; omega
      · exfalso; have := congrFun h 0; simp [fS] at this; omega
    · rintro ⟨h1, h2⟩
      refine Or.inl ⟨?_, by simpa [fS] using h1, by simpa [fS] using h2⟩
      rw [hf_eq]; ext i; fin_cases i <;> simp [fS]
  have hinN : (fN ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n g f)) ↔
      (c ![a + 1, b + 1] = true ∧ c ![a, b + 1] = false) := by
    simp only [Finset.mem_filter, hN_in, true_and, dartAdjRect, hf]
    constructor
    · rintro (⟨h, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · exfalso; have := congrFun h 1; simp [fN] at this; omega
      · simpa [fN] using And.intro h1 h2
      · exfalso; have := congrFun h 0; simp [fN] at this; omega
      · exfalso; have := congrFun h 0; simp [fN] at this; omega
    · rintro ⟨h1, h2⟩
      refine Or.inr (Or.inl ⟨?_, by simpa [fN] using h1, by simpa [fN] using h2⟩)
      rw [hf_eq]; ext i; fin_cases i <;> simp [fN]
  have hinW : (fW ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n g f)) ↔
      (c ![a, b + 1] = true ∧ c ![a, b] = false) := by
    simp only [Finset.mem_filter, dartAdjRect, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, _, h1, h2⟩ | ⟨h, _, _, _, _⟩⟩
      · exfalso; have := congrFun h 0; simp [fW] at this; omega
      · exfalso; have := congrFun h 0; simp [fW] at this; omega
      · simpa [fW] using And.intro h1 h2
      · exfalso; have := congrFun h 0; simp [fW] at this; omega
    · rintro ⟨h1, h2⟩
      have ha_pos : 0 < a := by
        by_contra hle
        have ha_eq : a = 0 := by omega
        have htrue := hL b (by omega) (by omega)
        rw [ha_eq] at h2
        exact Bool.noConfusion (h2.symm.trans htrue)
      have hWin : fW ∈ dualBoxFinsetRect m n := by rw [mem_dualBoxFinsetRect]; simp [fW]; omega
      refine ⟨hWin, Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩))⟩
      · rw [hf_eq]; ext i; fin_cases i <;> simp [fW]
      · simpa [fW] using hbot
      · simpa [fW] using htop
      · simpa [fW] using h1
      · simpa [fW] using h2
  have hinE : (fE ∈ (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n g f)) ↔
      (c ![a + 1, b] = true ∧ c ![a + 1, b + 1] = false) := by
    simp only [Finset.mem_filter, dartAdjRect, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, _, _, h1, h2⟩⟩
      · exfalso; have := congrFun h 0; simp [fE] at this; omega
      · exfalso; have := congrFun h 0; simp [fE] at this; omega
      · exfalso; have := congrFun h 0; simp [fE] at this; omega
      · simpa [fE] using And.intro h1 h2
    · rintro ⟨h1, h2⟩
      have ha_lt : a < m := by
        by_contra hge
        have ha_eq : a = m := by omega
        have hfalse := hR b (by omega) (by omega)
        rw [ha_eq] at h1
        exact Bool.noConfusion (h1.symm.trans hfalse)
      have hEin : fE ∈ dualBoxFinsetRect m n := by rw [mem_dualBoxFinsetRect]; simp [fE]; omega
      refine ⟨hEin, Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩))⟩
      · rw [hf_eq]; ext i; fin_cases i <;> simp [fE]
      · simpa [fE] using hbot
      · simpa [fE] using htop
      · simpa [fE] using h1
      · simpa [fE] using h2
  simp only [houtN, houtS, houtE, houtW, hinN, hinS, hinE, hinW]
  have hbal := four_bool_balance_rect
    (c ![a, b]) (c ![a + 1, b]) (c ![a + 1, b + 1]) (c ![a, b + 1])
  linarith

private lemma deg_balance_bot_rect (c : Site 2 → Bool) (m n : ℕ) (a : ℤ)
    (ha0 : 0 ≤ a) (ham : a ≤ m) :
    outDegZRect c m n ![a, -1] - inDegZRect c m n ![a, -1] =
    (if c ![a, 0] = true then (1 : ℤ) else 0) - (if c ![a + 1, 0] = true then 1 else 0) := by
  classical
  have hf : (![a, -1] : Site 2) ∈ dualBoxFinsetRect m n := by
    rw [mem_dualBoxFinsetRect]; simp; omega
  have hfN : (![a, 0] : Site 2) ∈ dualBoxFinsetRect m n := by
    rw [mem_dualBoxFinsetRect]; simp; omega
  have hout_eq : (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n ![a, -1] g) =
      if c ![a, 0] = true ∧ c ![a + 1, 0] = false then {![a, 0]} else ∅ := by
    ext g
    simp only [Finset.mem_filter, dartAdjRect, hf, true_and, and_self_left]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hg, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hy, _, _, _⟩ | ⟨_, hy, _, _, _⟩⟩
        · simp
        · rw [mem_dualBoxFinsetRect] at hg; simp at hg
        · simp at hy
        · simp at hy
      · rintro rfl
        exact ⟨hfN, Or.inl ⟨by simp, by simpa using h.1, by simpa using h.2⟩⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hg, ⟨rfl, h1, h2⟩ | ⟨rfl, _, _⟩ | ⟨_, hy, _, _, _⟩ | ⟨_, hy, _, _, _⟩⟩
      · exact h ⟨by simpa using h1, by simpa using h2⟩
      · rw [mem_dualBoxFinsetRect] at hg; simp at hg
      · simp at hy
      · simp at hy
  have hin_eq : (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n g ![a, -1]) =
      if c ![a + 1, 0] = true ∧ c ![a, 0] = false then {![a, 0]} else ∅ := by
    ext g
    simp only [Finset.mem_filter, dartAdjRect, hf, true_and, and_self_left]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hg, ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, hy, _, _, _⟩ | ⟨h1, hy, _, _, _⟩⟩
        · have := congrFun h1 1; rw [mem_dualBoxFinsetRect] at hg; simp at this hg; omega
        · have hx := congrFun h1 0; have hy := congrFun h1 1; simp at hx hy
          set gx := g 0; set gy := g 1
          rw [site2_eta g]; ext i; fin_cases i <;> simp <;> omega
        · have := congrFun h1 1; simp at this hy; omega
        · have := congrFun h1 1; simp at this hy; omega
      · rintro rfl
        exact ⟨hfN, Or.inr (Or.inl ⟨by simp, by simpa using h.1, by simpa using h.2⟩)⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hg, ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, hy, _, _, _⟩ | ⟨h1, hy, _, _, _⟩⟩
      · have := congrFun h1 1; rw [mem_dualBoxFinsetRect] at hg; simp at this hg; omega
      · have hx := congrFun h1 0; have hy := congrFun h1 1; simp at hx hy
        have hg0 : g 0 = a := hx.symm
        have hg1 : g 1 = 0 := by omega
        rw [hg0, hg1] at h2 h3
        exact h ⟨h2, h3⟩
      · have := congrFun h1 1; simp at this hy; omega
      · have := congrFun h1 1; simp at this hy; omega
  unfold outDegZRect inDegZRect
  rw [hout_eq, hin_eq]
  have h1 : (((if c ![a, 0] = true ∧ c ![a + 1, 0] = false then ({![a, 0]} : Finset (Site 2))
      else ∅).card : ℤ)) = if c ![a, 0] = true ∧ c ![a + 1, 0] = false then 1 else 0 := by
    split_ifs <;> simp
  have h2 : (((if c ![a + 1, 0] = true ∧ c ![a, 0] = false then ({![a, 0]} : Finset (Site 2))
      else ∅).card : ℤ)) = if c ![a + 1, 0] = true ∧ c ![a, 0] = false then 1 else 0 := by
    split_ifs <;> simp
  rw [h1, h2]
  exact bool_diff_balance_rect (c ![a, 0]) (c ![a + 1, 0])

/-- **Rectangular Euler dart path:** for any two-coloring `c` of `[0, m + 1] × [0, n]` that is
`true` on `{0} × [0, n]` and `false` on `{m + 1} × [0, n]`, there is a `dartAdjRect c m n` path
from `[0, m] × {-1}` to `[0, m] × {n}`. -/
theorem exists_dartPath_bottom_to_top_rect (c : Site 2 → Bool) (m n : ℕ)
    (hL : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![0, y] = true)
    (hR : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![(m : ℤ) + 1, y] = false) :
    ∃ a₀ a₁ : ℤ, 0 ≤ a₀ ∧ a₀ ≤ m ∧ 0 ≤ a₁ ∧ a₁ ≤ m ∧
      Relation.ReflTransGen (dartAdjRect c m n) ![a₀, -1] ![a₁, n] := by
  classical
  let R : Finset (Site 2) := (dualBoxFinsetRect m n).filter (fun g =>
    ∃ a₀ : ℤ, 0 ≤ a₀ ∧ a₀ ≤ m ∧ Relation.ReflTransGen (dartAdjRect c m n) ![a₀, -1] g)
  by_contra hno
  push Not at hno
  have hR_closed : ∀ f ∈ R, ∀ g ∈ dualBoxFinsetRect m n, dartAdjRect c m n f g → g ∈ R := by
    intro f hf g hg hfg
    rw [Finset.mem_filter] at hf ⊢
    obtain ⟨a₀, ha0, ham, hpath⟩ := hf.2
    exact ⟨hg, a₀, ha0, ham, hpath.tail hfg⟩
  have hsum_le_zero : ∑ f ∈ R, (outDegZRect c m n f - inDegZRect c m n f) ≤ 0 := by
    have hout_eq :
        ∑ f ∈ R, outDegZRect c m n f =
        ∑ f ∈ R, ∑ g ∈ R, if dartAdjRect c m n f g then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun f hf => ?_
      unfold outDegZRect
      have hfilt : (dualBoxFinsetRect m n).filter (fun g => dartAdjRect c m n f g) =
          R.filter (fun g => dartAdjRect c m n f g) := by
        ext g
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hg, hfg⟩ => ⟨hR_closed f hf g hg hfg, hfg⟩,
          fun ⟨hg, hfg⟩ => ⟨(Finset.mem_filter.mp hg).1, hfg⟩⟩
      rw [hfilt, Finset.card_filter]
      push_cast
      rfl
    have hin_ge :
        ∑ f ∈ R, ∑ g ∈ R, (if dartAdjRect c m n g f then (1 : ℤ) else 0) ≤
        ∑ f ∈ R, inDegZRect c m n f := by
      refine Finset.sum_le_sum fun f _ => ?_
      unfold inDegZRect
      rw [Finset.card_filter]
      push_cast
      have hsub : R ⊆ dualBoxFinsetRect m n := Finset.filter_subset _ _
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
    have hcomm :
        ∑ f ∈ R, ∑ g ∈ R, (if dartAdjRect c m n f g then (1 : ℤ) else 0) =
        ∑ f ∈ R, ∑ g ∈ R, (if dartAdjRect c m n g f then (1 : ℤ) else 0) :=
      Finset.sum_comm
    rw [Finset.sum_sub_distrib, hout_eq, hcomm]
    linarith
  let Vbot : Finset (Site 2) := (Finset.range (m + 1)).image (fun i : ℕ => ![(i : ℤ), -1])
  have hVbot_sub : Vbot ⊆ R := by
    intro f hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter]
    refine ⟨by rw [mem_dualBoxFinsetRect]; simp; omega, (i : ℤ), by omega, by omega,
      Relation.ReflTransGen.refl⟩
  have hR_no_top : ∀ f ∈ R, f 1 < n := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hfm := mem_dualBoxFinsetRect.mp hf.1
    by_contra hge
    have hf1 : f 1 = n := by omega
    obtain ⟨a₀, ha0, ham, hpath⟩ := hf.2
    set a₁ : ℤ := f 0
    have hf_eq : f = ![a₁, (n : ℤ)] := by rw [site2_eta f, hf1]
    rw [hf_eq] at hpath
    exact hno a₀ a₁ ha0 ham hfm.1 hfm.2.1 hpath
  have hint_zero : ∀ f ∈ R \ Vbot, outDegZRect c m n f - inDegZRect c m n f = 0 := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    have hfin : f ∈ dualBoxFinsetRect m n := (Finset.mem_filter.mp hf.1).1
    have hfm := mem_dualBoxFinsetRect.mp hfin
    have hf_not_bot : f 1 ≠ -1 := by
      intro hneg
      apply hf.2
      rw [Finset.mem_image]
      set fx := f 0
      refine ⟨fx.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · rw [site2_eta f, hneg]; ext i; fin_cases i <;> simp; omega
    exact deg_balance_interior_rect c m n hL hR hfin (by omega) (hR_no_top f hf.1)
  have hbot_sum : ∑ f ∈ Vbot, (outDegZRect c m n f - inDegZRect c m n f) = 1 := by
    have hinj : Set.InjOn (fun i : ℕ => (![(i : ℤ), -1] : Site 2)) (Finset.range (m + 1)) := by
      intro i _ j _ hij
      have := congrFun hij 0
      simpa only [Matrix.cons_val_zero, Nat.cast_inj] using this
    rw [Finset.sum_image hinj]
    have hrew :
        ∑ i ∈ Finset.range (m + 1),
          (outDegZRect c m n ![(i : ℤ), -1] - inDegZRect c m n ![(i : ℤ), -1]) =
        ∑ i ∈ Finset.range (m + 1),
          ((if c ![(i : ℤ), 0] = true then (1 : ℤ) else 0) -
           (if c ![((i + 1 : ℕ) : ℤ), 0] = true then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simpa [Nat.cast_add, Nat.cast_one] using
        deg_balance_bot_rect c m n (i : ℤ) (by omega) (by omega)
    rw [hrew, Finset.sum_range_sub' (fun i : ℕ => if c ![(i : ℤ), 0] = true then (1 : ℤ) else 0)]
    have h0 : c ![(0 : ℤ), 0] = true := hL 0 le_rfl (by omega)
    have hm1 : c ![(m : ℤ) + 1, 0] = false := hR 0 le_rfl (by omega)
    simp [h0, hm1]
  have hsplit : ∑ f ∈ R, (outDegZRect c m n f - inDegZRect c m n f) = 1 := by
    rw [← Finset.sum_sdiff hVbot_sub, Finset.sum_eq_zero hint_zero, zero_add, hbot_sum]
  omega

/-! ## Section 2: Rectangular crossing exclusivity via `windWalk` -/

/-- **Rectangular planar crossing exclusivity:** an open primal horizontal crossing of
`[0, m + 1] × [0, n]` and a face-open dual vertical crossing of `[0, m] × [-1, n]` cannot
coexist. -/
theorem not_dualVerticalCrossing_of_horizontalCrossing_rect
    (ω : ConfigSpace (Sym2 (Site 2))) (m n : ℕ)
    (hH : HorizontalCrossing ω 0 ((m : ℤ) + 1) 0 (n : ℤ))
    (hV : VerticalCrossing (fci_faceDualConfig ω) 0 (m : ℤ) (-1) (n : ℤ)) :
    False := by
  classical
  obtain ⟨u, v, ⟨p⟩⟩ := hH
  obtain ⟨f₀, f₁, ⟨D⟩⟩ := hV
  let homP : openSubgraphInduce 2 ω (rect 0 ((m : ℤ) + 1) 0 (n : ℤ)) →g
      hypercubicLattice 2 := ⟨Subtype.val, fun h => h.1⟩
  let homD : openSubgraphInduce 2 (fci_faceDualConfig ω) (rect 0 (m : ℤ) (-1) (n : ℤ)) →g
      hypercubicLattice 2 := ⟨Subtype.val, fun h => h.1⟩
  let pL : (hypercubicLattice 2).Walk u.1 v.1 := p.map homP
  let DL : (hypercubicLattice 2).Walk f₀.1 f₁.1 := D.map homD
  have hu0 : u.1 0 = 0 := u.2.2
  have hu_rect := u.2.1; rw [mem_rect] at hu_rect
  have hv0 : v.1 0 = (m : ℤ) + 1 := v.2.2
  have hv_rect := v.2.1; rw [mem_rect] at hv_rect
  set uy : ℤ := u.1 1
  set vy : ℤ := v.1 1
  have hu_eta : u.1 = ![0, uy] := by rw [site2_eta u.1, hu0]
  have hv_eta : v.1 = ![(m : ℤ) + 1, vy] := by rw [site2_eta v.1, hv0]
  let Q1 := horizWalk ((m : ℤ) + 1) ((m : ℤ) + 2) vy
  let Q2 := vertWalk ((m : ℤ) + 2) vy (-2)
  let Q3 := horizWalk ((m : ℤ) + 2) (-1) (-2)
  let Q4 := vertWalk (-1) (-2) uy
  let Q5 := horizWalk (-1) 0 uy
  let Q : (hypercubicLattice 2).Walk v.1 u.1 :=
    (((Q1.append Q2).append Q3).append (Q4.append Q5)).copy hv_eta.symm hu_eta.symm
  let C : (hypercubicLattice 2).Walk u.1 u.1 := pL.append Q
  have hpL_open : ∀ e ∈ pL.edges, ω e = true := by
    intro e he
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.inductionOn with
    | _ x y => exact (p.adj_of_mem_edges he').2
  have hpL_rect : ∀ w ∈ pL.support, w ∈ rect 0 ((m : ℤ) + 1) 0 (n : ℤ) := by
    intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    exact x.2
  have hDL_rect : ∀ a b : Site 2, s(a, b) ∈ DL.edges →
      a ∈ rect 0 (m : ℤ) (-1) (n : ℤ) ∧
      b ∈ rect 0 (m : ℤ) (-1) (n : ℤ) ∧
      (hypercubicLattice 2).Adj a b ∧ ω (sharedPrimalEdge a b) = false := by
    intro a b hab
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hab
    rcases hab with ⟨e', he', heq⟩
    induction e' using Sym2.inductionOn with
    | _ x y =>
      have hadj := D.adj_of_mem_edges he'
      rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph, fci_faceOpenDual_adj] at hadj
      change s(x.1, y.1) = s(a, b) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x.2, y.2, hadj.1, hadj.2⟩
      · exact ⟨y.2, x.2, hadj.1.symm, by rw [← sharedPrimalEdge_comm_of_adj hadj.1]; exact hadj.2⟩
  have havoid : ∀ {a b : Site 2}, s(a, b) ∈ DL.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab hmem
    obtain ⟨ha, hb, _, hclosed⟩ := hDL_rect a b hab
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hp | hq
    · exact Bool.noConfusion (hclosed.symm.trans (hpL_open _ hp))
    · have hsh_bounds : ∃ p₁ p₂ : Site 2, sharedPrimalEdge a b = s(p₁, p₂) ∧
          0 ≤ p₁ 0 ∧ p₁ 0 ≤ (m : ℤ) + 1 ∧ -1 ≤ p₁ 1 ∧ p₁ 1 ≤ (n : ℤ) + 1 ∧
          0 ≤ p₂ 0 ∧ p₂ 0 ≤ (m : ℤ) + 1 ∧ -1 ≤ p₂ 1 ∧ p₂ 1 ≤ (n : ℤ) + 1 := by
        rw [mem_rect] at ha hb
        unfold sharedPrimalEdge
        split_ifs
        · refine ⟨![a 0, max (a 1) (b 1)], ![a 0 + 1, max (a 1) (b 1)], rfl, ?_⟩
          simp; omega
        · refine ⟨![max (a 0) (b 0), a 1], ![max (a 0) (b 0), a 1 + 1], rfl, ?_⟩
          simp; omega
      obtain ⟨p₁, p₂, hsp, hp1⟩ := hsh_bounds
      rw [hsp] at hq
      simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩) | ⟨t, ht1, ht2, heq⟩) |
        (⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩)) <;>
        (rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrFun h1 0; have := congrFun h2 0; have := congrFun h1 1;
           have := congrFun h2 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *;
           omega))
  have hwind_eq : windWalk C f₀.1 = windWalk C f₁.1 := windWalk_eq_of_avoiding_dualWalk C DL havoid
  have hC_y_le : ∀ e ∈ C.edges, ∀ w ∈ e, w 1 ≤ (n : ℤ) := by
    intro e he w hw
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
    rcases he with hp | hq
    · have := hpL_rect w (pL.mem_support_of_mem_edges hp hw)
      rw [mem_rect] at this; exact this.2.2.2
    · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩) |
        (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩)) <;>
        (rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp <;> omega)
  have hwind_top : windWalk C f₁.1 = 0 := by
    unfold windWalk
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz; rcases hz with ⟨e, he, rfl⟩
    unfold windEdge
    split_ifs with h
    · exfalso
      rcases h with ⟨y, hy, rfl⟩
      have := hC_y_le _ he ![f₁.1 0, y] (Sym2.mem_mk_left _ _)
      have hf1 : f₁.1 1 = n := f₁.2.2
      simp at this; omega
    · rfl
  have hsupp_edge : ∀ {a b : Site 2} (t : (hypercubicLattice 2).Walk a b) (w : Site 2),
      w ∈ t.support → w = b ∨ ∃ e ∈ t.edges, w ∈ e := by
    intro a b t
    induction t with
    | nil => intro w hw; exact Or.inl (by simpa using hw)
    | @cons p' q' s' hpq rest ihr =>
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hrest
      · exact Or.inr ⟨s(w, q'), by simp, Sym2.mem_mk_left _ _⟩
      · rcases ihr w hrest with rfl | ⟨e, he, hwe⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, by simp [he], hwe⟩
  let R : ℕ := max m n + 2
  have hC_box : ∀ w ∈ C.support, w ∈ box 2 R := by
    intro w hw
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
    rcases hw with hp | hq
    · have := hpL_rect w hp; rw [mem_rect] at this
      intro i; fin_cases i
      · change (w 0).natAbs ≤ max m n + 2; omega
      · change (w 1).natAbs ≤ max m n + 2; omega
    · rcases hsupp_edge Q w (List.mem_of_mem_tail hq) with rfl | ⟨e, he, hwe⟩
      · intro i; fin_cases i
        · change (u.1 0).natAbs ≤ max m n + 2; omega
        · change (u.1 1).natAbs ≤ max m n + 2; omega
      · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
          Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at he
        rcases he with (((⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩) |
          (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩)) <;>
          (rw [Sym2.mem_iff] at hwe; rcases hwe with rfl | rfl <;>
            (intro i; fin_cases i <;> simp [R] <;> omega))
  have hf0_rect := f₀.2.1; rw [mem_rect] at hf0_rect
  have hf0_y : f₀.1 1 = -1 := f₀.2.2
  set a₀ : ℤ := f₀.1 0
  have hf0_eq : f₀.1 = ![a₀, -1] := by rw [site2_eta f₀.1, hf0_y]
  have hbelow_out : (![a₀, -((R : ℤ) + 1)] : Site 2) ∉ box 2 R := by
    intro h; have h1 : (-((R : ℤ) + 1)).natAbs ≤ R := h 1; omega
  have hwind_below : windWalk C ![a₀, -((R : ℤ) + 1)] = 0 :=
    windWalk_eq_zero_of_not_mem_box C hC_box hbelow_out
  have hwalk_low : windWalk C ![a₀, -3] = 0 := by
    rw [← hwind_below]
    symm
    refine windWalk_eq_of_avoiding_dualWalk C (vertWalk a₀ (-((R : ℤ) + 1)) (-3)) ?_
    intro x y hxy hmem
    rw [mem_vertWalk_edges_iff] at hxy
    rcases hxy with ⟨t, ht1, ht2, heq⟩
    have hsh : sharedPrimalEdge x y = s(![a₀, t + 1], ![a₀ + 1, t + 1]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_top]; rfl
      · rw [sharedPrimalEdge_comm_of_adj (latAdj_stepUp a₀ t).symm, sharedPrimalEdge_top]; rfl
    rw [hsh, SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hp | hq
    · have := hpL_rect ![a₀, t + 1] (pL.mem_support_of_mem_edges hp (Sym2.mem_mk_left _ _))
      rw [mem_rect] at this; simp at this; omega
    · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨s, hs1, hs2, heq'⟩ | ⟨s, hs1, hs2, heq'⟩) | ⟨s, hs1, hs2, heq'⟩) |
        (⟨s, hs1, hs2, heq'⟩ | ⟨s, hs1, hs2, heq'⟩)) <;>
        (rw [Sym2.eq_iff] at heq'; rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrFun h1 1; have := congrFun h2 1;
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *; omega))
  have hadj1 := windWalk_adj C (latAdj_stepUp a₀ (-3))
  have hadj2 := windWalk_adj C (latAdj_stepUp a₀ (-2))
  have hsh1 : sharedPrimalEdge ![a₀, -3] ![a₀, -3 + 1] = s(![a₀, -2], ![a₀ + 1, -2]) := by
    rw [sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
  have hsh2 : sharedPrimalEdge ![a₀, -2] ![a₀, -2 + 1] = s(![a₀, -1], ![a₀ + 1, -1]) := by
    rw [sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
  have hcnt1 : edgeCountZ2 C.edges s(![a₀, -2], ![a₀ + 1, -2]) = 1 := by
    have hnot_p : s(![a₀, -2], ![a₀ + 1, -2]) ∉ pL.edges := fun h => by
      have := hpL_rect ![a₀, -2] (pL.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _))
      rw [mem_rect] at this; simp at this
    have hnot_1 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q1.edges := by
      simp only [Q1, mem_horizWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    have hnot_2 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q2.edges := by
      simp only [Q2, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
    have hnot_4 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q4.edges := by
      simp only [Q4, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
    have hnot_5 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q5.edges := by
      simp only [Q5, mem_horizWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    have hmem_3 : s(![a₀, -2], ![a₀ + 1, -2]) ∈ Q3.edges := by
      simp only [Q3, mem_horizWalk_edges_iff]
      exact ⟨a₀, by omega, by omega, rfl⟩
    have hcnt_3 : edgeCountZ2 Q3.edges s(![a₀, -2], ![a₀ + 1, -2]) = 1 :=
      edgeCountZ2_eq_one_of_nodup_mem (horizWalk_edges_nodup _ _ _) hmem_3
    simp only [C, Q, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
      edgeCountZ2_append, edgeCountZ2_eq_zero_of_notMem hnot_p,
      edgeCountZ2_eq_zero_of_notMem hnot_1, edgeCountZ2_eq_zero_of_notMem hnot_2,
      edgeCountZ2_eq_zero_of_notMem hnot_4, edgeCountZ2_eq_zero_of_notMem hnot_5,
      hcnt_3, zero_add, add_zero]
  have hcnt2 : edgeCountZ2 C.edges s(![a₀, -1], ![a₀ + 1, -1]) = 0 := by
    refine edgeCountZ2_eq_zero_of_notMem fun hmem => ?_
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hp | hq
    · have := hpL_rect ![a₀, -1] (pL.mem_support_of_mem_edges hp (Sym2.mem_mk_left _ _))
      rw [mem_rect] at this; simp at this
    · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩) | ⟨t, ht1, ht2, heq⟩) |
        (⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩)) <;>
        (rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrFun h1 0; have := congrFun h2 0; have := congrFun h1 1;
           have := congrFun h2 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *;
           omega))
  rw [hsh1, hcnt1, hwalk_low, zero_add] at hadj1
  rw [hsh2, hcnt2] at hadj2
  have hm2 : windWalk C ![a₀, -2] = 1 := by simpa using hadj1
  have hz : ∀ z : ZMod 2, 1 + z = 0 → z = 1 := by decide
  have hm1 : windWalk C ![a₀, -1] = 1 := hz _ (by rw [← hm2]; simpa using hadj2)
  rw [hf0_eq, hm1, hwind_top] at hwind_eq
  exact absurd hwind_eq (by decide)

/-! ## Section 3: Finite-cylinder rectangle edges, Harris gluing, and square/segment seeds -/

/-- The finite set of lattice sites in `rect a b c d`. -/
def rectFinset (a b c d : ℤ) : Finset (Site 2) :=
  ((Finset.Icc a b) ×ˢ (Finset.Icc c d)).image (fun p => ![p.1, p.2])

lemma mem_rectFinset {a b c d : ℤ} {x : Site 2} :
    x ∈ rectFinset a b c d ↔ x ∈ rect a b c d := by
  unfold rectFinset
  rw [Finset.mem_image, mem_rect]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpq
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      ⟨hpq.1.1, hpq.1.2, hpq.2.1, hpq.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(x 0, x 1), ?_, (site2_eta x).symm⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Finite set of all unordered pairs `{u, v}` with `u, v ∈ rect a b c d` (contains every lattice
edge inside `rect a b c d`). -/
def rectEdgesFinset (a b c d : ℤ) : Finset (Sym2 (Site 2)) :=
  ((rectFinset a b c d) ×ˢ (rectFinset a b c d)).image (fun p => s(p.1, p.2))

lemma mem_rectEdgesFinset_of_mem {a b c d : ℤ} {u v : Site 2}
    (hu : u ∈ rect a b c d) (hv : v ∈ rect a b c d) :
    s(u, v) ∈ rectEdgesFinset a b c d :=
  Finset.mem_image.mpr ⟨(u, v),
    Finset.mem_product.mpr ⟨mem_rectFinset.mpr hu, mem_rectFinset.mpr hv⟩, rfl⟩

lemma rectEdgesFinset_mono {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    rectEdgesFinset a₁ b₁ c₁ d₁ ⊆ rectEdgesFinset a₂ b₂ c₂ d₂ := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  rw [mem_rectFinset, mem_rect] at hu hv
  exact mem_rectEdgesFinset_of_mem
    (by rw [mem_rect]; omega) (by rw [mem_rect]; omega)

lemma dependsOn_horizontalCrossingEvent (a b c d : ℤ) :
    StatMech.DependsOn (Box.horizontalCrossingEvent a b c d) (rectEdgesFinset a b c d : Set _) := by
  intro ω ω' hagree
  have hgr : openSubgraphInduce 2 ω (rect a b c d) = openSubgraphInduce 2 ω' (rect a b c d) := by
    ext x y
    rw [openSubgraphInduce_adj, openSubgraphInduce_adj, openSubgraph_adj, openSubgraph_adj]
    have hmem : s(x.1, y.1) ∈ (rectEdgesFinset a b c d : Set (Sym2 (Site 2))) :=
      mem_rectEdgesFinset_of_mem x.2 y.2
    rw [hagree s(x.1, y.1) hmem]
  simp only [Box.mem_horizontalCrossingEvent, Box.HorizontalCrossing, ConnectedWithin, hgr]

lemma dependsOn_verticalCrossingEvent (a b c d : ℤ) :
    StatMech.DependsOn (Box.verticalCrossingEvent a b c d) (rectEdgesFinset a b c d : Set _) := by
  intro ω ω' hagree
  have hgr : openSubgraphInduce 2 ω (rect a b c d) = openSubgraphInduce 2 ω' (rect a b c d) := by
    ext x y
    rw [openSubgraphInduce_adj, openSubgraphInduce_adj, openSubgraph_adj, openSubgraph_adj]
    have hmem : s(x.1, y.1) ∈ (rectEdgesFinset a b c d : Set (Sym2 (Site 2))) :=
      mem_rectEdgesFinset_of_mem x.2 y.2
    rw [hagree s(x.1, y.1) hmem]
  simp only [Box.mem_verticalCrossingEvent, Box.VerticalCrossing, ConnectedWithin, hgr]

/-- **Finite-cylinder RSW strip gluing for `halfMeasure`:** glues horizontal crossings of
`[a, m'] × [c, d]` and `[m, b] × [c, d]` across a vertical crossing of `[m, m'] × [c, d]` using
`jec_crossingArcSides` and `ih_harris_of_finite_dependsOn` (no `PositivelyAssociated` needed). -/
theorem halfMeasure_strip_glue {a m m' b c d : ℤ}
    (ham : a ≤ m) (hmm' : m ≤ m') (hm'b : m' ≤ b)
    (hamL : a < m') (hmbR : m < b) (hcd : c ≤ d) :
    halfMeasure.real (Box.horizontalCrossingEvent a m' c d) *
      halfMeasure.real (Box.verticalCrossingEvent m m' c d) *
      halfMeasure.real (Box.horizontalCrossingEvent m b c d) ≤
    halfMeasure.real (Box.horizontalCrossingEvent a b c d) := by
  set HL := Box.horizontalCrossingEvent a m' c d
  set V := Box.verticalCrossingEvent m m' c d
  set HR := Box.horizontalCrossingEvent m b c d
  set H := Box.horizontalCrossingEvent a b c d
  let F := rectEdgesFinset a b c d
  have hHL_dep : StatMech.DependsOn HL (F : Set _) :=
    (dependsOn_horizontalCrossingEvent a m' c d).mono
      (Finset.coe_subset.mpr (rectEdgesFinset_mono le_rfl hm'b le_rfl le_rfl))
  have hV_dep : StatMech.DependsOn V (F : Set _) :=
    (dependsOn_verticalCrossingEvent m m' c d).mono
      (Finset.coe_subset.mpr (rectEdgesFinset_mono ham hm'b le_rfl le_rfl))
  have hHR_dep : StatMech.DependsOn HR (F : Set _) :=
    (dependsOn_horizontalCrossingEvent m b c d).mono
      (Finset.coe_subset.mpr (rectEdgesFinset_mono ham le_rfl le_rfl le_rfl))
  have hsub : HL ∩ V ∩ HR ⊆ H := by
    intro ω ⟨⟨hL, hV⟩, hR⟩
    have hsepL := crossingSeparatesH_of_crossingArcSides ω a m' m m' c d
      (jec_crossingArcSides ω hamL hcd)
    have hsepR := crossingSeparatesH_of_crossingArcSides ω m b m m' c d
      (jec_crossingArcSides ω hmbR hcd)
    exact hvIntersection_of_crossingSeparatesH ω ham hmm' hm'b hsepL hsepR hL hV hR
  have h1 : halfMeasure.real HL * halfMeasure.real V ≤ halfMeasure.real (HL ∩ V) := by
    rw [halfMeasure_eq]
    exact ih_harris_of_finite_dependsOn half_le_one F hHL_dep hV_dep
      (horizontalCrossingEvent_isIncreasing a m' c d) (verticalCrossingEvent_isIncreasing m m' c d)
  have h2 : halfMeasure.real (HL ∩ V) * halfMeasure.real HR ≤ halfMeasure.real (HL ∩ V ∩ HR) := by
    rw [halfMeasure_eq]
    exact ih_harris_of_finite_dependsOn half_le_one F (ih_dependsOn_inter hHL_dep hV_dep) hHR_dep
      (IsIncreasing.inter (horizontalCrossingEvent_isIncreasing a m' c d)
        (verticalCrossingEvent_isIncreasing m m' c d))
      (horizontalCrossingEvent_isIncreasing m b c d)
  have h3 : halfMeasure.real (HL ∩ V ∩ HR) ≤ halfMeasure.real H :=
    measureReal_mono hsub
  have hHR_nn : 0 ≤ halfMeasure.real HR := measureReal_nonneg
  calc halfMeasure.real HL * halfMeasure.real V * halfMeasure.real HR
      ≤ halfMeasure.real (HL ∩ V) * halfMeasure.real HR :=
        mul_le_mul_of_nonneg_right h1 hHR_nn
    _ ≤ halfMeasure.real (HL ∩ V ∩ HR) := h2
    _ ≤ halfMeasure.real H := h3

/-- Degenerate width-`0` box `[0, 0] × [0, n]` is crossed with probability `1`. -/
lemma horizontalCrossingEvent_zero_width (n : ℕ) :
    Box.horizontalCrossingEvent 0 0 0 (n : ℤ) = Set.univ := by
  ext ω
  simp only [Set.mem_univ, iff_true, Box.mem_horizontalCrossingEvent]
  have h0 : (![0, 0] : Site 2) ∈ rect 0 0 0 (n : ℤ) := by rw [mem_rect]; simp
  exact ⟨⟨![0, 0], h0, rfl⟩, ⟨![0, 0], h0, rfl⟩, SimpleGraph.Reachable.refl _⟩

/-- Every square `[0, n] × [0, n]` has critical horizontal crossing probability at least `1/2`. -/
theorem halfMeasure_horizontalCrossing_square_ge_half (n : ℕ) :
    (1 / 2 : ℝ) ≤ halfMeasure.real (Box.horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Box.horizontalCrossingEvent 0 ((0 : ℕ) : ℤ) 0 ((0 : ℕ) : ℤ) = Set.univ := by
      simpa using horizontalCrossingEvent_zero_width 0
    rw [h0, probReal_univ]
    norm_num
  · have hhalf := halfMeasure_horizontalCrossing_rect_eq_half n
    have hmono := bxa_horizontalCrossing_real_mono_width
      (a := (n : ℤ)) (a' := (n : ℤ) + 1) (b := (n : ℤ)) (by omega) (by omega)
    linarith

/-- Every square `[0, n] × [0, n]` has critical vertical crossing probability at least `1/2`. -/
theorem halfMeasure_verticalCrossing_square_ge_half (n : ℕ) :
    (1 / 2 : ℝ) ≤ halfMeasure.real (Box.verticalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) := by
  rw [crf_verticalCrossing_eq_horizontal_swap 0 (n : ℤ) 0 (n : ℤ)
    (measurableSet_horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ))]
  exact halfMeasure_horizontalCrossing_square_ge_half n

/-- Single-edge open event probability under `halfMeasure` equals `1 / 2`. -/
lemma halfMeasure_single_edge_open (e : Sym2 (Site 2)) :
    halfMeasure.real {ω : ConfigSpace (Sym2 (Site 2)) | ω e = true} = 1 / 2 := by
  rw [halfMeasure_eq, bernoulliProductMeasure]
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : Sym2 (Site 2) => bernoulliMeasure (2⁻¹ : ℝ≥0) half_le_one) e
  have hpre : {ω : ConfigSpace (Sym2 (Site 2)) | ω e = true} =
      (fun ω : ConfigSpace (Sym2 (Site 2)) => ω e) ⁻¹' ({true} : Set Bool) := rfl
  rw [hpre, hmp.measureReal_preimage (MeasurableSet.singleton true).nullMeasurableSet]
  simp only [Measure.real, bernoulliMeasure_apply_true, ENNReal.coe_toReal]
  norm_num

/-- Opening all `k` horizontal edges along `[0, k] × {0}` gives a crossing of `[0, k] × [0, 0]`
with probability at least `(1 / 2) ^ k`. -/
theorem halfMeasure_horizontalCrossing_segment_ge (k : ℕ) :
    (1 / 2 : ℝ) ^ k ≤ halfMeasure.real (Box.horizontalCrossingEvent 0 (k : ℤ) 0 0) := by
  let edgeAt : ℕ → Sym2 (Site 2) := fun i => s(![(i : ℤ), 0], ![(i : ℤ) + 1, 0])
  let segEvent : ℕ → Set (ConfigSpace (Sym2 (Site 2))) :=
    fun m => {ω | ∀ i : ℕ, i < m → ω (edgeAt i) = true}
  have hseg_dep : ∀ m, StatMech.DependsOn (segEvent m)
      (((Finset.range m).image edgeAt : Finset (Sym2 (Site 2))) : Set _) := by
    intro m ω ω' hagree
    simp only [segEvent, Set.mem_ofPred_eq]
    refine forall₂_congr fun i hi => ?_
    have hmem : edgeAt i ∈ (((Finset.range m).image edgeAt : Finset _) : Set _) :=
      Finset.mem_image_of_mem edgeAt (Finset.mem_range.mpr hi)
    rw [hagree (edgeAt i) hmem]
  have hseg_prob : ∀ m, halfMeasure.real (segEvent m) = (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      have : segEvent 0 = Set.univ := by ext ω; simp [segEvent]
      simp [this]
    | succ m ih =>
      have heq : segEvent (m + 1) = segEvent m ∩ {ω | ω (edgeAt m) = true} := by
        ext ω
        simp only [segEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩
        · rintro ⟨hm, hlast⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hm i hlt
          · exact hlast
      have hdisj : Disjoint ((Finset.range m).image edgeAt) {edgeAt m} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_image]
        rintro ⟨i, hi, heq'⟩
        rw [Finset.mem_range] at hi
        simp only [edgeAt, Sym2.eq_iff] at heq'
        rcases heq' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have := congrFun h1 0; simp at this; omega
        · have := congrFun h1 0; have := congrFun h2 0; simp at *; omega
      have hdep2 : StatMech.DependsOn {ω : ConfigSpace (Sym2 (Site 2)) | ω (edgeAt m) = true}
          (({edgeAt m} : Finset _) : Set _) := by
        intro ω ω' hagree
        simp only [Set.mem_ofPred_eq]
        rw [hagree (edgeAt m) (by simp)]
      rw [heq, halfMeasure_eq]
      rw [indep_cylinder_inf (2⁻¹ : ℝ≥0) half_le_one _ _ _ _ hdisj
        (ih_indicator_dependsOn_of_event (hseg_dep m))
        (ih_indicator_dependsOn_of_event hdep2)]
      rw [← halfMeasure_eq, ih, halfMeasure_single_edge_open (edgeAt m), pow_succ]
  have hsub : segEvent k ⊆ Box.horizontalCrossingEvent 0 (k : ℤ) 0 0 := by
    intro ω hω
    have hconn : ∀ m, (hm : m ≤ k) →
        ConnectedWithin 2 ω (rect 0 (k : ℤ) 0 0)
          ⟨![0, 0], by rw [mem_rect]; simp⟩
          ⟨![(m : ℤ), 0], by rw [mem_rect]; simp; omega⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hstep : (openSubgraphInduce 2 ω (rect 0 (k : ℤ) 0 0)).Adj
            ⟨![(m : ℤ), 0], by rw [mem_rect]; simp; omega⟩
            ⟨![((m + 1 : ℕ) : ℤ), 0], by rw [mem_rect]; simp; omega⟩ := by
          rw [openSubgraphInduce_adj, openSubgraph_adj]
          have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
          refine ⟨?_, ?_⟩
          · change (hypercubicLattice 2).Adj ![(m : ℤ), 0] ![((m + 1 : ℕ) : ℤ), 0]
            rw [hcast]; exact latAdj_stepRight (m : ℤ) 0
          · change ω s(![(m : ℤ), 0], ![((m + 1 : ℕ) : ℤ), 0]) = true
            rw [hcast]; exact hω m (by omega)
        exact (ih (by omega)).trans hstep.reachable
    exact ⟨⟨![0, 0], by rw [mem_rect]; simp, rfl⟩,
      ⟨![(k : ℤ), 0], by rw [mem_rect]; simp, rfl⟩, hconn k le_rfl⟩
  rw [← hseg_prob k]
  exact measureReal_mono hsub

end StatMech.RSW.PlanarDualityRect
