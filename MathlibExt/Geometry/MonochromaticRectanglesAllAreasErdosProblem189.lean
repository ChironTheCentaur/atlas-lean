/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refutation of Erdős Problem 189 (monochromatic rectangles of every area)

Proves `colourClassContainsRectanglesOfEveryArea_refuted` using Kovač's 25-colouring
`χ(x, y) = (⌊x² - y²⌋ mod 5, ⌊2 x y⌋ mod 5)` of `ℝ²`, which contains no monochromatic rectangle of
area `3 / 2`. For any parallelogram `a, b, c, d` with `d = a + (c - b)`, setting `u = b - a`,
`v = c - b`, `f(p) = p₀² - p₁²`, and `g(p) = 2 p₀ p₁`, the alternating sums satisfy
`(f c - f b - f d + f a)² + (g c - g b - g d + g a)² = 4 ‖u‖² ‖v‖² = 9`, whereas
monochromaticity forces each sum to lie in `5 ℤ + (-2, 2)`, whose squares sum either to `< 8`
(when both integer multiples vanish) or to `> 9` (otherwise).
-/

@[expose] public section

namespace MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted

/-- `a b c d` are, in order, the vertices of a rectangle of area `A`: `b - a ⊥ c - b`,
`d = a + (c - b)` and `|ab| |bc| = A`. -/
def IsRectangleOfArea (a b c d : EuclideanSpace ℝ (Fin 2)) (A : ℝ) : Prop :=
  inner ℝ (b - a) (c - b) = 0 ∧ d = a + (c - b) ∧ dist a b * dist b c = A

/-- Erdős Problem 189: for every finite colouring of `ℝ²` some colour class contains the four
vertices of a rectangle of every area `A > 0`. -/
def colourClassContainsRectanglesOfEveryArea : Prop :=
  ∀ (n : ℕ) (χ : EuclideanSpace ℝ (Fin 2) → Fin n), ∃ i : Fin n, ∀ A : ℝ, 0 < A →
    ∃ a b c d : EuclideanSpace ℝ (Fin 2), χ a = i ∧ χ b = i ∧ χ c = i ∧ χ d = i ∧
      IsRectangleOfArea a b c d A

private def quadRe (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0 ^ 2 - p 1 ^ 2
private def quadIm (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * p 0 * p 1

private noncomputable def kovacColour (p : EuclideanSpace ℝ (Fin 2)) : Fin 25 :=
  ⟨(⌊quadRe p⌋ % 5).toNat * 5 + (⌊quadIm p⌋ % 5).toNat, by
    have h1 := Int.emod_nonneg ⌊quadRe p⌋ (by omega : (5 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ⌊quadRe p⌋ (by omega : (0 : ℤ) < 5)
    have h3 := Int.emod_nonneg ⌊quadIm p⌋ (by omega : (5 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos ⌊quadIm p⌋ (by omega : (0 : ℤ) < 5)
    omega⟩

private theorem floor_emod_eq_of_kovacColour_eq {p q : EuclideanSpace ℝ (Fin 2)}
    (h : kovacColour p = kovacColour q) :
    ⌊quadRe p⌋ % 5 = ⌊quadRe q⌋ % 5 ∧ ⌊quadIm p⌋ % 5 = ⌊quadIm q⌋ % 5 := by
  have hval : (kovacColour p).val = (kovacColour q).val := congrArg Fin.val h
  dsimp only [kovacColour] at hval
  have h1 := Int.emod_nonneg ⌊quadRe p⌋ (by omega : (5 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ⌊quadRe p⌋ (by omega : (0 : ℤ) < 5)
  have h3 := Int.emod_nonneg ⌊quadIm p⌋ (by omega : (5 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos ⌊quadIm p⌋ (by omega : (0 : ℤ) < 5)
  have h5 := Int.emod_nonneg ⌊quadRe q⌋ (by omega : (5 : ℤ) ≠ 0)
  have h6 := Int.emod_lt_of_pos ⌊quadRe q⌋ (by omega : (0 : ℤ) < 5)
  have h7 := Int.emod_nonneg ⌊quadIm q⌋ (by omega : (5 : ℤ) ≠ 0)
  have h8 := Int.emod_lt_of_pos ⌊quadIm q⌋ (by omega : (0 : ℤ) < 5)
  omega

private theorem norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/--
Resolved false: Kovač constructed a colouring of `ℝ²` with `25` colours in which no colour class
contains the four vertices of a rectangle of area `1`; erdosproblems.com/189 lists the problem as
disproved. Source: T. F. Bloom, Erdős Problems, Problem #189, https://www.erdosproblems.com/189
(status DISPROVED (LEAN)); resolution: V. Kovač, Coloring and density theorems for configurations of
a given volume, Proc. London Math. Soc. 132 (2026), arXiv:2309.09973, abstract and
erdosproblems.com/189: a colouring of ℝ² with 25 colours and no monochromatic rectangle of area 1,
https://doi.org/10.1112/plms.70143.
-/
public theorem colourClassContainsRectanglesOfEveryArea_refuted :
    ¬ colourClassContainsRectanglesOfEveryArea := by
  intro hclaim
  obtain ⟨i, hi⟩ := hclaim 25 kovacColour
  obtain ⟨a, b, c, d, ha, hb, hc, hd_col, _, hd, harea⟩ := hi (3 / 2) (by norm_num)
  have hre_ab := (floor_emod_eq_of_kovacColour_eq (ha.trans hb.symm)).1
  have him_ab := (floor_emod_eq_of_kovacColour_eq (ha.trans hb.symm)).2
  have hre_cd := (floor_emod_eq_of_kovacColour_eq (hc.trans hd_col.symm)).1
  have him_cd := (floor_emod_eq_of_kovacColour_eq (hc.trans hd_col.symm)).2
  have hdvd_re : (5 : ℤ) ∣ ⌊quadRe c⌋ - ⌊quadRe b⌋ - ⌊quadRe d⌋ + ⌊quadRe a⌋ :=
    Int.dvd_of_emod_eq_zero (by omega)
  have hdvd_im : (5 : ℤ) ∣ ⌊quadIm c⌋ - ⌊quadIm b⌋ - ⌊quadIm d⌋ + ⌊quadIm a⌋ :=
    Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := hdvd_re
  obtain ⟨m, hm⟩ := hdvd_im
  let d1 : ℝ := quadRe c - quadRe b - quadRe d + quadRe a
  let d2 : ℝ := quadIm c - quadIm b - quadIm d + quadIm a
  let δ1 : ℝ := d1 - 5 * (k : ℝ)
  let δ2 : ℝ := d2 - 5 * (m : ℝ)
  have hkR : (⌊quadRe c⌋ : ℝ) - ⌊quadRe b⌋ - ⌊quadRe d⌋ + ⌊quadRe a⌋ = 5 * (k : ℝ) := by
    exact_mod_cast hk
  have hmR : (⌊quadIm c⌋ : ℝ) - ⌊quadIm b⌋ - ⌊quadIm d⌋ + ⌊quadIm a⌋ = 5 * (m : ℝ) := by
    exact_mod_cast hm
  have hδ1_lo : -2 < δ1 := by
    dsimp only [δ1, d1]
    have := Int.floor_le (quadRe c); have := Int.lt_floor_add_one (quadRe b)
    have := Int.lt_floor_add_one (quadRe d); have := Int.floor_le (quadRe a)
    linarith
  have hδ1_hi : δ1 < 2 := by
    dsimp only [δ1, d1]
    have := Int.lt_floor_add_one (quadRe c); have := Int.floor_le (quadRe b)
    have := Int.floor_le (quadRe d); have := Int.lt_floor_add_one (quadRe a)
    linarith
  have hδ2_lo : -2 < δ2 := by
    dsimp only [δ2, d2]
    have := Int.floor_le (quadIm c); have := Int.lt_floor_add_one (quadIm b)
    have := Int.lt_floor_add_one (quadIm d); have := Int.floor_le (quadIm a)
    linarith
  have hδ2_hi : δ2 < 2 := by
    dsimp only [δ2, d2]
    have := Int.lt_floor_add_one (quadIm c); have := Int.floor_le (quadIm b)
    have := Int.floor_le (quadIm d); have := Int.lt_floor_add_one (quadIm a)
    linarith
  let u := b - a
  let v := c - b
  have hu_norm : dist a b = ‖u‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hv_norm : dist b c = ‖v‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hsq : d1 ^ 2 + d2 ^ 2 = 9 := by
    have hprod : 4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) = 9 := by
      have h' : ‖u‖ * ‖v‖ = 3 / 2 := by rwa [hu_norm, hv_norm] at harea
      nlinarith [sq_nonneg (‖u‖ * ‖v‖)]
    rw [norm_sq_fin2, norm_sq_fin2] at hprod
    have h1 : d1 = 2 * (u 0 * v 0 - u 1 * v 1) := by
      dsimp only [d1, quadRe, u, v]
      rw [hd]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      ring
    have h2 : d2 = 2 * (u 0 * v 1 + u 1 * v 0) := by
      dsimp only [d2, quadIm, u, v]
      rw [hd]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      ring
    rw [h1, h2]
    linear_combination hprod
  have hsum : (5 * (k : ℝ) + δ1) ^ 2 + (5 * (m : ℝ) + δ2) ^ 2 = 9 := by
    have hd1_eq : 5 * (k : ℝ) + δ1 = d1 := by dsimp only [δ1]; ring
    have hd2_eq : 5 * (m : ℝ) + δ2 = d2 := by dsimp only [δ2]; ring
    rw [hd1_eq, hd2_eq, hsq]
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Int.cast_zero, mul_zero, zero_add] at hsum
      nlinarith only [hsum, hδ1_lo, hδ1_hi, hδ2_lo, hδ2_hi]
    · rcases lt_or_gt_of_ne hm0 with hm' | hm'
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
        nlinarith only [hsum, hm1, hδ2_lo, hδ2_hi, sq_nonneg (5 * (0 : ℝ) + δ1)]
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
        nlinarith only [hsum, hm1, hδ2_lo, hδ2_hi, sq_nonneg (5 * (0 : ℝ) + δ1)]
  · rcases lt_or_gt_of_ne hk0 with hk' | hk'
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk'
      nlinarith only [hsum, hk1, hδ1_lo, hδ1_hi, sq_nonneg (5 * (m : ℝ) + δ2)]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
      nlinarith only [hsum, hk1, hδ1_lo, hδ1_hi, sq_nonneg (5 * (m : ℝ) + δ2)]

end MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted
