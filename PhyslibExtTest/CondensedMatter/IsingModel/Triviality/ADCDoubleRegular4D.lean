/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCDoubleRegular4D
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCDoubleRegular4D`

* Relative Harnack at a double-regular scale with `w = 0` gives `G(z') = G(z)` up to `0`.
* Double-regular scales exist in `[A, 8A)` for large `A`, and infinitely many exist.
* The tower-2 packing: both blocks of `N(R)` odd sub-annuli carry double-regular scales, and
  `N(R) → ∞`.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCDoubleRegular4D

open Filter Topology
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality

/-- With `w = 0` the relative Harnack bound is `0`. -/
example {K : ℕ} (hK : DoubleRegular4 K) (z z' : Site 4) (i : Fin 4) {D : ℕ} (hzi : |z i| = D)
    (hz : ∀ k, |z k| ≤ D) (hD1 : 4 ^ K ≤ D) (hD2 : D ≤ 2 * 4 ^ K)
    (hzz : ∀ k, |z' k - z k| ≤ (0 : ℕ)) :
    freePhysTwoPoint 4 (StatMech.Ising.betaC 4) z' = freePhysTwoPoint 4 (StatMech.Ising.betaC 4) z := by
  have h := doubleRegular4_harnack hK z z' i hzi hz hD1 hD2 hzz (by omega)
  simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Double-regular scales are unbounded. -/
example (M : ℕ) : ∃ K, M ≤ K ∧ DoubleRegular4 K := by
  obtain ⟨A₀, h⟩ := exists_doubleRegular4_window
  obtain ⟨K, hK1, -, hK⟩ := h (max A₀ M) (le_max_left _ _)
  exact ⟨K, (le_max_right _ _).trans hK1, hK⟩

/-- Both blocks of odd sub-annuli carry double-regular scales placed inside `[t2Rhi, t2Out]`. -/
example : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ b < 2, ∀ m < t2DRN R,
    DoubleRegular4 (t2DR j (2 * (b * t2DRN R + m) + 1)) ∧
      t2Rhi j ^ 8 ≤ 4 ^ t2DR j (2 * (b * t2DRN R + m) + 1) ∧
      (4 ^ t2DR j (2 * (b * t2DRN R + m) + 1)) ^ 8 ≤ adL R := by
  filter_upwards [t2DR_packing] with R hR j hj b hb m hm
  have hidx := t2DR_index_le (m := b * t2DRN R + m) hj (by interval_cases b <;> omega)
  obtain ⟨h1, -, -, h4, -, h6⟩ := hR j hj _ hidx.1 hidx.2
  exact ⟨h1, h4, h6⟩

/-- The number of scales per block tends to infinity. -/
example : Tendsto t2DRN atTop atTop := tendsto_t2DRN

#print axioms dr_axis_eq
#print axioms dr_axis_anti
#print axioms dr_Gc_nonneg
#print axioms gh_step_rel
#print axioms gh_run_rel
#print axioms gc_harnack_rel
#print axioms drRatio
#print axioms drRatio_nonneg
#print axioms DrReg
#print axioms drS
#print axioms DrSGood
#print axioms DoubleRegular4
#print axioms DoubleRegular4.axis_le
#print axioms DoubleRegular4.axis_le_two
#print axioms critAxis4_add_two_le
#print axioms doubleRegular4_harnack
#print axioms doubleRegular4_harnack_supDist
#print axioms card_box_four_pow_succ_le
#print axioms box_sum_step
#print axioms box_sum_le_drS
#print axioms drCdiag
#print axioms doubleRegular4_box_sum_le
#print axioms drIrr
#print axioms drSOk
#print axioms drSBad
#print axioms drScales
#print axioms Ico_add_succ_eq_insert
#print axioms critAxis4_mul_drRatio_pow_le
#print axioms drIrr_card_le
#print axioms drS_succ
#print axioms drS_term_le
#print axioms one_le_drS
#print axioms drS_succ_le
#print axioms drS_succ_le_of_bad
#print axioms q_pow_le_four_pow
#print axioms drS_tele
#print axioms sum_range_sixteen_le
#print axioms drS_le
#print axioms drS_ge
#print axioms drSOk_card_le
#print axioms doubleRegular4_density
#print axioms exists_doubleRegular4_window
#print axioms drPick
#print axioms drPick_spec
#print axioms t2ME
#print axioms t2RM_eq_pow
#print axioms t2ME_succ_ge
#print axioms t2ME_mono
#print axioms t2ME_ge
#print axioms t2DR
#print axioms t2DR_spec
#print axioms t2DR_packing
#print axioms t2DR_gap
#print axioms t2DRN
#print axioms t2DRN_le
#print axioms t2DR_index_le
#print axioms tendsto_t2DRN

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCDoubleRegular4D
