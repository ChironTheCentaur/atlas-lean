/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceTwoSidedBootstrap

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceTwoSidedBootstrap`

* The two-sided bootstrap function starts at `≤ 2`, is continuous below `p_c`, and dominates
  the one-sided one.
* The improvement step bounds `|τ̂| (1 - D̂)` on a concrete instance.
* The old diagram-sums `Prop` implies the two-sided one.
* The capstone instantiates at `K = 1000`.
-/

@[expose] public section

open Set

namespace StatMech.Percolation

example {d : ℕ} (hd : 0 < d) : lsb_f2_abs d 0 ≤ 2 := ltb_f2_abs_zero hd

example {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : r < pc d) :
    ContinuousOn (lsb_f2_abs d) (Icc 0 r) :=
  ltb_continuousOn_f2_abs hd hr

example {d : ℕ} (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    htc_bootF d p ≤ lsb_f2_abs d p :=
  ltb_bootF_le_f2_abs hd hp0 hp

/-- `μ = 0`, `D = 0`, `A = A₀ = 1`: `τ̂ = 1`, and `|τ̂| (1 - D) = 1 ≤ 7`. -/
example : |(1 : ℝ)| * (1 - 0) ≤ 7 :=
  ltb_improve_abs (μ := 0) (A := 1) (A0 := 1) (β := 0) le_rfl le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example {d : ℕ} (hd : 0 < d) {K A : ℝ} (h : lzd_ZdDiagramSums d K A) :
    lzd_ZdDiagramSums_abs d K A :=
  lzd_ZdDiagramSums_abs_of hd h

example {A : ℝ} (hA : 0 ≤ A) {d₀ : ℕ} (h : ∀ d ≥ d₀, ltb_LacePropsAbs d 1000 A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  ltb_highDimPercolation le_rfl hA h

/-- The P37-F hypothesis gives the two-sided one, so the new capstone covers the old. -/
example {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, hdp_LaceProps d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  ltb_highDimPercolation hK hA (d₀ := max d₀ 1) fun d hd =>
    ltb_lacePropsAbs_of (by omega) (h d (le_trans (le_max_left _ _) hd))

end StatMech.Percolation
