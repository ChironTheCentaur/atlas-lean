/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.HighDimTriangleFourier

/-!
# Tests for `MathlibExt.Probability.Percolation.HighDimTriangleFourier`

* The two named-Prop reductions at `d = 7`.
* `τ_0 = δ`, `τ̂_0 = 1`, `D̂(0) = 1`.
* The bootstrap lemma and the improvement algebra on toy inputs.
-/

@[expose] public section

open StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.HighDimTriangleFourier

/-- Fourier infrared bound ⇒ triangle condition, at `d = 7`. -/
example (h : htc_FourierIRBound 7) : tri_TriangleCondition 7 :=
  htc_triangleCondition_of_fourierIR (by norm_num) h

/-- Lace-expansion bounds ⇒ infrared bound with constant `7`. -/
example (h : htc_LaceExpansionBounds 7) : htc_FourierIRBound 7 :=
  htc_fourierIR_of_laceExpansion (by norm_num) h

/-- Lace-expansion bounds ⇒ triangle condition, at `d = 7`. -/
example (h : htc_LaceExpansionBounds 7) : tri_TriangleCondition 7 :=
  htc_triangleCondition_of_laceExpansion (by norm_num) h

/-- At `p = 0` the two-point function is a Kronecker delta. -/
example : tri_conn 3 0 (origin 3) (origin 3) = 1 := by simp [htc_conn_zero]

/-- `τ̂_0 ≡ 1`. -/
example (k : Fin 3 → ℝ) : htc_tauHat 3 0 k = 1 := htc_tauHat_zero_p k

/-- `D̂(0) = 1`. -/
example : htc_Dhat (0 : Fin 4 → ℝ) = 1 := htc_Dhat_zero (by norm_num)

/-- The bootstrap lemma on a toy function. -/
example : ∀ p : ℝ, 0 ≤ p → p < 1 → (fun _ : ℝ => (0 : ℝ)) p ≤ 1 :=
  htc_bootstrap (q := 1) (b := 2) (by norm_num) (fun _ _ => continuousOn_const) zero_le_one
    (fun _ _ _ _ => by norm_num)

/-- The improvement algebra at a sample point. -/
example : (1 : ℝ) * (1 - 0) ≤ 7 :=
  htc_improve (μ := 0) (D := 0) (A := 1) (A0 := 1) (β := 1 / 4) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MathlibExtTest.Probability.Percolation.HighDimTriangleFourier
