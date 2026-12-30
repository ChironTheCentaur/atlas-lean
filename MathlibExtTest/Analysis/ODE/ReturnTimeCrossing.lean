/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ReturnTimeCrossing

@[expose] public section

open Set MathlibExt.Analysis.ODE.ReturnTimeCrossing

namespace MathlibExtTest.Analysis.ODE.ReturnTimeCrossing

/-- The line `u t = 1 - t` (zero at `τ₀ = 1`, slope `1`) shifted by `1/10` has a zero in
`[9/10, 11/10]`. -/
example : ∃ t ∈ Icc (1 - (1 / 10 : ℝ) / 1) (1 + (1 / 10) / 1), (1 - t + 1 / 10 : ℝ) = 0 :=
  exists_zero_mem_Icc_of_transversal (u := fun t => 1 - t) (v := fun t => 1 - t + 1 / 10)
    (a := 0) (b := 2) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by fun_prop) (fun t _ => by norm_num [abs_of_pos]) (fun t _ => by linarith)
    (fun t _ => by linarith)

/-- The shifted line is positive before `9/10`. -/
example : ∀ t ∈ Ico (0 : ℝ) (1 - (1 / 10) / 1), 0 < (1 - t + 1 / 10 : ℝ) :=
  pos_of_lt_of_transversal (u := fun t => 1 - t) (v := fun t => 1 - t + 1 / 10)
    (b := 2) one_pos (by norm_num) (by norm_num) (fun t _ => by norm_num [abs_of_pos])
    (fun t _ => by linarith)

/-- The jet constants used in the steps `k = 2, 3` at `κ = 1` are positive. -/
example : 0 < jetConst 2 1 ∧ 0 < jetConst 3 1 :=
  ⟨jetConst_pos (by norm_num) one_pos, jetConst_pos (by norm_num) one_pos⟩

/-- Polarization applied to the zero matrix (non-vacuity of the hypothesis). -/
example : (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 :=
  eq_zero_of_quadForm_eq_zero (Matrix.isSymm_zero) (fun w => by simp)

/-- The line `1/10 - 2 (t - 1)` vanishes within `0` of `1 + (1/10)/2`. -/
example : ∃ t, |t - (1 + (1 / 10 : ℝ) / 2)| ≤ 0 / 2 ∧ (1 / 10 - 2 * (t - 1) : ℝ) = 0 :=
  exists_zero_near_of_approx_linear (v := fun t => 1 / 10 - 2 * (t - 1)) (r := 1) two_pos le_rfl
    (by norm_num [abs_of_pos]) (by fun_prop) (fun t _ => by simp)

end MathlibExtTest.Analysis.ODE.ReturnTimeCrossing
