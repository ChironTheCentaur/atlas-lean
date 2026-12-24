/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.TubeExistence

@[expose] public section

open Set MathlibExt.Analysis.ODE.TubeExistence

namespace MathlibExtTest.Analysis.ODE.TubeExistence

/-- The parabola itself (`κ = 1`, `T = 3`, `ε = 0`) returns at a first positive zero before `3`. -/
example : ∃ τ : ℝ, 0 < τ ∧ τ < 3 ∧ (τ - 1 * τ ^ 2 / 2) = 0 ∧
    ∀ t ∈ Ioo 0 τ, 0 < t - 1 * t ^ 2 / 2 := by
  have h := exists_firstZero_of_near_parabola (κ := 1) (T := 3) (ε := 0) one_pos (by norm_num)
    (by norm_num) (by norm_num) (u := fun t => t - 1 * t ^ 2 / 2) (U := fun t => 1 - 1 * t)
    (by norm_num) (fun t _ => by
      have := (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_mul 1).div_const 2)
      exact this.congr_deriv (by norm_num))
    (fun t _ => by simp) (fun t _ => by simp)
  exact h

end MathlibExtTest.Analysis.ODE.TubeExistence
