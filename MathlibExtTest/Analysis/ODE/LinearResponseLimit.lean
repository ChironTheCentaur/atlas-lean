/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearResponseLimit

@[expose] public section

open Set MathlibExt.Analysis.ODE.LinearResponseLimit MathlibExt.Analysis.ODE.ReturnTimeCrossing

namespace MathlibExtTest.Analysis.ODE.LinearResponseLimit

/-- For the constant forcing `g = 1`, `p' τ = ∫₀^τ 1`. -/
example (τ : ℝ) : HasDerivAt (doublePrimitive fun _ => 1) (∫ _ in (0 : ℝ)..τ, (1 : ℝ)) τ :=
  hasDerivAt_doublePrimitive continuous_const τ

/-- The jet-step forcing at `k = 2`, `κ = 1`, `r = 3` gives `p(2) = 3 · jetConst 2 1`, and it is
positive. -/
example : 0 < doublePrimitive (fun s => ((2 : ℕ) / 2 : ℝ) * (s - 1 * s ^ 2 / 2) ^ (2 - 1) * 3)
    (2 / 1) := by
  rw [doublePrimitive_jet]
  exact mul_pos (jetConst_pos (by norm_num) one_pos) (by norm_num)

/-- Two identical linear equations: the bound applies with `η = 0`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, ‖(fun t : ℝ => t) t - (fun t : ℝ => t) t‖ ≤ gronwallBound 0 0 0 t :=
  norm_sub_le_gronwallBound_of_linear (M := fun _ => 0) (N := fun _ => 0) (g := fun _ => 1)
    (k := fun _ => 1) continuousOn_id continuousOn_id
    (fun t _ => by simpa using (hasDerivAt_id' t).hasDerivWithinAt)
    (fun t _ => by simpa using (hasDerivAt_id' t).hasDerivWithinAt) rfl (fun _ _ => by simp)
    (fun _ _ => by simp)

end MathlibExtTest.Analysis.ODE.LinearResponseLimit
