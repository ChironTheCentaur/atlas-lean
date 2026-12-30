/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearResponse

@[expose] public section

open Set MathlibExt.Analysis.ODE.LinearResponse

namespace MathlibExtTest.Analysis.ODE.LinearResponse

/-- The theorem applies to a concrete system on `ℝ`: `F = 0`, forcing `G = δ`, linear response
`z t = t`, perturbed solution `ŷ t = δ t`. -/
example (δ : ℝ) : ∀ t ∈ Icc (0 : ℝ) 1,
    ‖δ * t - 0 - δ • t‖ ≤ gronwallBound 0 0 (0 * |δ| ^ 2 + 0) t :=
  norm_sub_sub_smul_le_gronwallBound (F := fun _ : ℝ => 0) (DF := fun _ => 0) (S := univ)
    convex_univ (fun x _ => hasFDerivWithinAt_const 0 x univ) le_rfl (fun x _ => by simp)
    (fun x _ x' _ => by simp) (y := fun _ => 0) (yh := fun t => δ * t) (z := fun t => t)
    (G := fun _ => δ) (G₀ := fun _ => 1)
    continuousOn_const (by fun_prop) continuousOn_id
    (fun t _ => hasDerivWithinAt_const t _ 0)
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul δ).hasDerivWithinAt)
    (fun t _ => by simpa using (hasDerivAt_id' t).hasDerivWithinAt)
    (by simp) rfl (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun t ht => by
      simp only [sub_zero, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg ht.1]; exact ht.2))
    (fun t _ => by simp)

end MathlibExtTest.Analysis.ODE.LinearResponse
