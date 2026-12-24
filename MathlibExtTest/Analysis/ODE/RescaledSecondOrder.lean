/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RescaledSecondOrder
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

open MathlibExt.Analysis.ODE.RescaledSecondOrder

namespace MathlibExtTest.Analysis.ODE.RescaledSecondOrder

/-- Constant normal acceleration `-2` (a flat "convex" model): `x₃ = λ t - t²` rescales to the
parabola `u = τ - τ²` with `U' = -2`, and the rescaled curve solves the rescaled system. -/
example (lam : ℝ) (hlam : lam ≠ 0) (τ : ℝ) :
    HasDerivAt (rescale (fun t => 1 + 3 * t) (fun _ => (3 : ℝ)) (fun t => lam * t - t * t)
        (fun t => lam - 2 * t) lam)
      (rescaledField (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => -2) lam
        (rescale (fun t => 1 + 3 * t) (fun _ => (3 : ℝ)) (fun t => lam * t - t * t)
          (fun t => lam - 2 * t) lam τ)) τ :=
  hasDerivAt_rescale hlam
    (fun t => (HasDerivAt.const_add 1 ((hasDerivAt_id' t).const_mul (3 : ℝ))).congr_deriv
      (by ring))
    (fun t => hasDerivAt_const t 3)
    (fun t => (HasDerivAt.sub ((hasDerivAt_id' t).const_mul lam)
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t))).congr_deriv (by ring))
    (fun t => (HasDerivAt.const_sub lam ((hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv
      (by ring))
    τ

/-- The rescaled depth of that example is `τ - τ²` (it does not depend on `λ`). -/
example (lam : ℝ) (hlam : lam ≠ 0) (τ : ℝ) :
    (rescale (fun t => 1 + 3 * t) (fun _ => (3 : ℝ)) (fun t => lam * t - t * t)
      (fun t => lam - 2 * t) lam τ).2.2.1 = τ - τ * τ := by
  simp [rescale]; field_simp

end MathlibExtTest.Analysis.ODE.RescaledSecondOrder
