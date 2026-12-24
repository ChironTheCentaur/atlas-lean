/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RescaledJetStep

@[expose] public section

open MathlibExt.Analysis.ODE.RescaledSecondOrder MathlibExt.Analysis.ODE.RescaledJetStep

namespace MathlibExtTest.Analysis.ODE.RescaledJetStep

/-- At `λ = 0` the rescaled field evaluates `A` and `P` on the boundary, at zero normal speed. -/
example (y w : ℝ) (u U : ℝ) : rescArg ((0 : ℝ), (y, w, u, U)) = (y, 0, w, 0) :=
  rescArg_zero y w u U

/-- For `k = 3` and `B = Q = 1` the field difference at `λ = 1` is `(0, u², 0, u²)`. -/
example (X : ℝ × ℝ × ℝ × ℝ) :
    rescaledField (fun a x b v => (fun _ _ _ _ => (0 : ℝ)) a x b v + x ^ (3 - 1) • (1 : ℝ))
        (fun a x b v => (fun _ _ _ _ => (0 : ℝ)) a x b v + x ^ (3 - 1) * 1) 1 X -
      rescaledField (fun _ _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ)) 1 X =
      (0, X.2.2.1 ^ 2, 0, X.2.2.1 ^ 2) := by
  rw [rescaledField_sub (B := fun _ _ _ _ => 1) (Q := fun _ _ _ _ => 1)]
  simp [unc4]

end MathlibExtTest.Analysis.ODE.RescaledJetStep
