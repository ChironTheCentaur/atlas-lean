/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PerturbedFirstZero

@[expose] public section

open Set MathlibExt.Analysis.ODE.PerturbedFirstZero

namespace MathlibExtTest.Analysis.ODE.PerturbedFirstZero

/-- With `K = 0` the Gronwall constant is linear: `gronwallBound 0 0 η t = η t`. -/
example (η t : ℝ) : gronwallBound 0 0 η t = η * gronwallBound 0 0 1 t :=
  gronwallBound_zero_eq_mul 0 η t

/-- Continuous induction for the zero function and `m = 1`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => (0 : ℝ)) t < 1 :=
  forall_lt_of_bootstrap continuousOn_const (fun _ _ _ => one_pos)

/-- The depth coordinate of `(0, 0, 3, 4) ∈ ℝ × ℝ × ℝ × ℝ` is at most its norm. -/
example : |((0 : ℝ), (0 : ℝ), (3 : ℝ), (4 : ℝ)).2.2.1| ≤ ‖((0 : ℝ), (0 : ℝ), (3 : ℝ), (4 : ℝ))‖ :=
  abs_depth_le _

end MathlibExtTest.Analysis.ODE.PerturbedFirstZero
