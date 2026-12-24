/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.FirstZeroLimit

@[expose] public section

open Set MathlibExt.Analysis.ODE.FirstZeroLimit

namespace MathlibExtTest.Analysis.ODE.FirstZeroLimit

/-- The identity leaves `0` with speed `1`, so it is positive on `(0, 1]`. -/
example : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < t :=
  pos_of_hasDerivAt_pos (u := fun t => t) (U := fun _ => 1) rfl
    (fun t _ => hasDerivAt_id' t) (fun _ _ => one_pos)

/-- A constant family: the first zero `2` of `t - t²/2` is its own limit. -/
example : Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds 2) :=
  tendsto_const_nhds

end MathlibExtTest.Analysis.ODE.FirstZeroLimit
