/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchFarBox3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchFarBox3D`

Non-vacuity: `far_sub_le` at `t = x = 2⁻¹⁰`, `R = t^{−2/5} = 16`, `d = 20`, `a = 1`,
`c = 1/4`, `A = 1`, with `k = e^{−d}` and `K = 0` (so `x R⁵ = 2¹⁰ ≥ 1`).
-/

namespace MathlibExtTest.LaunchFarBox3D

open MathlibExt.Analysis.Scattering.LaunchFarBox3D
open Real

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFarBox3D.far_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms far_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFarBox3D.far_norm_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms far_norm_sub_le

/-- **`far_sub_le` at a far box pair.** -/
example : |rexp (-(1 * 20)) - 0| ≤
    2 * 1 * (24 / (1 - 2 * (1 / 4)) ^ 4) * (1 / 1024) * 20 * rexp (-(2 * (1 / 4) * 20)) :=
  far_sub_le (R := 16) (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp; positivity)

end MathlibExtTest.LaunchFarBox3D
