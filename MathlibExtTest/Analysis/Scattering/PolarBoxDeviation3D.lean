/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PolarBoxDeviation3D

/-!
# Tests for `PolarBoxDeviation3D` (tensor rigidity 4f, C2)
-/

namespace MathlibExtTest.Analysis.Scattering.PolarBoxDeviation3D

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D

/-- Non-vacuity of the box hypotheses: `ρ_j = 2`, `x_j = 1/10`, `L = 1`. -/
example : BoxScalar 2 (1 / 10) 1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The (b') inverse is a right inverse of `diag(a t², t, t)`. -/
example (V : E3) : boxLinA (1 / 2) 3 (boxLinInvA (1 / 2) 3 V) = V :=
  boxLinA_boxLinInvA (by norm_num) (by norm_num) V

/-- The bounds are `O(x_j)`: at `x_j = 1/10`, `L = 1`, the frame bound is `1`. -/
example : (10 : ℝ) * (1 / 10) * 1 = 1 := by norm_num

/-- At the box centre the frame deviations vanish. -/
example (p t : ℝ) (ht : t ≠ 0) : g11 p t 0 = 0 ∧ g00 p t 0 = 0 := by
  simp [g11, g00, Xh, ht]

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.chain_dsF_G' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_dsF_G

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.chain_dsF_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_dsF_A

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.chain_dsF_dev_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_dsF_dev_A

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.boxLinA_boxLinInvA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxLinA_boxLinInvA

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.cut_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cut_bounds

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.Γp_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Γp_shape

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.devEA_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms devEA_polar

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.devCA_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms devCA_polar

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.abs_devΓA_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_devΓA_polar

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.norm_fderiv_devΓA_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_devΓA_polar

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData.cut_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.cut_C1

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData.gaugeCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.gaugeCoeff

end MathlibExtTest.Analysis.Scattering.PolarBoxDeviation3D
