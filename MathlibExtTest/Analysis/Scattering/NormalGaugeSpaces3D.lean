/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D

/-!
# Tests for `NormalGaugeSpaces3D` (the spaces `𝒳`, `𝒴` of the normal-gauge estimate, W6a)
-/

namespace MathlibExtTest.Analysis.Scattering.NormalGaugeSpaces3D

open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D

/-- The weights at `F = 1`, `ν = 0`: `ρ = 1`, so all three `𝒳` weights are `1`. -/
example : rho 1 0 = 1 := by
  simp [rho, xiSq, MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.zetaSq]

/-- `ρ ≤ 1` everywhere (`𝒳 ⊃ H⁰` componentwise is the easy direction). -/
example (ν : MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.E3) : rho 2 ν ≤ 1 :=
  rho_le_one two_pos ν

/-- Plain-sum equivalence at `F = 1` is an equality of both bounds. -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (1 : ℝ) ^ 2 * a + b ≤ max 1 ((1 : ℝ) ^ 2) * (a + b) :=
  (graph_one_equiv 1 ha hb).2

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.hm1Meas_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hm1Meas_eq

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.graph_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms graph_one

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.graph_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms graph_two

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.graph_one_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms graph_one_equiv

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.graph_two_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms graph_two_equiv

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.norm_sq_XSp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_XSp

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.norm_sq_YSp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_YSp

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.norm_sq_toX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_toX

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.fourier_transportOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_transportOp

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.energy_identity_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_identity_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.energy_identity_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_identity_box

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.integral_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_mul_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.integral_le_of_wt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_le_of_wt_le

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.memLp_of_wt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_of_wt_le

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.not_rho_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_rho_lower

/--
info: 'MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.not_xiSq_lower_F_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_xiSq_lower_F_zero

end MathlibExtTest.Analysis.Scattering.NormalGaugeSpaces3D
