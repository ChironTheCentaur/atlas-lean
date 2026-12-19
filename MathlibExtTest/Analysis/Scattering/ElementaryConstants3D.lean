/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryConstants3D

/-!
# Elementary closed-form constants for the 3D explicit resolvent bound: axiom checks
-/

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.integral_fun_norm_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.integral_fun_norm_R2

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.setIntegral_Ioi_le_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.setIntegral_Ioi_le_of_split

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.nearDens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.nearDens

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens₂

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.two_pi_mul_lt_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.two_pi_mul_lt_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.two_pi_mul_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.two_pi_mul_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.nearDens_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.nearDens_integral

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.tendsto_farSqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.tendsto_farSqrt

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.hasDerivAt_farSqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.hasDerivAt_farSqrt

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens_integral

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens₂_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.farDens₂_integral

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_helmholtzBoundRadial_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_helmholtzBoundRadial_near

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_helmholtzBoundRadial_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_helmholtzBoundRadial_far

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_weighted_helmholtzBoundRadial_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_weighted_helmholtzBoundRadial_near

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_weighted_helmholtzBoundRadial_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.mul_weighted_helmholtzBoundRadial_far

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.integral_helmholtzBoundRadial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.integral_helmholtzBoundRadial_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.integral_weighted_helmholtzBoundRadial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.integral_weighted_helmholtzBoundRadial_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW0

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW1

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD0

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD1

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibW0_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibW0_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibW1_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibW1_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibD0_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibD0_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibD1_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.ibD1_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW0_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW0_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbW1_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD0_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD0_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemIbD1_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellP3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellP3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellQ3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellQ3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemCutK3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemCutK3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLogK3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLogK3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemAmpH3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemAmpH3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemPsiC3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemPsiC3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLowerConst3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLowerConst3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemResolventBound3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemResolventBound3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellM₁3D_one_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellM₁3D_one_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellM₂3D_one_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellM₂3D_one_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellP3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellP3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellQ3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemShellQ3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.shellP_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.shellP_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.shellQ_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.shellQ_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.cutK_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.cutK_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.cutK_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.cutK_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.logK_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.logK_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.ampH_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.ampH_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemAmpH3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemAmpH3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemPsiC3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemPsiC3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemPsiC3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemPsiC3D_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLowerConst3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLowerConst3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLowerConst3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemLowerConst3D_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemResolventBound3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemResolventBound3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.explicitResolventBound_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.explicitResolventBound_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.norm_lsResolvent_le_elem_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.norm_lsResolvent_le_elem_3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.ElemResolventBoundPassive3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.ElemResolventBoundPassive3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemResolventBoundPassive3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.elemResolventBoundPassive3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants3D.physical_diffraction_tomography_3D_rate_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants3D.physical_diffraction_tomography_3D_rate_elementary

/-! The rung `AG2` additions to `NoisyDualRunge3D` (checked here so that the existing
`NoisyDualRunge3D` test twin is unchanged). -/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellCutoff_eq_smoothRadialCutoff3DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellCutoff_eq_smoothRadialCutoff3DC

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellM₁_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellM₁_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellM₂_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellM₂_le_elem
