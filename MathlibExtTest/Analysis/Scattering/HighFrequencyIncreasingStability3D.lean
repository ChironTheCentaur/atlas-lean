/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D

/-!
# Axiom-Guard Tests for `HighFrequencyIncreasingStability3D` (AH6)

Verifies that every headline theorem in
`MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D` depends strictly on the
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.norm_spectralProj_ewaldBall_sub_le_of_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.norm_spectralProj_ewaldBall_sub_le_of_physical

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.norm_sub_spectralProj_ewaldBall_le_of_sobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.norm_sub_spectralProj_ewaldBall_le_of_sobolev

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.highFreq_born_sobolev_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.highFreq_born_sobolev_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.tendsto_highFreq_bound_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.tendsto_highFreq_bound_zero

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.ewald_visibility_of_sobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.ewald_visibility_of_sobolev

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.schrodinger_born_highFreq_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.schrodinger_born_highFreq_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.schrodinger_optFreq_holder_collapse_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.schrodinger_optFreq_holder_collapse_3D

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.schrodinger_nonlinear_highFreq_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.schrodinger_nonlinear_highFreq_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.hybrid_global_highFreq_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.hybrid_global_highFreq_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.highFreq_sobolev_Hs_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.highFreq_sobolev_Hs_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.tendsto_highFreq_Hs_tail_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.tendsto_highFreq_Hs_tail_zero

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.high_frequency_increasing_stability_closed_form_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D.high_frequency_increasing_stability_closed_form_capstone
