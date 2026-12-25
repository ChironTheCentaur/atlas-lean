/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D

/-! Axiom checks for `SeparatePatchLogLogStability3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.EdgeGapDecay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.EdgeGapDecay

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.abs_gap_le_of_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.abs_gap_le_of_scale

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.edgeGapLe_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.edgeGapLe_mono

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.loglog_stability_of_edgeGapDecay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.loglog_stability_of_edgeGapDecay

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.tendsto_log_one_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.tendsto_log_one_div

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.tendsto_rpow_mul_exp_neg_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D.tendsto_rpow_mul_exp_neg_sqrt
