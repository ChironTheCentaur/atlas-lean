/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantLogStability3D

/-!
# Axiom Verification for `NearConstantLogStability3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.log_stability_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.log_stability_uncond

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.elliptic_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.elliptic_scalar

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.bilin_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.bilin_smul_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.continuous_one_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.continuous_one_add_smul

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.gapLe_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.gapLe_scalar

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.isAnisoElliptic_one'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.isAnisoElliptic_one'

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.ball_subset_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.ball_subset_box

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.hypotheses_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.hypotheses_nonvacuous

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStability3D.log_stability_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStability3D.log_stability_example
