/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantBootstrap3D

/-!
# Axiom Verification for `NearConstantBootstrap3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.integrable_fourier_of_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.integrable_fourier_of_hat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.inversion_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.inversion_hat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.ew_sub_freq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.ew_sub_freq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.hat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.hat_mul

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.norm_hat_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.norm_hat_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.wt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.wt_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.continuous_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.continuous_wt

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.wt_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.wt_add_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.lintegral_wt_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.lintegral_wt_lt_top

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.bootstrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.bootstrap

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.isWeakDivFree_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.isWeakDivFree_const

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.lintegral_grad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantBootstrap3D.lintegral_grad_le
