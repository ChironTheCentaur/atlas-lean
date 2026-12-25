/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantStability3D

/-!
# Axiom Verification for `NearConstantStability3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.GaugeWithError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.GaugeWithError

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.integral_norm_sq_split3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.integral_norm_sq_split3

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.toReal_eLpNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.toReal_eLpNorm_sq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.norm_sq_hatH_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.norm_sq_hatH_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.norm_hatH_le_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.norm_hatH_le_mid

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.pow_three_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.pow_three_le_exp

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.sq_add_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.sq_add_le_two

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.eps_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.eps_term_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.stability_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.stability_core

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.boxSetND_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.boxSetND_mono

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.elliptic_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.elliptic_one_add

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantStability3D.log_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantStability3D.log_stability
