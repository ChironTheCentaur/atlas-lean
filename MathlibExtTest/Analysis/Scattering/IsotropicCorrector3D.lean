/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicCorrector3D

/-!
# Axiom Verification for `IsotropicCorrector3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.contDiff_pd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.contDiff_pd

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.fderiv_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.fderiv_ofReal_mul

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.contDiff_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.contDiff_ofReal_mul

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.integrable_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.integrable_mul_test

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.integrable_add'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.integrable_add'

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.integrable_sub'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.integrable_sub'

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.isWeakGrad_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.isWeakGrad_mul

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.weak_schrodinger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.weak_schrodinger

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.mode_bound_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.mode_bound_zero

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.schrodinger_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.schrodinger_estimate

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.memLp_mul_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.memLp_mul_ball

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.weighted_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.weighted_mono

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.norm_zeroTerm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.norm_zeroTerm_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.exists_linear_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.exists_linear_estimate

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.sum_norm_sq_fluxOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.sum_norm_sq_fluxOf_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.abs_entry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.abs_entry_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.memLp_fluxOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.memLp_fluxOf

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.exists_corrector_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.exists_corrector_estimate

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCorrector3D.isWeakDivFree_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCorrector3D.isWeakDivFree_of_local
