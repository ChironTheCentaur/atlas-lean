/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D

/-!
# Axiom Verification for `NearConstantGaugeFix3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D.gauge_with_error_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D.gauge_with_error_fix

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D.collarRegularity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D.collarRegularity

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D.log_stability_fix_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D.log_stability_fix_uncond
