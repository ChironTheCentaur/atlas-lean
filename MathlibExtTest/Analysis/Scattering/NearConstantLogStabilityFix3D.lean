/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D

/-!
# Axiom Verification for `NearConstantLogStabilityFix3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D.rpow18_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D.rpow18_facts

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D.log_stability_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D.log_stability_fix
