/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeFixNeeded3D

/-!
# Axiom Verification for `NearConstantGaugeFixNeeded3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeFixNeeded3D.log_stability_fix_needs_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeFixNeeded3D.log_stability_fix_needs_gauge
