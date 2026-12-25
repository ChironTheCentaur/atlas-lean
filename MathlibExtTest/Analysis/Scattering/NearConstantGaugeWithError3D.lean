/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D

/-!
# Axiom Verification for `NearConstantGaugeWithError3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D.GaugeWithError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D.GaugeWithError

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D.gaugeWithError_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D.gaugeWithError_of

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D.gaugeWithError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D.gaugeWithError
