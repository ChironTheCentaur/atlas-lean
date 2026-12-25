/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeError3D

/-!
# Axiom Verification for `NearConstantGaugeError3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.contDiff_coordFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.contDiff_coordFn

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.pos_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.pos_succ

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.dirCorr_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.dirCorr_mem

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.dirCoord_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.dirCoord_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.gradNorm_dirCoord_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeError3D.gradNorm_dirCoord_le
