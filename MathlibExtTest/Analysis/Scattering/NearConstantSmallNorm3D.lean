/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D

/-!
# Axiom Verification for `NearConstantSmallNorm3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.nonneg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.mono

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.abs_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.add

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.neg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.mul

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.inv_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.inv_one_add

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.comp

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.Small.decay

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.nonneg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.mono

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.add

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.transpose

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.mul

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.det_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.det_one_add

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.MSmall.sandwich

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.norm_iteratedFDeriv_id_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.norm_iteratedFDeriv_id_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.norm_iteratedFDeriv_inverse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D.norm_iteratedFDeriv_inverse_le
