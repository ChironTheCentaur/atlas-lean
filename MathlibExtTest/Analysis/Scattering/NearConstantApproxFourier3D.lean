/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D

/-!
# Axiom Verification for `NearConstantApproxFourier3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.FrameValuesLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.FrameValuesLe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.frame_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.frame_core

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.entries_le_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.entries_le_of_frames

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.norm_le_of_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.norm_le_of_sum_sq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.entries_le_of_frames_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D.entries_le_of_frames_div
