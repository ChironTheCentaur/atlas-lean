/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShrinkingBallChain3D

/-! Axiom checks for `ShrinkingBallChain3D` (SS1: shrinking-ball chain towards a flat boundary). -/

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.harmonic_chain_var' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.harmonic_chain_var

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.normal_chain_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.normal_chain_step

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.harmonic_normal_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.harmonic_normal_chain

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.depthExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.depthExponent_pos

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.chainExponent_pow_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.chainExponent_pow_ge

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.depth_depthSteps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.depth_depthSteps

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.start_depth_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.start_depth_mem

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.rpow_mono_exponent_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.rpow_mono_exponent_of_le

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.harmonic_depth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ShrinkingBallChain3D.harmonic_depth_bound
