/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwistedBoxFourier3D

/-!
# Axiom Verification for `TwistedBoxFourier3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.boxToTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.boxToTorus

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.boxToTorus_torusToBoxND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.boxToTorus_torusToBoxND

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.coeff_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.coeff_torus

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.conj_half_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.conj_half_mul

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.continuous_boxToTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.continuous_boxToTorus

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.continuous_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.continuous_ew

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.ew_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.ew_add

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.ew_kv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.ew_kv

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.ew_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.ew_neg

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.exists_synth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.exists_synth

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.fderiv_ew'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.fderiv_ew'

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.hasSum_inner_tw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.hasSum_inner_tw

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.inner_torusToBoxND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.inner_torusToBoxND

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.integral_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.integral_box

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.integral_box'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.integral_box'

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.integral_ew_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.integral_ew_fderiv

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.kv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.kv

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.map_boxToTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.map_boxToTorus

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.memLp_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.memLp_torus

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.modeVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.modeVec_eq

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.norm_ew_kv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.norm_ew_kv

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.norm_sq_le_symbol'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.norm_sq_le_symbol'

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.sq_le_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.sq_le_symbol

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.symbol_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.symbol_bound

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.symbol_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.symbol_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.torusToBoxND_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TwistedBoxFourier3D.torusToBoxND_mem
