/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12SourceOps3D

open MathlibExt.Analysis.Scattering.W12SourceOps3D

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.integral_norm_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.norm_kerOp_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kerOp_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.coeFn_kerOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_kerOp

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.coeFn_extOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_extOp

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.coeFn_extDOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_extDOp

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.inner_opOfForm₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_opOfForm₂

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.coefForm₂_eq_integral_of_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coefForm₂_eq_integral_of_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.inner_opSrc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inner_opSrc

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.opT_eq_opSrc_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opT_eq_opSrc_iff

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceOps3D.exists_realiseMaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_realiseMaps

/-- The circle measure is a probability measure. -/
example : MeasureTheory.IsProbabilityMeasure circleMeasure := inferInstance
