/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxCutoffMul3D

open MathlibExt.Analysis.Scattering.BoxCutoffMul3D

/--
info: 'MathlibExt.Analysis.Scattering.BoxCutoffMul3D.norm_cutVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutVec_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxCutoffMul3D.cutVec_jet4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cutVec_jet4

/--
info: 'MathlibExt.Analysis.Scattering.BoxCutoffMul3D.cutLp_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cutLp_mem

/--
info: 'MathlibExt.Analysis.Scattering.BoxCutoffMul3D.dist_cutH1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dist_cutH1_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxCutoffMul3D.cutH1_embH1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cutH1_embH1

/--
info: 'MathlibExt.Analysis.Scattering.BoxCutoffMul3D.cutH1_mem_H10Box3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutH1_mem_H10Box3

/--
info: 'MathlibExt.Analysis.Scattering.BoxCutoffMul3D.cutH1_mem_H10Box3_of_vanishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutH1_mem_H10Box3_of_vanishes
