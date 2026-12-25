/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncRigidityWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncRigidityWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.one_add_sq_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_add_sq_pos

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.wf_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wf_pos

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.contDiff_wf' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_wf

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.analyticAt_wf' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_wf

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.hasDerivAt_wf_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_wf_zero

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.mk_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mk_apply

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.inner_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_mk

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.mk_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mk_comp

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.mk_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mk_one

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.isCometric_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_mk

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.contDiff_wf0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_wf0

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.isCometric_wG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_wG

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.isCometric_wg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_wg

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.wg_comp_wG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wg_comp_wG

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.wG_e0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wG_e0

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.metricHam_wG_e0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricHam_wG_e0

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.hamField_wG_e0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hamField_wG_e0

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.metricFlow_wG_line' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricFlow_wG_line

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.norm_add_e0_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_add_e0_le

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.bncNorm_wG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncNorm_wG

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.bncMap_wG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncMap_wG

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.fderiv_bncMap_wG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_bncMap_wG

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.chartTan_wg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chartTan_wg

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.chartTan_wg_box' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chartTan_wg_box

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.dNor_wH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dNor_wH

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.wH_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wH_convex

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.analyticAt_wH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_wH

/--
info: 'MathlibExt.Analysis.Scattering.BncRigidityWitness3D.rigidity_hypotheses_witness' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rigidity_hypotheses_witness
