/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3R4Reduce3D

/-!
# Tests for the χ⁽³⁾ R4 reduction (`lemmaT2_of_core`)

Axiom guards for the rotation and scaling step, and `lemmaT2_of_core` checked against the frozen
`reduceStmt : lemmaT2CoreStmt → lemmaT2Stmt`.
-/

open MathlibExt.Analysis.Scattering.Chi3R4

set_option linter.style.longLine false

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.isFrame_frameR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isFrame_frameR

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.colOrtho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms colOrtho

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.sum_norm_sq_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_pull

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.symT_eq_qF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms symT_eq_qF

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.qF_toStd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms qF_toStd

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.symT_toStd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms symT_toStd

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.pull4_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pull4_apply

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.isSymJL_pull4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isSymJL_pull4

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.frobSq_pull4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frobSq_pull4

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.isMaxData_waveR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isMaxData_waveR

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.nsq_waveR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nsq_waveR

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.freqK_waveR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms freqK_waveR

/--
info: 'MathlibExt.Analysis.Scattering.Chi3R4.lemmaT2_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaT2_of_core

/-- The reduction, in exactly the frozen form. -/
example : reduceStmt := lemmaT2_of_core

/-- `reduceStmt` is the frozen implication. -/
example : reduceStmt = (lemmaT2CoreStmt → lemmaT2Stmt) := rfl
