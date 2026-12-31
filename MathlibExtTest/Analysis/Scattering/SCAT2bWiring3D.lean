/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SCAT2bWiring3D

/-! Axiom guards for `SCAT2bWiring3D`. -/

open MathlibExt.Analysis.Scattering.SCAT2bWiring3D

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.differentiableAt_frozenNormalKernel'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differentiableAt_frozenNormalKernel

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.measurable_frozenNormalKernel'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_frozenNormalKernel

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.frozenKernel_frozenNormal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenKernel_frozenNormal

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.frozenNormal_commutator_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenNormal_commutator_bound

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.frozenStarOp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenStarOp

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.inner_entry_op'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_entry_op

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.entryT_op_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms entryT_op_ae

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.weak_entry_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weak_entry_le

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.norm_scatNormalMatSym_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_scatNormalMatSym_le

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.transpose_entry_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transpose_entry_eq

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.frozenEntry_l2_h1'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenEntry_l2_h1

/--
info: 'MathlibExt.Analysis.Scattering.SCAT2bWiring3D.frozenEntry_h1'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenEntry_h1

