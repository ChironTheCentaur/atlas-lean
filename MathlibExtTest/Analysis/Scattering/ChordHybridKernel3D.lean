/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordHybridKernel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordHybridKernel3D`

* Axiom guards for every theorem of the module.
-/

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.integrableOn_inv_sq_ball'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.integrableOn_inv_sq_ball

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.abs_integral_le_of_inv_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.abs_integral_le_of_inv_sq

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.integral_sum_swap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.integral_sum_swap

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.isOpen_offDiag'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.isOpen_offDiag

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.kerFac_of_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.kerFac_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.kerFac_of_notMem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.kerFac_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.measurable_kerFac'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.measurable_kerFac

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.stronglyMeasurable_kerInt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.stronglyMeasurable_kerInt

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.abs_kerInt_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.abs_kerInt_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.kernel_eq_kerInt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.kernel_eq_kerInt

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.direction_integral_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.direction_integral_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.continuous_capDepth'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.continuous_capDepth

/--
info: 'MathlibExt.Analysis.Scattering.ChordHybridKernel3D.hybridCapForm_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordHybridKernel3D.hybridCapForm_eq
