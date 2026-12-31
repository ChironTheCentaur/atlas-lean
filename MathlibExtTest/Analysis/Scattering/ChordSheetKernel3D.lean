/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordSheetKernel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordSheetKernel3D`

* Axiom guards for every theorem of the module.
-/

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.integrableOn_curvedKernel'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.integrableOn_curvedKernel

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.expPiece_of_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.expPiece_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.measurable_expPiece'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.measurable_expPiece

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.measurable_sheetWeight'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.measurable_sheetWeight

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.abs_sheetWeight_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.abs_sheetWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.sheetWeight_on_sphere'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.sheetWeight_on_sphere

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.sphere_sheets_eq_kernel'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.sphere_sheets_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.curvedKernel_sheetWeight'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.curvedKernel_sheetWeight

/--
info: 'MathlibExt.Analysis.Scattering.ChordSheetKernel3D.kernel_integral_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordSheetKernel3D.kernel_integral_eq
