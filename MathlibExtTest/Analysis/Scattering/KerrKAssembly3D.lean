/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrKAssembly3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrKAssembly3D`

Axiom guards for the assembly (rung R4 of `kerr-k`), and the check that the proved theorem has
exactly the frozen statement `KerrStabThmKk` of rung R0.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.kerrStabThmKk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrStabThmKk

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms caseA

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms caseB

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.numericKk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms numericKk

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.lemmaS_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaS_im

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.norm_cf_diff_le_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cf_diff_le_im

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.int_sq_le_of_cf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms int_sq_le_of_cf

/-- The proved theorem is the frozen statement of R0, by name. -/
example : KerrStabThmKk := kerrStabThmKk
