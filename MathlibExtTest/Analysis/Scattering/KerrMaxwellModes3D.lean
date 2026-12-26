/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellModes3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrMaxwellModes3D`

Axiom guards for the PEC mode identity (rung R2, Part B of the Kerr-Maxwell line), and an `rfl`
twin tying `pecMode` to the kernel of R0's `pecCoeff`.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.curlG_curlG_pecMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlG_curlG_pecMode

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.pecMode_tan_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pecMode_tan_zero

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.pecCoeff_curlW_curlW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pecCoeff_curlW_curlW

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.pecCoeff_maxwell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pecCoeff_maxwell

example (l : Fin 3) (n : Fin 3 → ℤ) (x : R3) : pecMode l n x l =
    ((∏ i, (if i = l then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ) := by
  simp only [pecMode, ↓reduceIte]
