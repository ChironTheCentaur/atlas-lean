/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatKornGlobal3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatKornGlobal3D`
-/

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKornGlobal3D

/-- The relative variation of `x²/(s + x)` at a concrete pair. -/
example :
    |(21 / 20 : ℝ) ^ 2 / (2 + 21 / 20) - 1 ^ 2 / (2 + 1)| ≤ 4 * (1 / 20) * (1 ^ 2 / (2 + 1)) :=
  ratio_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The smallness condition for `δ = 1/34`. -/
example : 9 * (4 * (1 / 34 : ℝ)) ^ 2 ≤ 1 / 8 := by norm_num

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornGlobal3D.scat_korn_box'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_korn_box

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornGlobal3D.scat_korn_glob'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_korn_glob

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornGlobal3D.scat_korn_glob_loc'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_korn_glob_loc

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornGlobal3D.polar_box_korn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_box_korn

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornGlobal3D.witness_box'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_box

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornGlobal3D.witness_box_korn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_box_korn
