/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D`
-/

open MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D

/-- The witness chart satisfies the boundedness condition of N1. -/
example : ((1 : ℝ) + 1 / 10) ^ 2 <
    MathlibExt.Analysis.Scattering.PolarCapScatChart3D.s₀ 1 1 (1 / 10) ^ 2 + 1 ^ 2 * 1 ^ 2 :=
  witness_hc

/-- At `δ = 1/34` the relative frame error `4δ` meets `9κ² ≤ 1/8`, and the collar width
`ξ = 1/(136R)` gives `2R · 2ξ = 1/34`. -/
example (R : ℝ) (hR : 0 < R) : 2 * R * (2 * (1 / (136 * R))) = 1 / 34 := by
  field_simp; norm_num

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D.polar_Γs_uniform'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_Γs_uniform

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D.polar_box_korn_unif'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_box_korn_unif

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D.finite_boxes_meeting'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_boxes_meeting

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D.polar_korn_partition'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_korn_partition

/--
info: 'MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D.witness_korn_partition'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_korn_partition
