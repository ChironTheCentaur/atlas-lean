/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D

open MeasureTheory
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.holderTriple_threeHalves_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holderTriple_threeHalves_six

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.norm_mulPot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mulPot_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.norm_cgoOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoOp_le

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.existsUnique_cgo_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_cgo_fixed

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.exists_split_small_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_split_small_bounded

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.exists_split_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_split_cgo

/--
info: 'MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D.existsUnique_cgo_of_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_cgo_of_half

/-- The smallness hypothesis is sharp: with `‖T‖ = 1` (here `T = id`), `u = f + T u` has no
solution for `f = 1`. -/
example : ¬ ∃ u : ℂ, u = 1 + ContinuousLinearMap.id ℂ ℂ u := by
  rintro ⟨u, hu⟩
  simp only [ContinuousLinearMap.id_apply] at hu
  have : (1 : ℂ) = 0 := by linear_combination -hu
  exact one_ne_zero this

/-- Every resolvent, even the zero one, admits the scale-invariant split. -/
example (q : L32) : ∃ q₁ q₂ : L32, ∃ M : ℝ, q = q₁ + q₂ ∧
    ‖(0 : L65 →L[ℂ] L6)‖ * ‖q₁‖ ≤ 1 / 2 ∧ ∀ᵐ x ∂volume, ‖q₂ x‖ ≤ M :=
  exists_split_cgo 0 q

/-- With `G = 0` the unique solution is the source itself. -/
example (q : L32) (f : L6) : f = f + (0 : L65 →L[ℂ] L6) (mulPot q f) := by simp
