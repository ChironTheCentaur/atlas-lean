/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellChordWindowBand3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellChordWindowBand3D`
-/

namespace MathlibExtTest.ShellChordWindowBand3D

open Set MathlibExt.Analysis.Scattering.ShellChordWindowBand3D

/-- The lower band on the parabola `φ t = t² - t + 1` (`φ′(0) = -1`, `φ″ = 2`, minimum `3/4` at
`t = 1/2`): with `a = 1`, `m = 2` the dip bound `a²/m = 1/2` keeps `φ ≥ lo = 1/4` while `φ < 2`. -/
example : ∀ t, 0 ≤ t → (∀ s, 0 ≤ s → s ≤ t → s ^ 2 - s + 1 < 2) → (1 / 4 : ℝ) ≤ t ^ 2 - t + 1 :=
  band_fwd (φ := fun t => t ^ 2 - t + 1) (φ' := fun t => 2 * t - 1) (φ'' := fun _ => 2)
    (hi := 2) (δ := 1) (m := 2) (a := 1) (by norm_num) (by norm_num) le_rfl
    (fun t => by
      have := ((hasDerivAt_id t).pow 2).sub (hasDerivAt_id t) |>.add_const 1
      convert this using 1
      · ext x; simp
      · simp)
    (fun t => by
      have := ((hasDerivAt_id t).const_mul 2).sub_const 1
      convert this using 1 <;> simp)
    (fun _ _ _ _ => le_rfl) (by norm_num) (by norm_num)

/-- Control (the dip bound is sharp in kind): the same parabola goes below `lo = 0.8 > 3/4`, so the
launch condition `lo + a²/m < φ 0` (here `0.8 + 1/2 < 1` is false) cannot be dropped. -/
example : (3 / 4 : ℝ) < 0.8 ∧ ¬ ((0.8 : ℝ) + 1 ^ 2 / 2 < 1) := by norm_num

/-- The hitting time of the level `1` by `f (p, t) = t` is `1`. -/
example : hitTime (fun q : Unit × ℝ => q.2) 1 () = 1 := by
  have h := hitTime_eq (f := fun q : Unit × ℝ => q.2) (c := 1) (p := ()) continuous_snd
    ⟨1, zero_le_one, le_rfl⟩ (by norm_num)
  simpa using h

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.band_fwd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_fwd

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.exit_of_sphereForm_launch' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exit_of_sphereForm_launch

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.speed_floor_of_chr' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms speed_floor_of_chr

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.measurable_shellWindow' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurable_shellWindow

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellWindow_chord' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shellWindow_chord

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellEnds_width' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shellEnds_width

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellWindow_mul_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shellWindow_mul_eq

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellWindow_mul_eq_real' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shellWindow_mul_eq_real

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.exit_of_sphereForm_slope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exit_of_sphereForm_slope


/-! Axiom guards for the remaining theorems (#1785 review nit). -/

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.sphere_conv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.sphere_conv

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.exit_of_sphereForm_outward'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.exit_of_sphereForm_outward

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hasDerivAt_energy'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hasDerivAt_energy

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.energy_const'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.energy_const

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.speed_floor_at'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.speed_floor_at

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.speed_floor_on'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.speed_floor_on

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.speed_floor'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.speed_floor

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.isClosed_hitSet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.isClosed_hitSet

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.bddBelow_hitSet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.bddBelow_hitSet

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_mem

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.lt_of_lt_hitTime'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.lt_of_lt_hitTime

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_le_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_le_iff

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_eq

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_lt_hitTime'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.hitTime_lt_hitTime

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.measurable_hitTime'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.measurable_hitTime

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.deriv_nonneg_at_hitTime'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.deriv_nonneg_at_hitTime

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.continuous_fwdR'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.continuous_fwdR

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.continuous_bwdR'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.continuous_bwdR

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellEnds_order'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellEnds_order

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellWindow_outside'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.shellWindow_outside

/--
info: 'MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.width_floor'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellChordWindowBand3D.width_floor

end MathlibExtTest.ShellChordWindowBand3D
