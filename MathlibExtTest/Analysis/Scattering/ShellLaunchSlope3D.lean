/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellLaunchSlope3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellLaunchSlope3D`
-/

namespace MathlibExtTest.ShellLaunchSlope3D

open MathlibExt.Analysis.Scattering.ShellLaunchSlope3D
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeightCut)

/-- The thinness at `τlo = 0`, `ρ = κ = s = K = 1`, `C₁ = 0`: `min (1/2) (1/8) = 1/8`. -/
example : slopeCollarδ 0 1 1 0 1 1 = 1 / 8 := by norm_num [slopeCollarδ]

/-- At `h = 1/8` both launch conditions hold for the slope `η = √h`, with launch radius `1`. -/
example : 1 * √(1 / 8 : ℝ) ≤ 1 * √(1 / (2 * (0 + 1))) ∧
    (0 : ℝ) ^ 2 + 4 * (1 * √(1 / 8 : ℝ)) ^ 2 / (1 * 1 ^ 2) < 1 :=
  slope_conds_of_le (τlo := 0) (ρ := 1) (κ := 1) (C₁ := 0) (s := 1) (K := 1) (h := 1 / 8) (N := 1)
    one_pos le_rfl one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [slopeCollarδ])

/-- Control (the standard frame): at `z = (0, 1, 0)`, `λ = θ = 0`, height `1/4`, the slope `1`
beats `K √h = 1/2` for `K = 1`, although the cut keeps the launch. -/
example {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ0 : ζ 0 = 1) (κ : ℝ) :
    ¬ |inner ℝ (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0])| ≤
      1 * √(1 / 4 : ℝ) *
        ‖(WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0] : EuclideanSpace ℝ (Fin 3))‖ := by
  have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (standardFrame_slope_control (F := F) (S := S) (χ := χ) (κ := κ) hζ0 one_pos
    (by rw [h4]; norm_num)).2.2.2

/-- The cut kept the launch above: its weight at `λ = 0` is the uncut one at every height. -/
example {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ0 : ζ 0 = 1) (h κ : ℝ) :
    ownBendWeightCut F S χ ζ h κ 0 =
      MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeight F S χ κ 0 :=
  (standardFrame_slope_control (h := h) (K := 0) hζ0 one_pos (by simp)).1

end MathlibExtTest.ShellLaunchSlope3D

/-! Axiom guards. -/

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.exits_of_slope'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.exits_of_slope

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.windowExits_of_cut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.windowExits_of_cut

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.windowExits_of_cut₁'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.windowExits_of_cut₁

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slope_of_cut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slope_of_cut

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.standardFrame_slope_control'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.standardFrame_slope_control

/-! Axiom guards for the remaining theorems (#1785 review nit). -/

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slopeCollarδ_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slopeCollarδ_pos

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slope_conds_of_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slope_conds_of_le

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slope_of_cut₁'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.slope_of_cut₁

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.sqrt_slope_le_of_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlope3D.sqrt_slope_le_of_le
