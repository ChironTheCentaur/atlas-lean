/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScaledConeSchur3D

/-!
# Tests for `ScaledConeSchur3D` (`BR-11d-2`, piece Q1)

Values of the ratio `r_h(w) = ‖w‖² / q_h(w)`: it is `1` at `h = 1` (no scaling), and `1 / h` on
the normal axis `e₂`, which lies outside every slope cone, so the cone hypothesis is what makes the
bound `r_h ≤ s` uniform in `h`. The kernel identity at the normal axis. Axiom guards.
-/

open MathlibExt.Analysis.Scattering.ScaledConeSchur3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The normal axis. -/
noncomputable def e₂ : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

lemma norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

lemma e₂_apply2 : e₂ 2 = 1 := by simp [e₂]

/-- At `h = 1` the ratio is `1`. -/
example {w : E3} (hw : w ≠ 0) : coneRatio 1 w = 1 := by
  have : ‖w‖ ^ 2 ≠ 0 := by positivity
  simp [coneRatio, scaledSq, this]

/-- On the normal axis the ratio is `1 / h`: unbounded as `h → 0`. -/
theorem coneRatio_e₂ (h : ℝ) : coneRatio h e₂ = h⁻¹ := by
  rw [coneRatio, scaledSq, norm_e₂, e₂_apply2]; ring_nf

/-- The normal axis is in no slope cone. -/
theorem e₂_not_inCone (s : ℝ) : ¬ InCone s e₂ := by
  rw [InCone, norm_e₂, e₂_apply2]; norm_num

/-- `‖Λ_h e₂‖ = h`, as the kernel identity says (`h⁻¹ · h⁻¹ · 1 = h⁻²`). -/
example {h : ℝ} (hh : 0 < h) : (‖scaleMap h e₂‖ ^ 2)⁻¹ = (h ^ 2)⁻¹ := by
  rw [inv_norm_scaleMap_sq hh (by simp [e₂]), coneRatio_e₂ h, norm_e₂]; ring

/-- At `h = 1/2` the off-cone ratio is `2`: no `s < 2` bounds it. -/
theorem coneRatio_half_e₂ : coneRatio (1 / 2) e₂ = 2 := by
  rw [coneRatio_e₂]; norm_num

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.offDiagAmplitude_coneAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiagAmplitude_coneAmp

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.abs_re_inner_le_coneAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_re_inner_le_coneAmp

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.ConeAmp.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ConeAmp.mul

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.inv_norm_scaleMap_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_norm_scaleMap_sq
