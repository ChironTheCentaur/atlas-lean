/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D

/-!
# Tests for `GaugeCoeffToBox3D` (box-chart coefficients of the true `d_F`, `δ_F`)
-/

open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (alphaF betaF)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (modelΓ)

/-! ## Entries of the model, by hand (`dScatCurved`: `(d_F a)₀ = -z a₀`, `(d_F a)₁ = 2 a₁ a₀ + …`) -/

/-- The `(00, 0)` zero-order entry is the conjugation term `-F`. -/
example (F a₁ a₂ b : ℝ) : dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) none 0 0 = -F := by
  simp [dsCoefG, stdC, kd, modelΓ, MathlibExt.Analysis.Scattering.ScatTensorDefs3D.bendMat, MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symIdx,
    MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symCoef]
  ring

/-- The `(11, 0)` zero-order entry is the bend `2 a₁` (from `Γ 0 1 1 = -2 a₁`). -/
example (F a₁ a₂ b : ℝ) : dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) none 1 0 = 2 * a₁ := by
  simp [dsCoefG, stdC, kd, modelΓ, MathlibExt.Analysis.Scattering.ScatTensorDefs3D.bendMat,
    MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symIdx,
    MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symCoef]
  ring

/-- The `∂₀` coefficient of the `(00, 0)` entry is `1`. -/
example (F a₁ a₂ b : ℝ) : dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) (some 0) 0 0 = 1 := by
  simp [dsCoefG, stdE, kd, MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symIdx,
    MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symCoef]
  norm_num

/-- The model identity used at one entry. -/
example (F a₁ a₂ b : ℝ) (Z) :
    alphaF F a₁ a₂ b none 1 0 Z = ((2 * a₁ : ℝ) : ℂ) := by
  rw [← dsCoefR_model F a₁ a₂ b none 1 0 Z]
  congr 1
  simp [dsCoefG, stdC, kd, modelΓ, MathlibExt.Analysis.Scattering.ScatTensorDefs3D.bendMat,
    MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symIdx,
    MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symCoef]
  ring

/-! ## Controls: a zero deviation gives zero coefficients; a unit frame deviation does not -/

example (o k l Z) : dsCoef (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ _ => 0) o k l Z = 0 := by
  rcases o with _ | m <;> simp [dsCoef, dsCoefG]

/-- A unit deviation of `V₀`'s `∂₀` component shows up as the `∂₀` coefficient of `(00, 0)`: the
deviation bounds are not vacuous. -/
example : dsCoefR (fun i m => kd i 0 * kd m 0) (fun _ => 0) (fun _ _ _ => 0) (some 0) 0 0 = 1 := by
  simp [dsCoefG, kd, MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symIdx,
    MathlibExt.Analysis.Scattering.ScatTensorDefs3D.symCoef]
  norm_num

/-! ## Axioms -/

/--
info: 'MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D.dsCoefR_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsCoefR_model

/--
info: 'MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D.betaOf_alphaF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms betaOf_alphaF

/--
info: 'MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D.betaOf_true_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms betaOf_true_eq

/--
info: 'MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D.gaugeCoeffToBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeCoeffToBox

/--
info: 'MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D.h1_locErr_le_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_locErr_le_box
