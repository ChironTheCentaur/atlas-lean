/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticQHolder3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticQHolder3D`

Axiom guards for Piece Q3D-1 (`ms9/Q3_SPLIT.md`), the two statements restated as frozen, and the
interpolation at a concrete exponent (`p = 6`, `θ = 1/2`).
-/

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D.norm_integral_magPart_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_magPart_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D.eLpNorm_three_le_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_three_le_interp

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The frozen Hölder statement. -/
example {P₁ P₂ : MagPot} {f₁ f₂ : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hf₁ : MemLp f₁ 6 μB) (hf₂ : MemLp f₂ 6 μB)
    (hD₁ : ∀ j, MemLp (Df₁ j) 2 μB) (hD₂ : ∀ j, MemLp (Df₂ j) 2 μB) :
    Integrable (magPart P₁ P₂ f₁ Df₁ f₂ Df₂) μB ∧
    ‖∫ x, magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB‖ₑ ≤
      ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 μB *
        ((eLpNorm f₁ 6 μB * eLpNorm (Df₂ j) 2 μB + eLpNorm f₂ 6 μB * eLpNorm (Df₁ j) 2 μB) +
          eLpNorm (fun x => (P₁.A j x : ℂ) + P₂.A j x) 3 μB *
            (eLpNorm f₁ 6 μB * eLpNorm f₂ 6 μB)) :=
  norm_integral_magPart_le hA₁ hA₂ hf₁ hf₂ hD₁ hD₂

/-- The frozen interpolation statement. -/
example {μ : Measure R3} {f : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    {p θ : ℝ} (hp : 3 < p) (hθ : θ = (1 / 3 - 1 / p) / (1 / 2 - 1 / p)) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ θ * eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ) :=
  eLpNorm_three_le_interp hf hp hθ

/-- At `p = 6` the exponent is `θ = 1/2`: `‖f‖₃ ≤ ‖f‖₂^{1/2} ‖f‖₆^{1/2}`. -/
example {μ : Measure R3} {f : R3 → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (1 / 2 : ℝ) * eLpNorm f 6 μ ^ (1 / 2 : ℝ) := by
  have h := eLpNorm_three_le_interp hf (p := 6) (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [show ENNReal.ofReal 6 = 6 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h
