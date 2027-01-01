/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.PolarBoxRhoScale3D

/-! Tests for `PolarBoxRhoScale3D`: statement shape with the constant `2`, axioms. -/

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet BoxScalar)
open MathlibExt.Analysis.Scattering.PolarBoxRhoScale3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The constant is `2`, and the bound is `2 x_j L` with nothing else. -/
example {r d η L : ℝ} {c Z : E3} (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hZ : Z ∈ boxSet L) :
    |ρc r d η c / ρc r d η (polarBox r d η c Z) - 1| ≤ 2 * xc r d η c * L :=
  abs_rho_ratio_sub_one_le hb hZ

/-- At the centre (`Z = 0`) the ratio is exactly `1`. -/
example {r d η : ℝ} {c : E3} (hρ : ρc r d η c ≠ 0) :
    ρc r d η c / ρc r d η (polarBox r d η c 0) = 1 := by
  rw [MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.polarBox_at_zero, div_self hρ]

/-- info: 'MathlibExt.Analysis.Scattering.PolarBoxRhoScale3D.abs_rho_ratio_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms abs_rho_ratio_sub_one_le

/-- info: 'MathlibExt.Analysis.Scattering.PolarBoxRhoScale3D.family_rho_ratio_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms family_rho_ratio_le
