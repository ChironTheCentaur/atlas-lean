/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchConeSheet3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchConeSheet3D`

Non-vacuity: `cone_sheet_sub_le` at a point of the near-axis cone, with every hypothesis
discharged. The bend is `a₁ = a₂ = 1`, `b = 0` (`κ = 1` on every unit direction, `K = 2`),
`δ = 1/4`, `Δ = (24, 1/2, 0)` (so `|Δ′| = 1/2 = 2δ` and `24δ = 6 ≤ |Δ|`), the launch `u` is the
frozen one, `F = S = χ₀ = 1`, `χ = 1`, `D = Q = 1`.
-/

namespace MathlibExtTest.LaunchConeSheet3D

open MathlibExt.Analysis.Scattering.LaunchConeSheet3D
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (frozenPsi)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeSheet3D.cone_sheet_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_sheet_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeSheet3D.abs_sheet_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_sheet_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeSheet3D.abs_weightConj_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_weightConj_le

/-- The test point. -/
noncomputable def Δc : E3 := !₂[24, 1 / 2, 0]

theorem Δc_apply : Δc 0 = 24 ∧ Δc 1 = 1 / 2 ∧ Δc 2 = 0 := by
  simp [Δc]

theorem sqrt_Δc : √(Δc 1 ^ 2 + Δc 2 ^ 2) = 1 / 2 := by
  obtain ⟨-, h1, h2⟩ := Δc_apply
  rw [h1, h2, show ((1 : ℝ) / 2) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem norm_Δc_ge : 24 ≤ ‖Δc‖ := by
  have h := PiLp.norm_apply_le Δc 0
  rw [Δc_apply.1, Real.norm_eq_abs] at h
  norm_num at h
  exact h

/-- On a unit direction the bend `a₁ = a₂ = 1`, `b = 0` is `1`. -/
theorem bend_one (u : E3) (hs : 0 < cylS u) :
    (1 : ℝ) ≤ MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm 1 1 0
      (u 1 / cylS u) (u 2 / cylS u) := by
  have h2 : cylS u ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  unfold MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm
  rw [div_pow, div_pow]
  have : 1 * (u 1 ^ 2 / cylS u ^ 2) + 2 * 0 * (u 1 / cylS u) * (u 2 / cylS u) +
      1 * (u 2 ^ 2 / cylS u ^ 2) = (u 1 ^ 2 + u 2 ^ 2) / cylS u ^ 2 := by ring
  rw [this, ← h2, div_self (by positivity)]

theorem hs_c : 0 < cylS (frozenPsi 1 1 0 0 Δc) := by
  rw [frozen_cylS, sqrt_Δc]; norm_num

/-- **`cone_sheet_sub_le` at a cone point**, `k = 2`. -/
example (i j : Fin 6) :=
  cone_sheet_sub_le 1 1 0 (Δ := Δc) (u := frozenPsi 1 1 0 0 Δc) (δ := 1 / 4) (F := 1) (S := 1)
    (χ₀ := 1) (κ₀ := 1) (D := 1) (D₀ := 1) (Q₁ := 1) (Q₀ := 1) (B₀ := 1) (χ := fun _ => 1)
    one_pos zero_le_one one_pos (fun _ _ => by norm_num) (by rw [sqrt_Δc]; norm_num)
    (by rw [sqrt_Δc]; norm_num) (by linarith [norm_Δc_ge]) (by norm_num)
    (by simp) hs_c (bend_one _ hs_c) (bend_one _ hs_c) (by norm_num) le_rfl (by norm_num)
    (by norm_num) i j 2

end MathlibExtTest.LaunchConeSheet3D
