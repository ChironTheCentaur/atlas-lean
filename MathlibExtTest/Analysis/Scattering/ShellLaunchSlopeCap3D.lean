/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D

/-! Tests for `ShellLaunchSlopeCap3D`. -/

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D

/-- At the cap's centre `w = 0` the gnomonic cosine is `1`. -/
example : qc (0 : E3) = 1 := by simp [qc]

/-- At `w = 0` the point `Ψ 0` sits on the axis: `‖Ψ 0‖ = |s₀ - d r|`. -/
example (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (hs : 0 < s₀ r d η) (hr : 0 ≤ r) :
    ‖Ψ O r d η 0‖ ^ 2 = (s₀ r d η - d * r) ^ 2 := by
  rw [norm_Ψ_sq hs hr]
  simp [ρc, qc]
  ring

/-- The radial row at the centre `w = 0` has no cross term. -/
example (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (a : E3) :
    inner ℝ (Ψ O r d η 0) (fderiv ℝ (Ψ O r d η) 0 a) =
      (s₀ r d η ^ 2 - d * r * s₀ r d η) * a 0 := by
  rw [inner_Ψ_fderiv hs hr]
  simp [ρc, qc]
