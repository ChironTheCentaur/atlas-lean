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

/-- The `O(η)` constant of `1 - q₀` at `r_lo = r_hi = d_lo = 1`, `l₂ = 0`: `C₀ = 1`. -/
example : capC₀ 1 1 1 0 = 1 := by norm_num [capC₀]

/-- The exit height is positive at a concrete admissible set of constants. -/
example : 0 < capηExit 1 1 1 0 0 1 0 1 1 :=
  capηExit_pos one_pos le_rfl one_pos le_rfl le_rfl one_pos one_pos le_rfl one_pos one_pos

/-! Axiom guards. -/

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capExits_of_class'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capExits_of_class

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capExits_of_eta'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capExits_of_eta

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capExits_of_cut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capExits_of_cut

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capηExit_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capηExit_pos

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.sq_y_lt_eight_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.sq_y_lt_eight_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.measurable_shellWindow_on'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.measurable_shellWindow_on

/-! Axiom guards for the remaining theorems (#1785 review nit). -/

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.qc_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.qc_pos

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.qc_le_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.qc_le_one

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.inner_e0_uhat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.inner_e0_uhat

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.norm_Ψ_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.norm_Ψ_sq

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.inner_Ψ_fderiv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.inner_Ψ_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.q₀_lt_qc_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.q₀_lt_qc_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.sq_y_lt_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.sq_y_lt_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.frame_launch_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.frame_launch_apply

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capLaunch_rad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capLaunch_rad

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capLaunch_tan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.capLaunch_tan

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.fderiv_Ψ_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.fderiv_Ψ_apply

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.norm_fderiv_Ψ_ge'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.norm_fderiv_Ψ_ge

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.ρc_lt_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.ρc_lt_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.xc_lt_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.xc_lt_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.sq_norm_Ψ_ge_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.sq_norm_Ψ_ge_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.one_sub_q₀'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D.one_sub_q₀
