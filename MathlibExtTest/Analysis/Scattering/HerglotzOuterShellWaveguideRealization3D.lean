/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D

set_option autoImplicit false

open Set Real InnerProductGeometry
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D
  MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D
  MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `HerglotzOuterShellWaveguideRealization3D`: the slow-band realization for a
concrete Gerver–Markushevich core, the ray angle of `n(r) = r`, the different-shells witness, and
exact axiom checks. -/

/-- Shell rays of the concrete core `wgB₁` realize the boundary distance (slow-band route). -/
example {p₀ q : ℝ} (hp₀ : p₀ ∈ Ioo (1 : ℝ) (3 * exp (-1))) (hq : q ∈ Ioo p₀ (3 * exp (-1)))
    (x y : E3) (hx : ‖x‖ = 3) (hy : ‖y‖ = 3) (hxy : angle x y = rayAngle (wgN wgB₁) 3 q) :
    radialBdryDist (wgN wgB₁) 3 x y = rayTime (wgN wgB₁) 3 q :=
  wgN_realizes_of_waveguide wgB₁_continuous (by simp [wgB₁]) wgB₁_nonneg hp₀ q hq x hx y hy hxy

/-- `n(r) = r` in `B_1`: the ray with parameter `1/2` turns by `arccos (1/2) = π/3`. -/
example : rayAngle (fun r => r) 1 (1 / 2) = π / 3 := by
  rw [rayAngle_rIndex ⟨by norm_num, by norm_num⟩, ← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- The two media of the different-shells witness have different `ρ` on the shell. -/
example : rho (fun _ => (1 : ℝ)) (3 / 4) ≠ rho (fun r => r) (3 / 4) := by
  rw [rho_rIndex]; simp [rho]; norm_num

/-- In the different-shells witness the conclusion is not trivially true: matched radii
`r₁ = r₂²` with `r₂ ∈ (1/2, 1)` give `log (r₂ / r₁) ≠ 0`. -/
example {r₂ : ℝ} (hr₂ : r₂ ∈ Ioo (1 / 2 : ℝ) 1) : Real.log (r₂ / r₂ ^ 2) ≠ 0 := by
  have h0 : 0 < r₂ := by linarith [hr₂.1]
  rw [show r₂ / r₂ ^ 2 = r₂⁻¹ by field_simp, Real.log_inv, neg_ne_zero]
  exact (Real.log_neg h0 hr₂.2).ne

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.exists_clairaut_curve_ge_turn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms exists_clairaut_curve_ge_turn

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.radialBdryDist_eq_rayTime_of_waveguide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms radialBdryDist_eq_rayTime_of_waveguide

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.realizes_of_waveguide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms realizes_of_waveguide

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.abs_log_le_of_radialBdryDist_waveguide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_log_le_of_radialBdryDist_waveguide

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.wgN_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms wgN_band

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.wgN_ge_inv_e' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms wgN_ge_inv_e

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.wgN_deep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms wgN_deep

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.wgN_realizes_of_waveguide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms wgN_realizes_of_waveguide

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.isOuterShell_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms isOuterShell_of_simple

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.rho_rIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rho_rIndex

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.turn_rIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms turn_rIndex

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.rayAngle_rIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rayAngle_rIndex

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.isOuterShell_rIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms isOuterShell_rIndex

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.different_shells_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms different_shells_example
