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
  rw [rayAngle_id ⟨by norm_num, by norm_num⟩, ← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- The two media of the different-shells witness have different `ρ` on the shell. -/
example : rho (fun _ => (1 : ℝ)) (3 / 4) ≠ rho (fun r => r) (3 / 4) := by
  rw [rho_id]; simp [rho]; norm_num

/-- Different-shells witness at the matched radii `r₂ = 9/10`, `r₁ = r₂² = 81/100`. -/
example : ∃ p_c ∈ Ioo (max (rho (fun _ => (1 : ℝ)) (1 / 2)) (rho (fun r => r) (1 / 2)))
      (rho (fun _ => (1 : ℝ)) 1), ∀ p₀ ∈ Ioo p_c (rho (fun _ => (1 : ℝ)) 1), ∀ {δ : ℝ}, 0 < δ →
      16 * δ < 1 * min (rayAngle (fun _ => (1 : ℝ)) 1 p₀) (rayAngle (fun r => r) 1 p₀) ^ 2 →
      (∀ x : E3, ‖x‖ = 1 → ∀ y : E3, ‖y‖ = 1 →
        angle x y < min (rayAngle (fun _ => (1 : ℝ)) 1 p₀) (rayAngle (fun r => r) 1 p₀) →
        |radialBdryDist (fun _ => (1 : ℝ)) 1 x y - radialBdryDist (fun r => r) 1 x y| ≤ δ) →
      p₀ < 81 / 100 →
      |Real.log ((9 / 10) / (81 / 100))| ≤ √(2 * (2 * √(1 * δ)) / (81 / 100)) := by
  obtain ⟨p_c, hp_c, h⟩ := different_shells_example
  exact ⟨p_c, hp_c, fun p₀ hp₀ δ hδ hs hd hp => h p₀ hp₀ hδ hs hd (by norm_num) (by norm_num)
    (by norm_num) hp⟩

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
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.rho_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rho_id

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.turn_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms turn_id

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.rayAngle_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rayAngle_id

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.isOuterShell_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms isOuterShell_id

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D.different_shells_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms different_shells_example
