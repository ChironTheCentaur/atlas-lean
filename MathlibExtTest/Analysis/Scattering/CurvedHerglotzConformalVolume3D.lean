/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D

/-! Test twin of `CurvedHerglotzConformalVolume3D`: the headlines for `n = 1 + 100 r²` on the
ball of radius `2` in `ℝ³`, and exact axiom checks. -/

/-- Volume inequality, `n = 1 + 100 r²`, `R = 2`. -/
example {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) 2, ∀ y ∈ Metric.sphere (0 : E3) 2,
      radialBdryDist (quadIndex 1 100) 2 x y ≤ confBdryDist (quadIndex 1 100) 2 c x y) :
    confVolume (quadIndex 1 100) 2 (fun _ => 1) ≤ confVolume (quadIndex 1 100) 2 c :=
  conformal_volume_ge two_pos (quadIndex_isSimpleHerglotzRadial two_pos one_pos (by norm_num))
    hc hc0 hd

/-- Equality case under the equal-volume hypothesis. -/
example {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) 2, ∀ y ∈ Metric.sphere (0 : E3) 2,
      radialBdryDist (quadIndex 1 100) 2 x y ≤ confBdryDist (quadIndex 1 100) 2 c x y)
    (hvol : confVolume (quadIndex 1 100) 2 c ≤ confVolume (quadIndex 1 100) 2 (fun _ => 1)) :
    ∀ x ∈ Metric.closedBall (0 : E3) 2, c x = 1 :=
  conformal_eq_one_of_volume_le two_pos
    (quadIndex_isSimpleHerglotzRadial two_pos one_pos (by norm_num)) hc hc0 hd hvol

/-- The Funk–Crofton formula for central planes. -/
example {G : ℝ × ℝ × ℝ → ENNReal} (hG : Measurable G) :
    ∫⁻ α in Ioc (-π) π, ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (Real.sin φ) *
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) * G (planePt α φ q.1 q.2) =
    ENNReal.ofReal (2 * π) * ∫⁻ v, G v :=
  crofton_coord hG

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.crofton_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms crofton_coord

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.lintegral_plane_volDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lintegral_plane_volDensity

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.two_pi_mul_lintegral_volDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms two_pi_mul_lintegral_volDensity

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.conformal_sliceVol_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_sliceVol_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.conformal_mean_volume_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_mean_volume_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.conformal_volume_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_volume_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.conformal_eq_one_of_volume_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_eq_one_of_volume_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D.confVolume_eq_integral_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms confVolume_eq_integral_sqrt
