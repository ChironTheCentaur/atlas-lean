/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D
  MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
  MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
  MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D

/-! Test twin of `CurvedHerglotzConformalVolumeBridge3D`: the `(1 + f) g₀` headlines for
`n = 1 + 100 r²` on the ball of radius `2` in `ℝ³`, and exact axiom checks. -/

/-- Equality case for `g₁ = (1 + f) g₀` under the equal-volume hypothesis. -/
example {f : E3 → ℝ} (hfc : Continuous f)
    (hf : ∀ z ∈ Metric.closedBall (0 : E3) 2, 0 ≤ 1 + f z)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) 2, ∀ y ∈ Metric.sphere (0 : E3) 2,
      radialBdryDist (quadIndex 1 100) 2 x y ≤
        riemBdryDist (conformalPerturbMetric (quadIndex 1 100) f) 2 x y)
    (hvol : riemVol3D (fun z => (1 + f z) * quadIndex 1 100 ‖z‖ ^ 2) 2 ≤
      riemVol3D (fun z => quadIndex 1 100 ‖z‖ ^ 2) 2) :
    ∀ z ∈ Metric.closedBall (0 : E3) 2, f z = 0 :=
  conformalPerturb_eq_zero_of_riemVol3D_le two_pos
    (quadIndex_isSimpleHerglotzRadial two_pos one_pos (by norm_num)) hfc hf hd hvol

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D.riemLen_conformalPerturbMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms riemLen_conformalPerturbMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D.riemBdryDist_conformalPerturbMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms riemBdryDist_conformalPerturbMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D.confVolume_sqrt_eq_riemVol3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms confVolume_sqrt_eq_riemVol3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D.confVolume_one_eq_riemVol3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms confVolume_one_eq_riemVol3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D.conformalPerturb_riemVol3D_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformalPerturb_riemVol3D_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D.conformalPerturb_eq_zero_of_riemVol3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformalPerturb_eq_zero_of_riemVol3D_le
