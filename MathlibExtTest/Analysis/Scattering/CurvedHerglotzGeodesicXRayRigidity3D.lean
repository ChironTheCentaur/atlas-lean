/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.eq_zero_of_fourier_cos_sin_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_fourier_cos_sin_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.psiKern_eq_sqrt_mul_betaKern' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psiKern_eq_sqrt_mul_betaKern

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.abelCosKern_lipschitz_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abelCosKern_lipschitz_fst

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.volterra_abel_cos_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volterra_abel_cos_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.exists_minimizing_clairaut_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimizing_clairaut_xray

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.curved_herglotz_xray_injectivity_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_xray_injectivity_plane

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.curved_herglotz_xray_injectivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_xray_injectivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.quadIndex_isC2SimpleHerglotzRadial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_isC2SimpleHerglotzRadial

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D.quadIndex_xray_injectivity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_xray_injectivity_3D_example

/-- Concrete 3D re-instantiation check on `B_1 ⊂ ℝ³` for `n(r) = 1 + 10 r²`. -/
example {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ c : AdmissibleRadialCurve 1 x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) 1 x y →
        geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f x = 0 :=
  quadIndex_xray_injectivity_3D_example one_pos hf hxray
