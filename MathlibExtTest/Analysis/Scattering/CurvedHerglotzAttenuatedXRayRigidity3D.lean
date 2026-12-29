/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.volterra_abel_gen_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volterra_abel_gen_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.abs_cosh_sub_cosh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_cosh_sub_cosh_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.volterra_attKern_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volterra_attKern_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.integral_div_sqrt_eq_depthKern' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_div_sqrt_eq_depthKern

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.volterra_medium_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volterra_medium_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.plane_mode_att_volterra_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plane_mode_att_volterra_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.attXRayIntegral_revCurve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attXRayIntegral_revCurve

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.exists_minimizing_clairaut_att_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimizing_clairaut_att_xray

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.plane_mode_att_radial_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plane_mode_att_radial_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.rhoInv_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rhoInv_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.curved_herglotz_att_xray_injectivity_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_att_xray_injectivity_plane

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.curved_herglotz_att_xray_injectivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_herglotz_att_xray_injectivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D.quadIndex_att_xray_injectivity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_att_xray_injectivity_3D_example

/-- The attenuated X-ray integral of the zero function vanishes, so the hypothesis of the
witness is satisfiable; the witness then says it is the only continuous solution. -/
example (R : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (c : AdmissibleRadialCurve R x y) :
    attXRayIntegral (quadIndex 1 10) (quadIndex 3 5) (fun _ => (0 : ℝ)) c.γ c.γ' = 0 :=
  by simp [attXRayIntegral]

/-- A negative attenuation is allowed too: `a(r) = -2` with `n = 1 + 10 r²`. -/
example {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        attXRayIntegral (quadIndex 1 10) (fun _ => -2) f c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0 :=
  curved_herglotz_att_xray_injectivity_3D (att := fun _ => -2) (La := 0) hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) le_rfl
    (fun _ _ _ _ => by simp) hf hxray
