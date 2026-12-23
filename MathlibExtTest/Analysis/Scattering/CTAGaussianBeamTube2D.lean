/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamTube2D`

Axiom guards for every public result, and a check that in the flat case (`μ = 0`,
`γ(t) = (t, 0)`, `θ = 0`) the tube chart is the Cartesian chart `Φ(t, s) = (t, s)`.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.strip_bound_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strip_bound_one

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.strip_bound_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strip_bound_two

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.strip_bound_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strip_bound_three

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.tubeH11_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.tubeH11_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.tubeH12_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.tubeH12_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.tubeH22_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.tubeH22_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.hasDerivAt_tubeH11_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.hasDerivAt_tubeH11_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.hasDerivAt_tubeH12_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.hasDerivAt_tubeH12_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.hasDerivAt_tubeH22_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.hasDerivAt_tubeH22_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.dS_tubeG11_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.dS_tubeG11_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.dS_tubeG12_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.dS_tubeG12_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.tubeLt_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.tubeLt_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.tubeInvMetric_of_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tubeInvMetric_of_leftInverse

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.tube_fermi_strip_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tube_fermi_strip_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.geodesicFlow2D_isTubeGeodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesicFlow2D_isTubeGeodesic

/-- Flat case: the tube chart around the `x`-axis is the identity chart. -/
example (t s : ℝ) :
    tubeChart (fun _ => (0 : ℝ)) (fun u => mk2 u 0) (fun _ => (0 : ℝ)) (t, s) = mk2 t s := by
  simp [tubeChart, tubeX0, tubeX1, tubeNu0, tubeNu1, tubeW0, tubeW1, tubeMn, d2, mk2]
