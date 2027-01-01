/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND

/-!
# Axiom-Hygiene Tests for `PhotoacousticSphereUniquenessND`

Verifies that every declaration of the photoacoustic sphere-uniqueness module depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhotoacousticSphereUniquenessND

open MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.integral_eq_zero_of_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_zero_of_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.fderiv_convolution_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_convolution_right

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.laplacian_convolution_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_convolution_right

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.deriv_deriv_sq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_sq_pow

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.laplacian_norm_sq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_norm_sq_pow

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.radialMoment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.cutKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutKernel

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.cutKernel_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutKernel_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.cutKernel_hasCompactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutKernel_hasCompactSupport

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.cutKernel_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutKernel_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.cutKernel_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutKernel_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.radialMoment_eq_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_eq_conv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.radialMoment_eventuallyEq_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_eventuallyEq_conv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.radialMoment_contDiffAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_contDiffAt

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.radialMoment_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_continuous

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.laplacian_radialMoment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_radialMoment

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.laplacian_radialMoment_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_radialMoment_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.hasCompactSupport_of_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_of_supp

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.continuous_moment_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_moment_integrand

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.integrable_moment_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_moment_integrand

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.radialMoment_eq_zero_of_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_eq_zero_of_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.radialMoment_eqOn_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_eqOn_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.integral_radial_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_radial_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.le_zero_of_integral_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_zero_of_integral_radial

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.eq_zero_of_radialMoment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_radialMoment

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.eq_zero_of_sphereMeans_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_sphereMeans_frontier

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.eq_of_sphereMeans_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_sphereMeans_frontier

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.eq_of_sphereMeans_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_sphereMeans_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND.photoacoustic_uniqueness_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms photoacoustic_uniqueness_three

end MathlibExtTest.Analysis.Scattering.PhotoacousticSphereUniquenessND
