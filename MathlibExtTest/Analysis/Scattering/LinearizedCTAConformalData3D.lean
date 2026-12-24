/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D

set_option autoImplicit false

/-! # Tests for `LinearizedCTAConformalData3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.two_mul_integral_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.two_mul_integral_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.exists_smooth_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.exists_smooth_approx

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.integral_laplacian_mul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.integral_laplacian_mul_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.leading_limit_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D.leading_limit_eq_zero
