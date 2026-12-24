/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D

set_option autoImplicit false

/-! # Tests for `LinearizedCTATensorRay3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.exists_cgo_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.exists_cgo_approx

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.exists_quasimode_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.exists_quasimode_pair

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.tensor_limit_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.tensor_limit_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.attenuated_tensor_ray_eq_zero_of_zeroDataDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D.attenuated_tensor_ray_eq_zero_of_zeroDataDiff
