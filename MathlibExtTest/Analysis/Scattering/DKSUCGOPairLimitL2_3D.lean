/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D

set_option autoImplicit false

/-! # Tests for `DKSUCGOPairLimitL2_3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D.integral_mul_divA_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_divA_eq

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D.exists_veryWeak_cta_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_veryWeak_cta_cgo

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D.weighted_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_pairing_le

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D.cgo_pair_limit_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_pair_limit_L2

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D.exists_cta_cgo_pair_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cta_cgo_pair_identity

/--
info: 'MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D.cta_dtn_leading_limit_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_dtn_leading_limit_eq_zero
