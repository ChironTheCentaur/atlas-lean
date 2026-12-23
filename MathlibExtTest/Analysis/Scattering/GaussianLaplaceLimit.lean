/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaussianLaplaceLimit

set_option autoImplicit false

/-! # Tests for `GaussianLaplaceLimit`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.GaussianLaplaceLimit


/--
info: 'MathlibExt.Analysis.Scattering.GaussianLaplaceLimit.sqrt_mul_integral_gaussian_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_mul_integral_gaussian_eq

/--
info: 'MathlibExt.Analysis.Scattering.GaussianLaplaceLimit.tendsto_integral_gaussian_rescale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_gaussian_rescale

/--
info: 'MathlibExt.Analysis.Scattering.GaussianLaplaceLimit.tendsto_sqrt_mul_integral_gaussian_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_sqrt_mul_integral_gaussian_tube
