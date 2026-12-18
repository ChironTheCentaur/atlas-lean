/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Fourier Plancherel L1 L2: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.FourierPlancherelL1L2` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.FourierPlancherelL1L2

open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/--
info: 'MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.integral_smul_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.integral_smul_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.fourier_toLp_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.fourier_toLp_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.memLp_two_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.memLp_two_fourier

/--
info: 'MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.eLpNorm_two_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.eLpNorm_two_fourier

/--
info: 'MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.integral_conj_mul_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.integral_conj_mul_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.integral_norm_sq_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierPlancherelL1L2.integral_norm_sq_fourier_eq

end MathlibExtTest.Analysis.Scattering.FourierPlancherelL1L2
