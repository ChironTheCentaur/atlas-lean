/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.Planar2DCGOInversion

/-!
# Planar 2D CGO Inversion: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.Planar2DCGOInversion` and confirms they depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.Planar2DCGOInversion

open MathlibExt.Analysis.Scattering.Planar2DCGOInversion

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.cdotND_planarZeta_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdotND_planarZeta_self

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.helmholtz_planarCGO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_planarCGO

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.evalRND_planarZeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalRND_planarZeta

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.differentiableAt_planarCGO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_planarCGO

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.tendsto_planarCGO_zeroEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_planarCGO_zeroEnergy

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.norm_sq_planarZeta_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_planarZeta_im

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.norm_sq_planarZeta_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_planarZeta_re

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.tendsto_norm_planarZeta_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_norm_planarZeta_im

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planarZeta_im_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarZeta_im_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planar_cgo_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planar_cgo_obstruction

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planar_cgo_growth_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planar_cgo_growth_bounded

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planarZeta_planarPartner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarZeta_planarPartner

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.exists_planarZeta_two_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_planarZeta_two_re

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.exists_physical_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_physical_pair

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.exists_unimodular_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unimodular_pair

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planarBornTransform_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarBornTransform_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planarBornTransform_partner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarBornTransform_partner

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.tendsto_planarBornTransform_partner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_planarBornTransform_partner

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.exists_pair_reading_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_pair_reading_fourier

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planar_born_global_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planar_born_global_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planar_born_L2_holder_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planar_born_L2_holder_stability

/--
info: 'MathlibExt.Analysis.Scattering.Planar2DCGOInversion.planar_born_exact_data_meets_noise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planar_born_exact_data_meets_noise

end MathlibExtTest.Analysis.Scattering.Planar2DCGOInversion
