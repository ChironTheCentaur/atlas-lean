/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D

/-!
# Axiom-Hygiene Tests for `SeismicSurfaceRayleighLoveWaveTomography3D`

Verifies that every theorem of the seismic surface-wave module (Track AA, rung AA1) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D

open MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleigh_rationalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleigh_rationalized

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighSecular_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighSecular_zero

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighSecular_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighSecular_one

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighCubic_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighCubic_zero

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighCubic_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighCubic_one

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighSecular_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighSecular_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighCubic_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighCubic_chord

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighCubic_root_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighCubic_root_unique

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.continuous_rayleighCubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_rayleighCubic

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighCubic_root_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighCubic_root_between

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleigh_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleigh_existsUnique

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighRoot_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighRoot_spec

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighRoot_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighRoot_cubic

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.eq_rayleighRoot_of_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_rayleighRoot_of_cubic

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.lt_rayleighRoot_of_cubic_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lt_rayleighRoot_of_cubic_neg

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighRoot_lt_of_cubic_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighRoot_lt_of_cubic_pos

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighRoot_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighRoot_bounds

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighRoot_strictAnti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighRoot_strictAnti

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighRoot_poisson' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighRoot_poisson

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighRoot_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighRoot_half

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleighSpeed_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighSpeed_lt

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_expProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_expProfile

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.norm_expProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_expProfile

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_expProfile_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_expProfile_two

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.deriv_psvUx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_psvUx

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.deriv_psvUz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_psvUz

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.psvTraction_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psvTraction_eq

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.rayleigh_mode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleigh_mode_iff

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_loveLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_loveLayer

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_loveLayer_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_loveLayer_deriv

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_loveHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_loveHalf

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_loveHalf_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_loveHalf_deriv

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveLayer_free_surface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveLayer_free_surface

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.love_mode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms love_mode_iff

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.continuous_loveD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_loveD

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveB_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveB_antitone

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveD_strictMonoOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveD_strictMonoOn

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.love_fundamental_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms love_fundamental_existsUnique

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveB_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveB_pos

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveG_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveG_pos

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveK_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveK_spec

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveK_strictAntiOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveK_strictAntiOn

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_loveB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_loveB

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.hasDerivAt_loveCa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_loveCa

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.love_group_lt_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms love_group_lt_phase

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveRoot_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveRoot_spec

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.eq_loveRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_loveRoot

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveRoot_loveK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveRoot_loveK

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveK_loveRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveK_loveRoot

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveC_strictAntiOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveC_strictAntiOn

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.loveC_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loveC_bounds

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.love_groupVelocity_lt_phaseVelocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms love_groupVelocity_lt_phaseVelocity

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.depthKernel_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms depthKernel_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.depthKernel_eq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms depthKernel_eq_pow

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.abs_depthKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_depthKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.depthKernel_eq_diagonal_mul_vandermonde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms depthKernel_eq_diagonal_mul_vandermonde

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.depthKernel_det_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms depthKernel_det_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.depthKernel_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms depthKernel_injective

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.depthKernel_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms depthKernel_recovery

/--
info: 'MathlibExt.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D.depthKernel_invisible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms depthKernel_invisible

end MathlibExtTest.Analysis.Scattering.SeismicSurfaceRayleighLoveWaveTomography3D
