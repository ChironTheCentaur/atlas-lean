/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D

/-!
# Axiom-Hygiene Tests for `SurfacePlasmonPolaritonWaveguideTomography3D`

Verifies that every theorem of Track S rung S3 (Drude permittivity, bound TM surface-plasmon mode
condition and dispersion, 3D half-space Helmholtz fields with interface conditions and decay,
Kretschmann coupling, lossy damping, and Born-level Ewald-disk interface tomography) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D

open MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.drude_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drude_eq

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.drude_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drude_lossless

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.drude_im_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drude_im_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.IsBoundSPP.flux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoundSPP.flux

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.IsBoundSPP.metal_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoundSPP.metal_lt

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.IsBoundSPP.dispersion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoundSPP.dispersion

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.exists_boundSPP_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_boundSPP_iff

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.hasDerivAt_mulExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mulExp

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.deriv2_mulExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv2_mulExp

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.lap3_planeExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap3_planeExp

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.helmholtz_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_upper

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.helmholtz_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_lower

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.norm_upperField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_upperField

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.norm_lowerField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lowerField

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.tendsto_upperField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_upperField

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.tendsto_lowerField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_lowerField

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.fields_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fields_continuous

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.deriv_upperField_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_upperField_zero

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.deriv_lowerField_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_lowerField_zero

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.flux_continuous_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flux_continuous_iff

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.lightcone_lt_sppIndexSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lightcone_lt_sppIndexSq

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.no_direct_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_direct_coupling

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.kretschmann_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kretschmann_match

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.kretschmann_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kretschmann_necessary

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.lossy_sppIndexSq_im_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_sppIndexSq_im_pos

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.lossy_no_real_wavenumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_no_real_wavenumber

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.bornAmp_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.norm_sq_E2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_E2

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.exists_unit_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_pair

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.norm_sub_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_two

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.ewald_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewald_disk

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.exists_pair_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_pair_freq

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.pairOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairOf_spec

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.reconFreq_bornAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reconFreq_bornAmp

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.reconFreq_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reconFreq_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.fourierInv_sub_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_sub_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.volume_real_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.recover_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover_noisy

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.drude_spp_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drude_spp_window

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.IsBoundSPP.beyond_lightline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoundSPP.beyond_lightline

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.spp_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spp_mode

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.spp_resolution_gain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spp_resolution_gain

/--
info: 'MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D.spp_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spp_tomography

end MathlibExtTest.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D
