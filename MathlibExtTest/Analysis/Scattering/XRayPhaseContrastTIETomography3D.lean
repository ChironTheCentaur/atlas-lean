/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D

/-!
# Verification Tests for `XRayPhaseContrastTIETomography3D`

Every theorem of Track AA rung AA3 (Paganin multiplier and filter, transport of intensity,
Fourier–Poisson phase retrieval, joint `(δ, β)` Radon–TIE recovery) depends only on
`[propext, Classical.choice, Quot.sound]`.
-/

open MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.paganinMult_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paganinMult_zero

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.one_le_paganinMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_paganinMult

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.paganinMult_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paganinMult_pos

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.one_lt_paganinMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_lt_paganinMult

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.inv_paganinMult_mem_Ioc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_paganinMult_mem_Ioc

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.inv_paganinMult_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_paganinMult_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.inv_paganinMult_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_paganinMult_le

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.paganinFilter_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paganinFilter_mul

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.norm_paganinFilter_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_paganinFilter_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.paganin_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paganin_noisy

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.fourier_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.fourier_paganinIntensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_paganinIntensity

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.paganinFilter_paganinIntensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paganinFilter_paganinIntensity

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.paganinIntensity_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paganinIntensity_injective

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.paganin_thickness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paganin_thickness

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tieDiv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tieDiv_eq

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tieDiv_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tieDiv_const

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tieRHS_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tieRHS_const

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.lap2_of_tie_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap2_of_tie_const

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.lap2_eq_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap2_eq_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.fderiv_phase_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_phase_add_const

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tieRHS_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tieRHS_add_const

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.lap2_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap2_add_const

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tie_phase_not_identifiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tie_phase_not_identifiable

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tie_poisson_fails_nonconstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tie_poisson_fails_nonconstant

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.fourier_tieData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_tieData

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tieMult_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tieMult_zero

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tie_fourier_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tie_fourier_recover

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tie_fourier_error_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tie_fourier_error_eq

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tie_fourier_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tie_fourier_stability

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.tie_schwartz_phase_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tie_schwartz_phase_unique

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.radon_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radon_injective

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.fourier1_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier1_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.fourier_phaseProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_phaseProj

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.fourier_absorbProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_absorbProj

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.joint_radon_tie_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms joint_radon_tie_unique

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.phaseProj_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseProj_injective

/--
info: 'MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D.single_material_phase_from_absorption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_material_phase_from_absorption
