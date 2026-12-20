/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D

/-!
# Tests and axiom guards for `RealResonanceITEBridge3D` (AH12)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.differentiable_potZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_potZ

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.potZ_comp_lInfToL2X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms potZ_comp_lInfToL2X

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.lInfToL2X_comp_potZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lInfToL2X_comp_potZ

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.mem_nonResonantSet_iff_not_mem_lsResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_nonResonantSet_iff_not_mem_lsResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.lsResolvent_LInf_eq_pushThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsResolvent_LInf_eq_pushThrough

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.resonanceState_L2_regularity_LInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resonanceState_L2_regularity_LInf

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.exists_detuned_nonResonant_real_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_detuned_nonResonant_real_band

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.finite_real_resonances_in_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_real_resonances_in_Icc

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.no_positive_real_resonance_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_positive_real_resonance_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.isHerglotzITE_iff_scatteringMatrix_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isHerglotzITE_iff_scatteringMatrix_fixed

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.not_isHerglotzITE_of_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isHerglotzITE_of_absorbing

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.ite_does_not_obstruct_passive_noisy_recon_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ite_does_not_obstruct_passive_noisy_recon_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.detuned_real_band_uniform_resolvent_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detuned_real_band_uniform_resolvent_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D.real_resonance_ite_bridge_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_resonance_ite_bridge_3D_capstone
