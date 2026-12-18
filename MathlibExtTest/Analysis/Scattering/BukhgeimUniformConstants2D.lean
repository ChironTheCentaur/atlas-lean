/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D

/-!
# Uniform Bukhgeim constants in 2D: API checks

Every declaration of `BukhgeimUniformConstants2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.hasCompactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.hasCompactSupport

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.const_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.IsLipB.mono

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.eLpNorm_cauchyT_phase_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.eLpNorm_cauchyT_phase_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.eLpNorm_conjCauchyT_phase_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.eLpNorm_conjCauchyT_phase_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.norm_dInv_phase_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.norm_dInv_phase_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.exists_norm_cgoOp_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.exists_norm_cgoOp_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.stepConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.stepConst

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.stepConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.stepConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.norm_dInv_potentialOp_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.norm_dInv_potentialOp_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.remConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.remConst

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.remConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.remConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.remainder_decay_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.remainder_decay_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.norm_integral_phase_mul_twistedDbarInv_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.norm_integral_phase_mul_twistedDbarInv_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.pairConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.pairConst

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.pairConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.pairConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.pairing_sub_moment_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.pairing_sub_moment_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.exists_integral_norm_sq_le_of_pairing_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D.exists_integral_norm_sq_le_of_pairing_unif
