/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND

/-!
# Tests for `MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND`
-/

open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.isUnit_of_re_inner_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_of_re_inner_ge

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.isUnit_one_add_accretive_mul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_add_accretive_mul_sq

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.not_finiteDimensional_SupportedL2_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_finiteDimensional_SupportedL2_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.isUnit_one_sub_G_yukawa3D_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_G_yukawa3D_of_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.totalField_yukawa3D_re_ge_and_im_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalField_yukawa3D_re_ge_and_im_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.exists_distortedBorn_leftInv_yukawa3D_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_distortedBorn_leftInv_yukawa3D_of_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.yukawa3D_vacuum_to_highFreq_oracleFree_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa3D_vacuum_to_highFreq_oracleFree_beyondBorn_continuation

/--
info: 'MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND.exists_infiniteDim_3D_yukawa_bornToBeyondBorn_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_infiniteDim_3D_yukawa_bornToBeyondBorn_witness
