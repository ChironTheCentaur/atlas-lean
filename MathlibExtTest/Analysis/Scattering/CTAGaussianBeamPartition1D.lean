/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamPartition1D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D.exists_gluing_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gluing_partition

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D.exists_mem_Icc_not_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_mem_Icc_not_mem

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D.sum_stepPiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_stepPiece

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D.deriv_stepPiece_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_stepPiece_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D.stepPiece_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepPiece_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D.stepPiece_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepPiece_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D.contDiff_stepPiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_stepPiece
