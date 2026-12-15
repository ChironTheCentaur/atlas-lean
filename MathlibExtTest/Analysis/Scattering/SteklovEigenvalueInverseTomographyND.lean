/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND

/-!
# Tests for `MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND`

Axiom hygiene: every theorem of the Steklov eigenvalue inverse tomography module depends only on
the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SteklovEigenvalueInverseTomographyND

open MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.hasDerivAt_rpowMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_rpowMul

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.energyDensity_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energyDensity_eq

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.hasDerivAt_crossPrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_crossPrimitive

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.crossPrimitive_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossPrimitive_zero

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.sectorEnergy_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sectorEnergy_eq

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.sectorTrace_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sectorTrace_eq

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.sectorEnergy_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sectorEnergy_lower

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.powSucc_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms powSucc_aux

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.sectorTrace_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sectorTrace_pos

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.rayleighQuotient_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighQuotient_one

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.div_le_rayleighQuotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div_le_rayleighQuotient

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.bddBelow_rayleighQuotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bddBelow_rayleighQuotient

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.steklovEig_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms steklovEig_zero

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.steklovEig_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms steklovEig_mono

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.radialMoment_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.steklovEig_shift_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms steklovEig_shift_bounds

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.steklovEig_zero_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms steklovEig_zero_mul

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.hasDerivAt_steklovEig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_steklovEig

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.eqOn_of_radialMoment_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqOn_of_radialMoment_eq

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.eqOn_of_steklovEig_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqOn_of_steklovEig_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.radialMoment_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_const

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.hasDerivAt_steklovEig_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_steklovEig_const

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.fderiv_apply_self_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_self_of_homogeneous

/--
info: 'MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND.normalDeriv_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalDeriv_of_homogeneous

end MathlibExtTest.Analysis.Scattering.SteklovEigenvalueInverseTomographyND
