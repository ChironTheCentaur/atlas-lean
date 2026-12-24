/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D

set_option autoImplicit false

/-! # Tests for `LinearizedCTAConformal3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.eq_zero_of_ctaLaplacian_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.eq_zero_of_ctaLaplacian_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.eq_zero_of_zeroDataDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.eq_zero_of_zeroDataDiff

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.linearized_conformal_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.linearized_conformal_injective

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.linearized_conformal_injective_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.linearized_conformal_injective_witness

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.boundedHypConfFactor_not_conformallyFlat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.boundedHypConfFactor_not_conformallyFlat
