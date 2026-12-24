/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D

/-!
# Axiom Verification for `InteriorGradientL4DtN3D` (AH79B rung 3d)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.InteriorGradientL4DtN3D

open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.inner_b3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_b3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.isOpen_openBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isOpen_openBox3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.openBox3_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms openBox3_subset

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.vanishesBoxBdryR_of_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vanishesBoxBdryR_of_tsupport

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.memLp_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_coord

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.memLp_ubOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_ubOf

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.memLp_GOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_GOf

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.inner_ibpTestVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_ibpTestVec

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.gradVec_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradVec_eq

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.isWeakGradOn_of_H1Box3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isWeakGradOn_of_H1Box3

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.isWeakAnisoSolOn_of_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isWeakAnisoSolOn_of_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.abs_entry_le_of_isAnisoElliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_entry_le_of_isAnisoElliptic

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.norm_eij_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_eij_le

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.norm_anisoOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_anisoOp_le

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.inner_anisoOp_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_anisoOp_ge

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.memLp_four_GOf_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_four_GOf_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.memLp_four_GOf_of_isCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_four_GOf_of_isCompact

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.memLp_four_grad_weakAnisoDirichletLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_four_grad_weakAnisoDirichletLift

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.continuous_interiorPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_interiorPairing

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.continuous_interiorPairing_weakAnisoDirichletLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_interiorPairing_weakAnisoDirichletLift

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.interiorPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms interiorPairing

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.ubOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ubOf

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.GOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GOf

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D.openBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms openBox3

end MathlibExtTest.Analysis.Scattering.InteriorGradientL4DtN3D
