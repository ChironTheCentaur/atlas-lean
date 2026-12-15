/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

/-!
# Verification Tests for `ScatteringMatrixUnitarity3DND`

Verifies that all 11 flagship theorems of Track A Step 50 (polarized damped Plancherel identity,
exact nonlinear 3D Generalized Optical Relation, Herglotz wavefield Lippmann–Schwinger and energy
identities, reciprocity adjoint identities `F† = K F K` and `S† = K S K`, passive contractivity,
full two-sided lossless unitarity `S ∈ unitary`, far-field operator normality `IsStarNormal F`, and
the spectral circle theorem) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.dampedHelmholtz_polarized_dissipation_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz_polarized_dissipation_identity

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.generalized_optical_relation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_optical_relation_3D

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.herglotzWavefield3D_lippmannSchwinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzWavefield3D_lippmannSchwinger

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.scatteringMatrix3D_herglotz_energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_herglotz_energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.scatteringMatrix3D_norm_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_norm_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.farFieldOp3D_adjoint_eq_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_adjoint_eq_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.scatteringMatrix3D_adjoint_eq_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_adjoint_eq_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.scatteringMatrix3D_contractive_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_contractive_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.scatteringMatrix3D_mem_unitary_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_mem_unitary_of_lossless

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.farFieldOp3D_isStarNormal_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_isStarNormal_of_lossless

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND.scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless
