/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND

/-!
# Axiom-Hygiene Tests for `FiniteDimGalerkinGaussNewtonReconND` (Track A Step 21)

Verifies that all core theorems of the 100% finite-dimensional projected Galerkin–Neumann
Gauss–Newton diffraction tomography solver (`ZERO Ring.inverse`, `ZERO` continuous integrals,
`∀ d ≥ 3`) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND

open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND

/-- info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND.galerkinJacobianPolySolver_apply_deriv_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms galerkinJacobianPolySolver_apply_deriv_proj

/-- info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND.norm_galerkinGaussNewtonStep_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_galerkinGaussNewtonStep_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND.exists_galerkinGaussNewton_warmStart_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_galerkinGaussNewton_warmStart_refinement

/-- info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND.finrank_galerkinLatticeSubspaceND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_galerkinLatticeSubspaceND_le

/-- info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND.norm_sub_galerkinLatticeProjND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sub_galerkinLatticeProjND_le

/-- info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND.twoStage_finiteDimGalerkin_diffraction_tomography_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_finiteDimGalerkin_diffraction_tomography_ND

/-- info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND.twoStage_finiteDimGalerkin_optimal_linear_floor_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_finiteDimGalerkin_optimal_linear_floor_ND

end MathlibExtTest.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
