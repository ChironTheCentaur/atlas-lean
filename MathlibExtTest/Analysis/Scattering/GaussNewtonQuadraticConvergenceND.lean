/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND

/-!
# Axiom & Verification Tests for `GaussNewtonQuadraticConvergenceND`

Verifies that all core Track A Step 13 theorems (closed-form Neumann Jacobian left inverse,
exact quadratic residual identity, doubly-exponential `O(q^{2^n - 1})` Banach Gauss–Newton
convergence, noisy optimal linear `O(δ)` convergence, explicit basin radius, concrete 3D/ND
instantiations, hybrid Inverse-Born warm-start refinement, and flagship synthesis capstone)
depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.GaussNewtonQuadraticConvergenceND

open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.forwardMapDerivLeftInv_comp_forwardMapDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms forwardMapDerivLeftInv_comp_forwardMapDeriv

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.norm_lsGaussNewtonStep_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_lsGaussNewtonStep_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.norm_lsGaussNewtonIter_clean_quadratic_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_lsGaussNewtonIter_clean_quadratic_le

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.tendsto_lsGaussNewtonIter_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_lsGaussNewtonIter_clean

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.norm_lsGaussNewtonIter_noisy_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_lsGaussNewtonIter_noisy_le

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.exists_gaussNewton_basin_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_gaussNewton_basin_radius

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.multiAngle_helmholtz3D_gaussNewton_quadratic_convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_gaussNewton_quadratic_convergence

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.multiAngle_rieszND_gaussNewton_quadratic_convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiAngle_rieszND_gaussNewton_quadratic_convergence

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.invBorn_warmStart_gaussNewton_quadratic_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms invBorn_warmStart_gaussNewton_quadratic_refinement

/-- info: 'MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND.gaussNewton_and_global_realSphere_tomography_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaussNewton_and_global_realSphere_tomography_capstone_ND

end MathlibExtTest.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
