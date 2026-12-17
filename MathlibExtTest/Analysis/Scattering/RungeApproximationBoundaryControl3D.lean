/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D`

Axiom hygiene for the Runge / unique-continuation duality, the control-cost characterization,
and the partial-boundary Alessandrini Fourier recovery with logarithmic stability in `ℝ³`.
-/

namespace MathlibExtTest.Analysis.Scattering.RungeApproximationBoundaryControl3D

open MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.denseRange_iff_adjoint_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denseRange_iff_adjoint_injective

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.runge_dual_estimate_of_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_dual_estimate_of_approx

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.exists_inner_eq_mul_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_inner_eq_mul_norm

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.runge_approx_of_dual_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_approx_of_dual_estimate

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.runge_cost_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_cost_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.runge_exp_cost_of_log_ucp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_exp_cost_of_log_ucp

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.runge_approx_iff_dual_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_approx_iff_dual_estimate

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.norm_exp_neg_I_mul_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_neg_I_mul_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.norm_cgoPlaneWaveND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWaveND_le

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.cgo_pair_helmholtz_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_pair_helmholtz_3D

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.alessandrini_product_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alessandrini_product_approx

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.partial_boundary_fourier_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partial_boundary_fourier_recovery

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.mul_exp_half_log_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_exp_half_log_inv

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.partial_boundary_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partial_boundary_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.RungeApproximationBoundaryControl3D.runge_boundary_control_capstone_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_boundary_control_capstone_3D

end MathlibExtTest.Analysis.Scattering.RungeApproximationBoundaryControl3D
