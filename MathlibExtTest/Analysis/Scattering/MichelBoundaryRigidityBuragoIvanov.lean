/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov

namespace MathlibExtTest.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov

open MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov

/-! Axiom audit tests for `MichelBoundaryRigidityBuragoIvanov` (`AH48`). -/

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.metricPullbackDefect_coord_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPullbackDefect_coord_invariant

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.metricPullbackDefect_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPullbackDefect_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.metricPullbackDefect_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPullbackDefect_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.hadamard_amgm_det_le_sqrt_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hadamard_amgm_det_le_sqrt_det

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.quantitative_spectral_amgm_defect_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quantitative_spectral_amgm_defect_ND

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.hadamard_amgm_equality_iff_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hadamard_amgm_equality_iff_ND

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.riemDist_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.riemDist_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_self

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.riemDist_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_symm

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.riemDist_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_triangle

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.mcshaneExt_eq_on_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mcshaneExt_eq_on_bdry

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.mcshaneExt_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mcshaneExt_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.gradVec_quadForm_inv_le_one_of_riemDist_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_quadForm_inv_le_one_of_riemDist_lip

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.trace_jacobian_le_dim_of_grad_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_jacobian_le_dim_of_grad_le_one

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.trace_jacobian_le_dim_of_riemDist_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_jacobian_le_dim_of_riemDist_lip

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.piolaDiv_eq_det_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms piolaDiv_eq_det_3D

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.integral_det_fderiv_box_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_det_fderiv_box_3D

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.burago_ivanov_filling_volume_minimality_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms burago_ivanov_filling_volume_minimality_3D

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.burago_ivanov_quantitative_L2_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms burago_ivanov_quantitative_L2_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.michel_boundary_rigidity_burago_ivanov_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms michel_boundary_rigidity_burago_ivanov_3D

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.michel_boundary_rigidity_from_mcshane_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms michel_boundary_rigidity_from_mcshane_3D

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.michel_metric_domination_stability_and_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms michel_metric_domination_stability_and_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.michel_boundary_rigidity_burago_ivanov_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms michel_boundary_rigidity_burago_ivanov_capstone

end MathlibExtTest.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov
