/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D

/-!
# Axiom-Purity & Witness Tests for `NonRadialNonlinearJetRigidity3D` (`NC-6`)
-/

open MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_grazing_concavity_dist_upper_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_grazing_concavity_dist_upper_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_grazing_dist_ge_implies_xray_nonneg_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_grazing_dist_ge_implies_xray_nonneg_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_nonlinear_bdry_one_sided_tan_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_bdry_one_sided_tan_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_nonlinear_bdry_holder_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_bdry_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_nonlinear_order_m_jet_nonneg_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_order_m_jet_nonneg_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_nonlinear_all_order_jets_vanish_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_all_order_jets_vanish_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_nonlinear_outer_shell_analytic_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_outer_shell_analytic_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonradial_nonlinear_diffeo_outer_shell_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_diffeo_outer_shell_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D.nonRadialAnisoCurvedMetric3D_pair_nonlinear_rigidity_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_pair_nonlinear_rigidity_witness_3D

-- Smoke test: concrete non-radial off-diagonal anisotropic curved 3D pair witness `ε₁ = -1/10, ε₂ = 1/10`
example :=
  nonRadialAnisoCurvedMetric3D_pair_nonlinear_rigidity_witness_3D
    (ε₁ := -(1 / 10 : ℝ)) (ε₂ := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
