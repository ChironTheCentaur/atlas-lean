/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D

/-! Axiom-purity and smoke tests for `NonRadialGrazingJetRigidity3D` (`NC-5`). -/

open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.grazing_depth_power_integral_bounds_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grazing_depth_power_integral_bounds_1D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.nonradial_grazing_geodesic_bounds_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_grazing_geodesic_bounds_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.nonradial_grazing_bdry_holder_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_grazing_bdry_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.nonradial_grazing_bdry_vanish_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_grazing_bdry_vanish_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.nonradial_grazing_order_m_jet_vanish_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_grazing_order_m_jet_vanish_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.nonradial_grazing_all_order_jets_vanish_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_grazing_all_order_jets_vanish_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.nonradial_outer_shell_radial_analytic_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_outer_shell_radial_analytic_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D.nonRadialAnisoCurvedMetric3D_grazing_rigidity_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_grazing_rigidity_witness_3D

-- Smoke test: concrete non-radial off-diagonal curved 3D grazing boundary stability constant at ε = 1 / 10
example : ∃ C_bdry : ℝ, 0 < C_bdry := by
  obtain ⟨⟨C_bdry, hC_pos, _⟩, _⟩ :=
    nonRadialAnisoCurvedMetric3D_grazing_rigidity_witness_3D (ε := 1 / 10) (by norm_num)
  exact ⟨C_bdry, hC_pos⟩
