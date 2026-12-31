/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D

/-! Axiom-purity and smoke tests for `CarlemanPestovOuterShell3D` (`NC-4`). -/

open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.carleman_L2_polynomial_stability_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms carleman_L2_polynomial_stability_1D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.vector_carleman_pestov_absorption_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_carleman_pestov_absorption_3D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.nonradial_shell_strict_convex_escape_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_shell_strict_convex_escape_3D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.nonradial_shell_carleman_L2_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_shell_carleman_L2_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.nonradial_shell_carleman_transport_injectivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_shell_carleman_transport_injectivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.nonradial_shell_carleman_vector_absorption_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_shell_carleman_vector_absorption_3D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.nonradial_shell_phase_space_L2_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_shell_phase_space_L2_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D.quadIndex_nonradial_aniso_convex_foliation_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_nonradial_aniso_convex_foliation_witness_3D

-- Smoke test: concrete non-radial, non-conformal, curved 3D metric witness at ε = 1 / 10
example :
    ∃ z₁ ∈ MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.outerShell3D (1 / 2) 1,
    ∃ z₂ ∈ MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.outerShell3D (1 / 2) 1,
      ‖z₁‖ = ‖z₂‖ ∧
      nonRadialAnisoCurvedMetric3D (1 / 10) z₁ ≠ nonRadialAnisoCurvedMetric3D (1 / 10) z₂ :=
  ((quadIndex_nonradial_aniso_convex_foliation_witness_3D (ε := 1 / 10) (by norm_num)).2.2.2.2.2.2.2.2
    (by norm_num)).1
