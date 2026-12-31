/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D

/-!
# Axiom-Purity & Witness Tests for `NonRadialCarlemanLayerStripping3D` (`NC-7`)
-/

open MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D.collar_ablated_interior_grazing_xray_nonneg_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_ablated_interior_grazing_xray_nonneg_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D.nonradial_nonlinear_multilayer_outer_shell_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_multilayer_outer_shell_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D.nonradial_nonlinear_nonanalytic_factorized_bump_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_nonlinear_nonanalytic_factorized_bump_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D.nonradial_outer_shell_carleman_transport_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_outer_shell_carleman_transport_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D.flatBump1D_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatBump1D_continuous

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D.nonRadialAnisoCurvedMetric3D_flat_bump_nonlinear_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_flat_bump_nonlinear_witness_3D

-- Smoke test: concrete non-analytic flat-bump witness `ε = 1/10, c = -1/10`
example :=
  nonRadialAnisoCurvedMetric3D_flat_bump_nonlinear_witness_3D
    (ε := (1 / 10 : ℝ)) (c := -(1 / 10 : ℝ)) (by norm_num) (by norm_num)
