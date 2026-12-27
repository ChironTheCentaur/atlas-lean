/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography

/-!
# Rytov Phase Tomography: API and soundness checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography` and confirms they depend
only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RytovPhaseUnwrappingTomography

open MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.laplacian_cexp_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_cexp_comp

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.laplacian_rytovField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_rytovField

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.helmholtz_iff_riccati' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_iff_riccati

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.incident_mul_rytovPhase1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms incident_mul_rytovPhase1

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytov_quadratic_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytov_quadratic_core

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytovSystem_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytovSystem_bounds

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytov_phase_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytov_phase_core

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytovPhase_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytovPhase_spec

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.helmholtz_riccatiContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_riccatiContrast

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.riccatiContrast_eq_of_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riccatiContrast_eq_of_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.norm_gradSq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gradSq_le

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.norm_riccatiContrast_sub_rytovContrast_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_riccatiContrast_sub_rytovContrast_le

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.norm_rytovContrast_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rytovContrast_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytov_closedForm_inversion_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytov_closedForm_inversion_stability

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.riccati_linPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riccati_linPhase

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.helmholtz_exactPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_exactPhase

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytovContrast_firstRytovPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytovContrast_firstRytovPhase

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.sqrt_one_add_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_one_add_bounds

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytov_vs_born_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytov_vs_born_witness

/--
info: 'MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography.rytov_separates_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rytov_separates_born

end MathlibExtTest.Analysis.Scattering.RytovPhaseUnwrappingTomography
