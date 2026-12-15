/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND`

Axiom hygiene and regression checks for the all-dimension (`d ≥ 3`) physical `S^{d-1}` far-field
to complex-angle CGO inversion and `2d`-face `∂Q_L` boundary-DtN duality bridge.
-/

namespace MathlibExtTest.Analysis.Scattering.ScatteringAmplitudeToCGOND

open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.norm_scatteringAmpComplexND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scatteringAmpComplexND_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.differentiable_scatteringAmpComplexND_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_scatteringAmpComplexND_comp

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.sphereComplexMapND_cgoAngles_eq_inv_cgoVec1ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereComplexMapND_cgoAngles_eq_inv_cgoVec1ND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.scatteringAmpComplexND_eq_of_eq_on_real_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringAmpComplexND_eq_of_eq_on_real_patch

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.physical_farField_cgo_global_uniqueness_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_farField_cgo_global_uniqueness_ND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.farField_noisy_continuation_to_alessandrini_L2_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_noisy_continuation_to_alessandrini_L2_ND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.helmholtz_herglotzWaveND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_herglotzWaveND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.scatteringAmp_cgo_eq_neg_boxBoundaryFlux_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringAmp_cgo_eq_neg_boxBoundaryFlux_ND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.norm_scatteringAmp_cgo_sub_le_of_box_cauchy_perturbation_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scatteringAmp_cgo_sub_le_of_box_cauchy_perturbation_ND

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND.physical_farField_to_cgo_inversion_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_farField_to_cgo_inversion_capstone_ND

end MathlibExtTest.Analysis.Scattering.ScatteringAmplitudeToCGOND
