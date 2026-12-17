/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RoughContrastStability

/-!
# Axiom-Hygiene Tests for `RoughContrastStability`

Verifies that every theorem of the rough-contrast stability module (weak boundary-perturbation
far-field bound and its C² consistency corollary) depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.RoughContrastStability

open MathlibExt.Analysis.Scattering.RoughContrastStability

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastStability.continuous_dirDeriv_of_contDiff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_dirDeriv_of_contDiff_one

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastStability.boxBoundaryFluxND_sub_right_of_contDiff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxBoundaryFluxND_sub_right_of_contDiff_one

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastStability.norm_negCgoTestWave3D_le_of_abs_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_negCgoTestWave3D_le_of_abs_inner

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastStability.norm_evalR_cgoVec1_frame_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_evalR_cgoVec1_frame_le

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastStability.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastStability.continuousToLInfR3_eq_contDiffToLInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousToLInfR3_eq_contDiffToLInfR3

/--
info: 'MathlibExt.Analysis.Scattering.RoughContrastStability.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_of_contDiff_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_of_contDiff_two

end MathlibExtTest.Analysis.Scattering.RoughContrastStability
