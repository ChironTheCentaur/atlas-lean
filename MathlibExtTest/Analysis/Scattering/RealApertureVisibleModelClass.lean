/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass

/-!
# A bounded aperture meets restricted visibility: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RealApertureVisibleModelClass

open MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.visibleOn_span_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_span_singleton

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.modIndicator_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modIndicator_zero

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.indicatorL2_mem_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicatorL2_mem_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.fourier_modIndicator_zero_apply_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_modIndicator_zero_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.spectralProj_indicatorL2_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralProj_indicatorL2_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.indicatorL2_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicatorL2_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.measurableSet_ewaldBallMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_ewaldBallMask

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.exists_visible_modelClass_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_visible_modelClass_of_ewald

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.exists_ne_zero_mul_norm_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_zero_mul_norm_lt

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.exists_nonzero_recovered_contrast_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonzero_recovered_contrast_of_ewald

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass.exists_nonzero_recovered_contrast_ewaldBallMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonzero_recovered_contrast_ewaldBallMask

end MathlibExtTest.Analysis.Scattering.RealApertureVisibleModelClass
