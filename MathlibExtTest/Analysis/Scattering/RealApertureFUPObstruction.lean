/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RealApertureFUPObstruction

/-!
# The Born-branch FUP hypothesis fails for every bounded aperture: API Checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.RealApertureFUPObstruction` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RealApertureFUPObstruction

open MathlibExt.Analysis.Scattering.RealApertureFUPObstruction

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.norm_modIndicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_modIndicator

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.aestronglyMeasurable_modIndicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_modIndicator

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.integrable_modIndicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_modIndicator

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.memLp_modIndicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_modIndicator

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.fourier_modIndicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_modIndicator

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.exists_fourier_modIndicator_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fourier_modIndicator_small

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.norm_spatialProj_mul_spectralProj_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialProj_mul_spectralProj_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.not_norm_spatialProj_mul_spectralProj_le_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_norm_spatialProj_mul_spectralProj_le_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.not_norm_spatialProj_mul_spectralProj_jointMask_le_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_norm_spatialProj_mul_spectralProj_jointMask_le_of_ewald

/--
info: 'MathlibExt.Analysis.Scattering.RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_branch_fup_hypothesis_false_of_ewald

end MathlibExtTest.Analysis.Scattering.RealApertureFUPObstruction
