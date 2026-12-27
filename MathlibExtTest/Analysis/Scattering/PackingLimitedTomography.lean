/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.PackingLimitedTomography

/-!
# Packing-limited multi-sphere tomography and CKMRV radial shells: API checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.PackingLimitedTomography` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PackingLimitedTomography

open MathlibExt.Analysis.Scattering.PackingLimitedTomography

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.porousOnBalls_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnBalls_mono

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.porousOnLines_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnLines_mono

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.measurableSet_multiSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_multiSphere

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.multiSphere_subset_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiSphere_subset_cube

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.porousOnBalls_multiSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnBalls_multiSphere

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.multiSphere_closedForm_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiSphere_closedForm_superResolution

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.superEwaldMask_outside_ewaldBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms superEwaldMask_outside_ewaldBall

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.superEwaldMask_subset_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms superEwaldMask_subset_cube

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.porousOnLines_superEwaldMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnLines_superEwaldMask

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.volume_multiSphere_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_multiSphere_pos

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.multiSphere_superEwald_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiSphere_superEwald_nonvacuous

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.packingLimitedTomography_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms packingLimitedTomography_four

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.packingLimitedTomography_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms packingLimitedTomography_eight

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.packingLimitedTomography_twentyFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms packingLimitedTomography_twentyFour

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.radialShell_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialShell_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.radialShell_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialShell_reconstruction

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.radialShell_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialShell_eight

/--
info: 'MathlibExt.Analysis.Scattering.PackingLimitedTomography.radialShell_twentyFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialShell_twentyFour

end MathlibExtTest.Analysis.Scattering.PackingLimitedTomography
