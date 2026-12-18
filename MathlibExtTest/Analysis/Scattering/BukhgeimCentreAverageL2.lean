/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2

/-!
# Bukhgeim Centre Average L2: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCentreAverageL2

open MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.swapToC_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.swapToC_apply

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.measurePreserving_swapToC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.measurePreserving_swapToC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.norm_chirpedOnC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.norm_chirpedOnC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.integrable_chirpedOnC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.integrable_chirpedOnC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.memLp_two_chirpedOnC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.memLp_two_chirpedOnC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.centreAvg_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.centreAvg_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.integral_norm_sq_centreAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2.integral_norm_sq_centreAvg

end MathlibExtTest.Analysis.Scattering.BukhgeimCentreAverageL2
