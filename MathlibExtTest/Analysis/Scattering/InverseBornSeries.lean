/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Closed-form Inverse Born Series and Fourier Diffraction Theorem: API and axiom checks

Verifies the headline signatures of `MathlibExt.Analysis.Scattering.InverseBornSeries` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.InverseBornSeries

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem

/--
info: 'MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem.hasSum_forwardBornSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_forwardBornSeries

/--
info: 'MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem.inverseBornSeries_recovers_of_data_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverseBornSeries_recovers_of_data_bound

/--
info: 'MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem.inverseBornSeries_recovers_of_contrast_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverseBornSeries_recovers_of_contrast_bound

/--
info: 'MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem.norm_invBornSum_sub_partial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_invBornSum_sub_partial_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem.norm_invBornSum_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_invBornSum_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseBornSeries.ewald_ball_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewald_ball_coverage

/--
info: 'MathlibExt.Analysis.Scattering.InverseBornSeries.eq_of_bornAmplitude_eq_of_ewaldBandlimited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_bornAmplitude_eq_of_ewaldBandlimited

end MathlibExtTest.Analysis.Scattering.InverseBornSeries
