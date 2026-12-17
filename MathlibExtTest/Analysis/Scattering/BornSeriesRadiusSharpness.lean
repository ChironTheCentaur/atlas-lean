/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness

/-!
# Sharpness of the Born series radius: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BornSeriesRadiusSharpness

open MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.norm_G_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_G_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.bornFieldTerm_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFieldTerm_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.forwardMap_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forwardMap_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.not_summable_bornTerm_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_summable_bornTerm_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.invBornPair_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invBornPair_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.invBornTerm_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invBornTerm_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.hasSum_invBornTerm_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_invBornTerm_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.not_tendsto_invBornTerm_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_tendsto_invBornTerm_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.not_summable_invBornTerm_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_summable_invBornTerm_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.inverseBorn_recovers_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverseBorn_recovers_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.inverseBorn_fails_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverseBorn_fails_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.linearBorn_relErr_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearBorn_relErr_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.linearBorn_relErr_data_rankOneSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearBorn_relErr_data_rankOneSystem

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.exists_scalar_born_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_scalar_born_failure

/--
info: 'MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness.scalar_born_failure_and_cgo_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalar_born_failure_and_cgo_recovery

end MathlibExtTest.Analysis.Scattering.BornSeriesRadiusSharpness
