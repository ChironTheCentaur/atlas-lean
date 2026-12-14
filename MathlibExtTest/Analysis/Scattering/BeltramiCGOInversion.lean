/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BeltramiCGOInversion

/-!
# Closed-form Beltrami, Astala–Päivärinta, and `∂̄`/CGO inversion: API and soundness checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.BeltramiCGOInversion` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BeltramiCGOInversion

open MathlibExt.Analysis.Scattering.BeltramiCGOInversion

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.norm_beurlingCLM_le_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_beurlingCLM_le_sharp

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.beltrami_closedForm_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beltrami_closedForm_sharp

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.beltrami_closedForm_lipschitz_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beltrami_closedForm_lipschitz_sharp

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.beltrami_closedForm_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beltrami_closedForm_L2

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.astalaPaivarinta_closedForm_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms astalaPaivarinta_closedForm_sharp

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.astalaPaivarinta_closedForm_twoStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms astalaPaivarinta_closedForm_twoStep

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.beltrami_inverseBorn_recovers_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beltrami_inverseBorn_recovers_sharp

/--
info: 'MathlibExt.Analysis.Scattering.BeltramiCGOInversion.cgo_entire_amplitude_of_hormander' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_entire_amplitude_of_hormander

end MathlibExtTest.Analysis.Scattering.BeltramiCGOInversion
