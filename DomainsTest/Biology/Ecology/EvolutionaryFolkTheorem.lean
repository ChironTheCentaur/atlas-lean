/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EvolutionaryFolkTheorem

/-!
# Tests for the folk theorem of evolutionary game dynamics
-/

open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

/--
info: 'WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.IsNash.replicatorField_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsNash.replicatorField_eq_zero

/--
info: 'WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.IsStrictNash.asymptoticallyStable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsStrictNash.asymptoticallyStable

/--
info: 'WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.isNash_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNash_of_tendsto
