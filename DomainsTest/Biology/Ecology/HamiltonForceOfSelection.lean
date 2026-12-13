/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HamiltonForceOfSelection

/-!
# Tests for Hamilton's force of selection
-/

namespace DomainsTest.Biology.Ecology.HamiltonForceOfSelection

/--
info: 'WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted.hasDerivAt_root_log_survival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted.hasDerivAt_root_log_survival

/--
info: 'WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted.hasDerivAt_root_fecundity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted.hasDerivAt_root_fecundity

/--
info: 'WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted.survivalIndicator_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted.survivalIndicator_antitone

end DomainsTest.Biology.Ecology.HamiltonForceOfSelection
