/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ToricDynamicalSystems

/-!
# Tests for `Domains.Biology.Biophysics.ToricDynamicalSystems`
-/

namespace DomainsTest.Biology.Biophysics.ToricDynamicalSystems

open WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted

/--
info: 'WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted.moduliIdeal_eq_toricIdeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moduliIdeal_eq_toricIdeal

/--
info: 'WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted.height_toricIdeal_cayley' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms height_toricIdeal_cayley

end DomainsTest.Biology.Biophysics.ToricDynamicalSystems
