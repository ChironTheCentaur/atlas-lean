/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.FutileCycleSteadyStates
import WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

set_option autoImplicit false

namespace DomainsTest.Biology.Biophysics.FutileCycleSteadyStates

/--
info: 'Domains.Biology.Biophysics.FutileCycleSteadyStates.encard_positiveSteadyStates_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Biophysics.FutileCycleSteadyStates.encard_positiveSteadyStates_le

/--
info: 'WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted.encard_positiveSteadyStates_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted.encard_positiveSteadyStates_le

end DomainsTest.Biology.Biophysics.FutileCycleSteadyStates
