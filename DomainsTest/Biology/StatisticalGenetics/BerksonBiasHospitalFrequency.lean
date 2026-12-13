/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequency

/-!
# Tests for Berkson's bias hospital frequency theorems
-/

open WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted

/--
info: 'WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted.hospitalFrequency_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hospitalFrequency_lt

/--
info: 'WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted.hospitalFrequency_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hospitalFrequency_tables

/--
info: 'WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted.hospitalFrequency_eq_of_rate_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hospitalFrequency_eq_of_rate_zero

/--
info: 'WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted.hospitalFrequency_eq_of_equal_rates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hospitalFrequency_eq_of_equal_rates
