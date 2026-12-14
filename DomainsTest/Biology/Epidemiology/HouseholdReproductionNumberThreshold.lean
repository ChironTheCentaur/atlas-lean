/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold

/-! # Tests for household epidemic `R₀` growth, characteristic root, and threshold theorems -/

namespace DomainsTest.Biology.Epidemiology.HouseholdReproductionNumberThreshold

open Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold

/-- info: 'Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold.tendsto_expectedCases_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_expectedCases_rpow

/-- info: 'Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold.existsUnique_root_eq_spectralRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_root_eq_spectralRadius

/-- info: 'Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold.spectralRadius_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms spectralRadius_threshold

/-- info: 'Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold.extinctionProb_lt_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extinctionProb_lt_one_iff

end DomainsTest.Biology.Epidemiology.HouseholdReproductionNumberThreshold
