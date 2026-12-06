/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel
import Mathlib.Tactic.NormNum

/-!
# Tests for the Mantel–Haenszel summary chi-square and odds ratio
-/

@[expose] public section

open WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel

-- For a single stratum with (A, B, C, D) = (4, 2, 1, 3), the common odds ratio is 6.
example : summaryOddsRatio (K := 1) (fun _ => 4) (fun _ => 2) (fun _ => 1) (fun _ => 3) = 6 := by
  exact summaryOddsRatio_eq_of_common (fun _ => 4) (fun _ => 2) (fun _ => 1) (fun _ => 3) 6
    (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)

/--
info: 'WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.correctedChiSquare_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.correctedChiSquare_eq

/--
info: 'WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.summaryOddsRatio_eq_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.summaryOddsRatio_eq_weighted

/--
info: 'WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.summaryOddsRatio_eq_of_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.summaryOddsRatio_eq_of_common

/--
info: 'WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.summaryChiSquare_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted.summaryChiSquare_eq_zero_iff

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel
