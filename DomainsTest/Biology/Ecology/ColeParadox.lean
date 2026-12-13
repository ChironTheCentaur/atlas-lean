/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ColeParadox
import Mathlib.Tactic.NormNum

/-!
# Tests for Cole's paradox
-/

open WantedExt.Biology.Ecology.ColeParadoxWanted

namespace DomainsTest.Biology.Ecology.ColeParadox

example : HasSum (fun x : ℕ => (2 : ℝ) * (3 : ℝ)⁻¹ ^ (x + 1)) 1 :=
  (perennial_hasSum_iff (b := 2) (lam := 3) (by norm_num) (by norm_num)).mpr (by norm_num)

/--
info: 'WantedExt.Biology.Ecology.ColeParadoxWanted.perennial_hasSum_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.ColeParadoxWanted.perennial_hasSum_iff

/--
info: 'WantedExt.Biology.Ecology.ColeParadoxWanted.log_annual_eq_log_perennial_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WantedExt.Biology.Ecology.ColeParadoxWanted.log_annual_eq_log_perennial_iff

end DomainsTest.Biology.Ecology.ColeParadox
