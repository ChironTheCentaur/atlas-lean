/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Combinatorics.CatalanSubstInvWanted

namespace MathlibExtTest.Combinatorics.CatalanSubstInv

open MathlibExt.Combinatorics.CatalanSubstInvWanted.Combinatorics
open PowerSeries

example (n : ℕ) :
    haveI : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
      simp [coeff_X, coeff_X_pow]; exact invertibleOne
    coeff (n + 1) (substInv ((X : ℚ⟦X⟧) - X ^ 2)) =
      (Nat.choose (2 * n) n : ℚ) / (↑n + 1) :=
  substInv_X_sub_X_sq_eq_catalan n

/--
info: 'MathlibExt.Combinatorics.CatalanSubstInvWanted.Combinatorics.substInv_X_sub_X_sq_eq_catalan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms substInv_X_sub_X_sq_eq_catalan

end MathlibExtTest.Combinatorics.CatalanSubstInv
