/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Algebra.AbelRuffiniWanted

namespace MathlibExtTest.Algebra.AbelRuffini

open Polynomial MathlibExt.Algebra.AbelRuffiniWanted

example (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℚ[X], p.natDegree = n → ∀ x : ℂ, aeval x p = 0 →
        x ∈ solvableByRad ℚ ℂ) ↔ n ≤ 4 :=
  abel_ruffini n hn

/-- info: 'MathlibExt.Algebra.AbelRuffiniWanted.abel_ruffini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Algebra.AbelRuffiniWanted.abel_ruffini

end MathlibExtTest.Algebra.AbelRuffini
