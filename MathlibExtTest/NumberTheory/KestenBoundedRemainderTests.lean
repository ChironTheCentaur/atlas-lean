/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KestenBoundedRemainder

/-!
# Tests for `MathlibExt.NumberTheory.KestenBoundedRemainder`
-/

namespace MathlibExtTest.NumberTheory.KestenBoundedRemainderTests

open MathlibExt.NumberTheory.KestenBoundedRemainder

example {α u v : ℝ} (hα : Irrational α) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hC : ∃ C : ℝ, ∀ n : ℕ,
      |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (α * m) ∈ Set.Ico u v}.ncard : ℝ) -
        n * (v - u)| ≤ C) :
    ∃ k j : ℤ, v - u = k * α + j :=
  kesten_bounded_remainder_interval_length hα hu huv hv hC

/--
info: 'MathlibExt.NumberTheory.KestenBoundedRemainder.kesten_bounded_remainder_interval_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kesten_bounded_remainder_interval_length

end MathlibExtTest.NumberTheory.KestenBoundedRemainderTests
