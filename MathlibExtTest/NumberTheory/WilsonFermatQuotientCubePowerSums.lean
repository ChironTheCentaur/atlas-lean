/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.NumberTheory.WilsonFaulhaberWanted

/-! # Tests for Levaillant Lemma 3 (`wilson_mod_prime_cube_power_sums`) -/

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.WilsonFermatQuotientCubePowerSums

example (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    padicNorm p ((Nat.factorial (p - 1) : ℚ) -
      (-1 - ((∑ i ∈ Finset.Icc 1 (p - 1), (i : ℚ) ^ (p - 1)) ^ 2 +
          ∑ i ∈ Finset.Icc 1 (p - 1), ((i : ℚ) ^ (p - 1)) ^ 2) / 2 +
        (2 * p + 1) * ∑ i ∈ Finset.Icc 1 (p - 1), (i : ℚ) ^ (p - 1) -
        (p - 1) * (3 / 2 * p + 1))) ≤
      (p : ℚ) ^ (-3 : ℤ) :=
  MathlibExt.NumberTheory.WilsonFaulhaberWanted.wilson_mod_prime_cube_power_sums p hp hp2

/--
info: 'MathlibExt.NumberTheory.WilsonFaulhaberWanted.wilson_mod_prime_cube_power_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.NumberTheory.WilsonFaulhaberWanted.wilson_mod_prime_cube_power_sums

end MathlibExtTest.NumberTheory.WilsonFermatQuotientCubePowerSums
