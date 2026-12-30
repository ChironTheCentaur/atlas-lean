/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RegularScale
public import Mathlib

/-!
# Tests for `Scaling.RegularScale`

Axiom audit of 3 declarations (standard axioms only), and spread scales on `ℤ³` written out.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RegularScale

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_spreadScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.exists_spreadScale

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_subseq_ising_moments_tendsto_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.exists_subseq_ising_moments_tendsto_spread

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_subseq_ising_moments_tendsto_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.exists_subseq_ising_moments_tendsto_comp

open StatMech.Ising.Scaling in
/-- Spread scales on `ℤ³`, written out: the critical box sum doubles between `n` and `4 n` for
arbitrarily large `n`. -/
example (N : ℕ) : ∃ n, N < n ∧
    2 * ∑ x ∈ symBox 3 n, critG 3 x ≤ ∑ x ∈ symBox 3 (4 * n), critG 3 x :=
  StatMech.Ising.Scaling.Transfer.exists_spreadScale (by norm_num) N

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RegularScale
