/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianDomination
public import Mathlib

/-!
# Tests for `Scaling.GaussianDomination`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.GaussianDomination

/--
info: 'StatMech.Ising.Scaling.Transfer.spinCorr_newman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Transfer.spinCorr_newman

/--
info: 'StatMech.Ising.Scaling.Transfer.integral_pow_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Transfer.integral_pow_add_two_le

/--
info: 'StatMech.Ising.Scaling.Transfer.integral_even_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Transfer.integral_even_pow_le

open MeasureTheory StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection

/-- The fourth moment: `𝔼 Φ⁴ ≤ 3 (𝔼 Φ²)²` for nonnegative weights. -/
example {d n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → Site d) :
    ∫ ω, (∑ i, w i * spin ω (x i)) ^ 4 ∂(critFree d) ≤
      3 * (∫ ω, (∑ i, w i * spin ω (x i)) ^ 2 ∂(critFree d)) ^ 2 :=
  integral_even_pow_le_of_nonneg hw x 2

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.GaussianDomination
