/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLattice

/-! Tests for `ContinuumTransferLattice`: the `ℤ³` instances of the uniform `L^p` bound (Qiu,
eq. (blockbound) for tests, `p ≥ 2`), the Lipschitz bound, the nonzero second moment, and an axiom
audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferLattice

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection MeasureTheory

/-- On `ℤ³` with tests supported in `[-1, 1]^3`, `|f| ≤ 1`: `⟨|Φ_n f|^p⟩ ≤ 2 (√(8·10³·3³ p))^p`. -/
example {n : ℕ} (hn : 2 ≤ n) {f : (Fin 3 → ℝ) → ℝ} (hf : ∀ y, |f y| ≤ 1) {p : ℝ} (hp : 2 ≤ p) :
    ∫ ω, |latticeField 3 1 n f ω| ^ p ∂(critFree 3) ≤
      2 * (Real.sqrt (8 * ((4 * (2 * 1) + 2 : ℕ) : ℝ) ^ 3 * ((2 * 1 + 1 : ℕ) : ℝ) ^ 3 * p) * 1)
        ^ p :=
  latticeField_moment_le (by norm_num) 1 hn hf (by linarith)

/-- The zero test gives the zero field. -/
example (A n : ℕ) (ω : ConfigSpace (Site 3)) : latticeField 3 A n 0 ω = 0 := by
  simp [latticeField, rescaledSum, latticeWeighted, testWeights]

/-- The second moment lower bound on `ℤ³`: `⟨Φ_n(f)^2⟩ ≥ 8`. -/
example {n : ℕ} (hn : 1 ≤ n) {f : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, (∀ i, |y i| ≤ 2) → f y = 1) :
    (8 : ℝ) ≤ ∫ ω, latticeField 3 2 n f ω ^ 2 ∂(critFree 3) := by
  have := latticeField_sq_ge (d := 3) (by norm_num) le_rfl hn hf0 hf1
  norm_num at this; exact this

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeField_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeField_moment_le

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeField_sub_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeField_sub_moment_le

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeField_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeField_sq_ge

/--
info: 'StatMech.Ising.Scaling.Transfer.rescaledSum_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rescaledSum_eq_of_le

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeField_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeField_add

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferLattice
