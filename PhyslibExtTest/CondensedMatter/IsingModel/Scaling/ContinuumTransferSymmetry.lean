/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferRP

/-! Tests for `ContinuumTransferSymmetry` and `ContinuumTransferRP` (rungs T3, T4): `ℤ³` instances
of cubic invariance, translation invariance and reflection positivity of moment limits, and the
check that the headlines use only the standard axioms. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferSymmetry

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection MeasureTheory Filter

/-- On `ℤ³`, a moment limit is invariant under the coordinate swap `(z₀, z₁, z₂) ↦ (z₁, z₀, z₂)`
composed with the sign flip of every coordinate. -/
example {φ : ℕ → ℕ} {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin 3 → ℝ) → ℝ) → ℝ}
    (hM : IsMomentLimit 3 φ M) {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i)
    (f : Fin k → (Fin 3 → ℝ) → ℝ) (hf : ∀ i, Continuous (f i)) :
    M k A (fun i => f i ∘ signedPermR (Equiv.swap 0 1) (fun _ => -1)) = M k A f :=
  hM.signedPerm_invariant A hA f hf _ _

/-- On `ℤ³`, a moment limit of tests supported in `[-1, 1]^3` is invariant under the shift by
`(1/2, 0, 0)` once the boxes have radius `3`. -/
example {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin 3 → ℝ) → ℝ) → ℝ}
    (hM : IsMomentLimit 3 φ M) {k : ℕ} (f : Fin k → (Fin 3 → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) (hs : ∀ i, SupportedIn 1 (f i)) :
    M k (fun _ => 3) (fun i z => f i (z - ![1 / 2, 0, 0])) = M k (fun _ => 3) f :=
  hM.translate_invariant (by norm_num) hφ _ f hf (B := 1) (C := 1) (by norm_num) (by norm_num) hs
    _ (fun j => by fin_cases j <;> norm_num) (fun _ => by norm_num)

/-- Reflection positivity of a moment limit in the mirror `x₀ = 0` of `ℝ³`, one observable. -/
example {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin 3 → ℝ) → ℝ) → ℝ}
    (hM : IsMomentLimit 3 φ M) (g : (Fin 3 → ℝ) → ℝ) (hg : Continuous g)
    (hgs : ∀ z, g z ≠ 0 → 0 ≤ z 0) :
    0 ≤ ∑ _j : Fin 1, ∑ _l : Fin 1, (1 : ℝ) * 1 * M (1 + 1) (Fin.append (fun _ => 1) (fun _ => 1))
      (Fin.append (fun _ => g ∘ (coordReal 0).τ) (fun _ => g)) :=
  hM.reflection_pos_coord hφ 0 (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => g)
    (fun _ _ => le_rfl) (fun _ _ => hg) (fun _ _ => hgs)

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeMoment_signedPerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeMoment_signedPerm

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeMoment_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeMoment_translate

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeMoment_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeMoment_sub_le

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.signedPerm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.signedPerm_invariant

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.translate_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.translate_invariant

/--
info: 'StatMech.Ising.Scaling.Transfer.latticeMoment_reflection_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeMoment_reflection_pos

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.reflection_pos_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.reflection_pos_coord

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.reflection_pos_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.reflection_pos_diag

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.reflection_pos_antiDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.reflection_pos_antiDiag

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferSymmetry
