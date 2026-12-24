/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepUniformBound
public import Mathlib

/-!
# Tests for `Scaling.SepUniformLattice` and `Scaling.SepUniformBound`

Axiom audit of the headlines (standard axioms only), and the pinned shapes of the conclusion
(`SepUniformBound` of #1219, unchanged) and of the named input `GaussianMomentBound`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepUniformBound

open StatMech.Lattice StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.SepUniform StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Transfer.critG_mul_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critG_mul_cube_le

/--
info: 'StatMech.Ising.Scaling.Transfer.normCorr_two_le_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms normCorr_two_le_of_sep

/--
info: 'StatMech.Ising.Scaling.Transfer.abs_normCorr_le_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_normCorr_le_of_sep

/--
info: 'StatMech.Ising.Scaling.SepUniform.abs_S_le_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_S_le_of_sep

/--
info: 'StatMech.Ising.Scaling.SepUniform.IsSepDensity.eqOn_sepSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsSepDensity.eqOn_sepSet

/--
info: 'StatMech.Ising.Scaling.SepUniform.sepUniformBound_of_isSepDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepUniformBound_of_isSepDensity

/--
info: 'StatMech.Ising.Scaling.SepUniform.sepUniformBound_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepUniformBound_S

/--
info: 'StatMech.Ising.Scaling.SepUniform.evenQBounded_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQBounded_S

/-- The conclusion is `SepUniformBound` exactly as #1219 pins it. -/
example (S : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ) :
    SepUniformBound S ↔ ∀ n (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ x : Fin n → Fin 3 → ℝ,
      (∀ a b, a ≠ b → δ ≤ dist (x a) (x b)) → |S n x| ≤ C :=
  Iff.rfl

/-- The named input (R2), as agreed with the Gaussian-bound thread. -/
example : GaussianMomentBound 3 ↔
    ((∀ (k : ℕ) (X : Fin k → Site 3), Odd k → spinCorr 3 k X = 0) ∧
      ∀ (k : ℕ) (X : Fin k → Site 3) (M : ℝ),
        (∀ a b, a ≠ b → spinCorr 3 2 ![X a, X b] ≤ M) →
        |spinCorr 3 k X| ≤ ((k - 1).doubleFactorial : ℝ) * M ^ (k / 2)) :=
  Iff.rfl

/-- The density family covered: any family of separated densities in the sense of
`IsSepDensity` (the pinned definition, unchanged). -/
example [MomentScales 3] (hG : GaussianMomentBound 3) (S' : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity (by norm_num : 2 < 3) n (S' n)) : SepUniformBound S' :=
  sepUniformBound_of_isSepDensity hG S' hS

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepUniformBound
