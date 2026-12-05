/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergePiecesClosure
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergePiecesClosure`

* Markov over exterior pairs on a two-point space.
* The three named inputs at their trivial constants give `InfVol4BallMergePieces`.
* The global failure Props give the summed failure Prop.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallMergePiecesClosure

open Filter Finset
open StatMech.Ising.Triviality

/-- Markov on `Bool`: `F = (0, 2)`, `S = 1`, `τ = 1`; the bad weight `1` is at most `2`. -/
example : (∑' a : Bool, (1 : ℝ) * (if (if a then (2 : ℝ) else 0) ≤ 1 * 1 then 0 else 1) * 1) ≤
    (∑' a : Bool, (1 : ℝ) * (if a then 2 else 0)) / 1 :=
  tsum_markov_bad_le (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun a => by cases a <;> norm_num) (Summable.of_finite) one_pos

/-- The bad indicator of a conjunction. -/
example :
    (if True ∧ False then (0 : ℝ) else 1) ≤ (if True then 0 else 1) + (if False then 0 else 1) :=
  ite_and_bad_le True False

/-- The trivial inputs give the merge pieces with `ε₂ = 1`, `δ = 1 + 3`. -/
example (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ → ℕ) (c₁ : ℝ)
    (ε₁ : ℕ → ℕ → ℝ) :
    InfVol4BallMergePieces T ρout M r c₁ (fun _ _ => 1 + (2 * 1 + 1) / 1) ε₁ fun _ _ => 1 :=
  ballMergePieces_of_mixing_single_cover (fun _ _ => one_pos)
    (ballInterMixing_trivial T ρout M r c₁ ε₁) (singleTwoCrossings_trivial T ρout M r)
    (pairCoverFailure_trivial T ρout M r)

/-- The global failure Props give the summed failure Prop with `θ = 2θ₁ + θ₂`. -/
example (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ → ℕ) :
    InfVol4BallFailureSum T ρout M r fun _ _ => 2 * 1 + 1 :=
  ballFailureSum_of_single_cover (singleTwoCrossings_trivial T ρout M r)
    (pairCoverFailure_trivial T ρout M r)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallMergePiecesClosure
