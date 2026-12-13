/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleCLT
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleCLT`

* The diagonal quadruple is not separated at any scale `L ≥ 1`.
* Every quadruple is separated at scale `0`.
* The rate `(2 L + 1)⁴ / (2R+1)² → 0` for a constant separation scale.
* The ball count of the sup-distance at radius `0` is at most `1`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleCLT

open StatMech.Ising.Triviality Filter

-- The diagonal is excluded from the separated hypothesis once `L ≥ 1`.
example (S : Finset (StatMech.Lattice.Site 4)) (x : {v // v ∈ S}) :
    ¬ Separated4 (fun a b : {v // v ∈ S} => supDist a.1 b.1) 1 x x x x :=
  not_separated4_diag le_rfl x

-- At scale `0` the separation condition is empty.
example (x₁ x₂ x₃ x₄ : Fin 3) (ρ : Fin 3 → Fin 3 → ℕ) : Separated4 ρ 0 x₁ x₂ x₃ x₄ := by
  simp [Separated4]

-- A constant separation scale satisfies the rate hypothesis.
example : Tendsto (fun R : ℕ => (2 * ((fun _ : ℕ => 3) R : ℝ) + 1) ^ 4 / (2 * R + 1) ^ 2)
    atTop (nhds 0) := by
  refine separation_rate_tendsto_zero (fun _ => 3) ?_
  norm_num
  exact (tendsto_const_nhds (x := (9 : ℝ))).div_atTop tendsto_natCast_atTop_atTop

-- Radius-`0` balls are empty.
example (S : Finset (StatMech.Lattice.Site 4)) (a : {v // v ∈ S}) :
    ((Finset.univ.filter fun b : {v // v ∈ S} => supDist a.1 b.1 < 0).card : ℝ) ≤ 1 := by
  simp

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleCLT
