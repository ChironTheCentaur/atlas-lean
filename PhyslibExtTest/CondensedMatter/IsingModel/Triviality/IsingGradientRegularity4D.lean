/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingGradientRegularity4D
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingGradientRegularity4D`

* The torus embedding of `r e_i + y`.
* The infinite-volume gradient bound from the torus limit, at `β` and from below `β₀`.
* The `C / r³` gradient bound at `β_c(4)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingGradientRegularity4D

open StatMech StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Triviality

example (i : Fin 4) (y : Lattice.Site 4) :
    isingSiteToDyadicTorus 3 (axisPoint i 5 + y) =
      isingTorusCoordinateShift i 5 + isingSiteToDyadicTorus 3 y :=
  isingSiteToDyadicTorus_axis_add 3 i 5 y

example {β : ℝ} (hβ : 0 ≤ β) (hlim : IsingTorusTwoPointLimit 4 β) (i : Fin 4)
    (y : Lattice.Site 4) (hy : y i = 0) :
    |freePhysTwoPoint 4 β (axisPoint i 7 + y) - freePhysTwoPoint 4 β (axisPoint i (7 + 1) + y)| ≤
      (2 / (7 : ℝ)) * freePhysTwoPoint 4 β (axisPoint i (7 / 2)) :=
  freePhysTwoPoint_gradient_le_of_torusLimit hβ hlim i y hy (by norm_num)

example (hlim : IsingTorusTwoPointLimitBelow 4 (Ising.betaC 4)) (i : Fin 4)
    (y : Lattice.Site 4) (hy : y i = 0) :
    |freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i 3 + y) -
        freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i (3 + 1) + y)| ≤
      (2 / (3 : ℝ)) * freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i (3 / 2)) :=
  freePhysTwoPoint_gradient_le_of_torusLimitBelow betaC_four_pos hlim i y hy (by norm_num)

example (hlim : IsingTorusTwoPointLimitBelow 4 (Ising.betaC 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 4) (y : Lattice.Site 4), y i = 0 → ∀ r : ℕ, 2 ≤ r →
      |freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i r + y) -
          freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i (r + 1) + y)| ≤ C / (r : ℝ) ^ 3 :=
  ising4d_critical_gradient_le hlim

example : (2 / (6 : ℝ)) * (1 / ((6 / 2 : ℕ) : ℝ) ^ 2) ≤ 32 / (6 : ℝ) ^ 3 :=
  two_div_mul_inv_half_sq_le (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingGradientRegularity4D
