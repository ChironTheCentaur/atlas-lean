/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusGradientRegularity
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusGradientRegularity`

* The scalar pair-weight inequalities behind the spectral argument.
* The slice transfer matrix is positive semidefinite.
* The `O(1/r)` gradient bound on the 4D dyadic torus.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingTorusGradientRegularity

open StatMech StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Triviality

example : TorusTransfer.pairWeight 9 3 2 1 - TorusTransfer.pairWeight 9 4 2 1 ≤
    (2 / (3 : ℝ)) * TorusTransfer.pairWeight 9 1 2 1 :=
  TorusTransfer.pairWeight_sub_le 9 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example {β : ℝ} (hβ : 0 ≤ β) (i0 : Fin 4) :
    (TorusSlice.torusTransfer (K := 3) β i0).PosSemidef :=
  TorusSlice.torusTransfer_posSemidef hβ i0

example {β : ℝ} (hβ : 0 ≤ β) (i0 : Fin 4) (y : IsingDyadicTorus 4 3) (hy : y i0 = 0) :
    |isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 5 + y) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 (5 + 1) + y)| ≤
      (2 / (5 : ℝ)) * isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := 3) i0 (5 / 2)) :=
  isingTorusTwoPoint_gradient_le hβ i0 y hy (by norm_num) (by norm_num)

example {β : ℝ} (hβ : 0 ≤ β) (i0 : Fin 4) (y : IsingDyadicTorus 4 3) (hy : y i0 = 0) :
    |isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 1 + y) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift i0 (1 + 1) + y)| ≤
      isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := 3) i0 1) -
        isingTorusTwoPoint β 0 (isingTorusCoordinateShift (k := 3) i0 (1 + 1)) :=
  isingTorusTwoPoint_gradient_le_axis_sub hβ i0 y hy (by norm_num) (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingTorusGradientRegularity
