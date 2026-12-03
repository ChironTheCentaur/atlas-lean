/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra
public import PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra`

* The zero log-symbol is geometric, and the exact identity specializes to it.
* McCoy–Wu's log-coefficients at `β = 1` are geometric, so their normalized Toeplitz
  determinants converge with no hypothesis.
* The Lipschitz bound for `det (I + A)` at `A = B` and the reduction of PR #36's hypothesis.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra

open StatMech StatMech.Onsager StatMech.Onsager.Szego Filter Topology

lemma geomLog_zero : GeomLog (fun _ => 0) :=
  ⟨0, 1 / 2, by norm_num, by norm_num, fun k => by simp⟩

example (N : ℕ) :
    toeplitzDet (expSymbol fun _ => 0) N =
      Complex.exp (N * 0) * cornerDet (szegoK fun _ => 0) N :=
  toeplitzDet_expSymbol_eq geomLog_zero N

example : GeomLog (yangLogCoeff 1) :=
  geomLog_yangLogCoeff
    PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge.one_gt_betaC

example : ∃ L, Tendsto (fun N : ℕ => toeplitzDet (expSymbol (yangLogCoeff 1)) N /
    Complex.exp (N * yangLogCoeff 1 0)) atTop (𝓝 L) :=
  exists_tendsto_toeplitzDet_div (geomLog_yangLogCoeff
    PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge.one_gt_betaC)

example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ‖(1 + A).det - (1 + A).det‖ ≤
    (∑ i, ∑ j, ‖A i j - A i j‖) * Real.exp (∑ i, ∑ j, (‖A i j‖ + ‖A i j‖)) :=
  norm_det_one_add_sub_le A A

example (H : YangLatticeHypotheses) : YangLatticeHypothesesF := yangLatticeHypothesesF_of H

example (H : YangLatticeHypothesesF) :
    Tendsto (fun β => Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
      (𝓝[>] ons_betaC) (𝓝 yangAmplitude) :=
  ising2D_magnetization_div_rpow_tendsto_of_fredholm H

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra
