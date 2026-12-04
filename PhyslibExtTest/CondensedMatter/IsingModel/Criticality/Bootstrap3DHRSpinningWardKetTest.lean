/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardKet

/-! Tests: the spinning three-point Ward ket and the pinned spinning Prop (P39-C4a). -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardKet

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaSpin

/-- The spin-`2` Ward ket at the stress-tensor-like point `Δ = 7/2` solves the Ward identity. -/
example : IsSpinWardKet (ℓ := 2) (7 / 2) e3 (spinWardKet (7 / 2) e3) :=
  isSpinWardKet_spinWardKet (by norm_num) e3

/-- Uniqueness: any solution of the Ward identity is the Ward ket. -/
example (ψ : ℕ → W 4) (h : IsSpinWardKet 6 e3 ψ) : ψ = spinWardKet 6 e3 :=
  spinWardKet_unique (by norm_num) e3 h

/-- Odd levels vanish. -/
example (n : ℕ) : spinWardKet (ℓ := 2) (7 / 2) e3 (2 * n + 1) = 0 :=
  spinWardKet_odd (by norm_num) e3 n

/-- `ψ₀` is pure spin `ℓ`. -/
example : IsSpinSector 0 6 (ward0 (ℓ := 6) e3) := isSpinSector_ward0 e3

/-- The pinned Prop gives #101's completeness Prop. -/
example (hW : HRWardCompletenessSpin 2) : HRVermaCompleteness 2 :=
  hrVermaCompleteness_of_wardSpin (by norm_num) hW

/-- ... and `RadialGegenbauerPositivity`. -/
example (hW : HRWardCompletenessSpin 4) : RadialGegenbauerPositivity 4 :=
  radialGegenbauerPositivity_of_wardSpin (by norm_num) hW

/-- Level `1` of the named Prop: every sector decomposition of `ψ₁` has zero rows. -/
example (P : ℕ → W 2) (hP : ∀ j, IsSpinSector 1 j (P j))
    (hs : spinWardKet (7 / 2) e3 1 = ∑ j ∈ Finset.range (2 + 1 + 1), P j) (m : ℤ) :
    ∑ j ∈ Finset.range (2 + 1 + 1), qfS (7 / 2) 1 (P j) (P j) * legCoeff j m = 0 :=
  (hrWardBlockSpin_rows_zero_one (by norm_num)).2.2 P hP hs m

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardKet
