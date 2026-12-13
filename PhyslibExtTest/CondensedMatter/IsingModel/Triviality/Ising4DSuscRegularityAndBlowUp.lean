/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DSuscRegularityAndBlowUp

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DSuscRegularityAndBlowUp`

* `IsingSuscBlowUp 4` and `IsingSimonLebowitz 4 β₀` hold with no hypothesis.
* `IsingSuscRegular 4 β₀` is equivalent to differentiability of `χ`.
* The 4D mean-field lower bound at a concrete point.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DSuscRegularityAndBlowUp

open _root_.StatMech.Ising _root_.StatMech.Ising.Triviality

/-- Two of the named hypotheses of `Ising4DLogCorrections` hold in `d = 4`. -/
example : IsingSuscBlowUp 4 ∧ IsingSimonLebowitz 4 1 :=
  ⟨isingSuscBlowUp_of_two_le (by norm_num), isingSimonLebowitz_of_nonneg (by norm_num) zero_le_one⟩

/-- Regularity reduces to differentiability. -/
example {beta0 : ℝ} (hbeta0 : 0 ≤ beta0) :
    IsingSuscRegular 4 beta0 ↔ IsingSuscDifferentiable 4 beta0 :=
  isingSuscRegular_iff_differentiable (by norm_num) hbeta0

/-- `γ ≥ 1` at `β = 0` in `d = 4`: `1 / (8 β_c(4)) ≤ χ(0)`. -/
example : 1 / (8 * (_root_.StatMech.Ising.betaC 4 - 0)) ≤ isingSusc 4 0 :=
  ising4dSusc_ge_meanfield le_rfl (isr_betaC_pos (by norm_num))

/-- The integrated Simon–Lebowitz inequality at `s = t` is trivial but well-typed. -/
example {t : ℝ} (ht0 : 0 ≤ t) (ht : t < _root_.StatMech.Ising.betaC 4) :
    (isingSusc 4 t)⁻¹ - (isingSusc 4 t)⁻¹ ≤ (2 * 4 : ℝ) * (t - t) :=
  isingSusc_inv_sub_le (by norm_num) ht0 le_rfl ht

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DSuscRegularityAndBlowUp
