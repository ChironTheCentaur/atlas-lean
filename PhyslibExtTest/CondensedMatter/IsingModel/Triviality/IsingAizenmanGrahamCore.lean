/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamCore

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamCore`

* The finite-volume hypothesis gives the integrated Aizenman–Graham form in `d = 4`.
* The 4D log-ratio exponent from the box hypothesis alone.
* The `2d χ_Λ²` box form fails on `Λ_0`; the box Gaussian term vanishes there.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamCore

open _root_.StatMech.Ising _root_.StatMech.Ising.Triviality Set

/-- Box hypothesis with `C = 2` gives the integrated form with `c = 8 / 2`. -/
example {beta0 : ℝ} (hbeta0 : 0 ≤ beta0) (h : BoxAizenmanGraham 4 beta0 2) :
    IsingAGIntegrated 4 beta0 ((2 * (4 : ℕ) : ℝ) / max 1 2) :=
  isingAGIntegrated_of_box (by norm_num) hbeta0 (by norm_num) h

/-- The 4D log-ratio exponent from the box hypothesis alone. -/
example {beta0 C : ℝ} (hbeta0 : 0 < beta0) (hlt : beta0 < _root_.StatMech.Ising.betaC 4)
    (hC : 0 ≤ C) (h : BoxAizenmanGraham 4 beta0 C) :
    Filter.Tendsto (fun β => Real.log (isingSusc 4 β) /
        Real.log (1 / (_root_.StatMech.Ising.betaC 4 - β)))
      (nhdsWithin (_root_.StatMech.Ising.betaC 4) (Iio (_root_.StatMech.Ising.betaC 4)))
      (nhds 1) :=
  ising4dSusc_log_ratio_tendsto_one_of_box hbeta0 hlt hC h

/-- Lebowitz on a box: `χ_Λ' ≤ agcBoxGauss`. -/
example (n : ℕ) : ∃ D, HasDerivAt (isrBoxSusc 4 n) D 0 ∧ D ≤ agcBoxGauss 4 n 0 :=
  agc_deriv_le_boxGauss le_rfl n

/-- The `2d χ_Λ²` box form is false on `Λ_0` in `d = 4`, whatever the constant. -/
example : ¬ ((2 * (4 : ℕ) : ℝ) * isrBoxSusc 4 0 1 ^ 2 ≤ 100 * deriv (isrBoxSusc 4 0) 1) :=
  agc_box_two_d_form_false (by norm_num) 100 1

/-- The box Gaussian term vanishes on `Λ_0`. -/
example : agcBoxGauss 4 0 (1 / 3) = 0 := agc_boxGauss_zero 4 (1 / 3)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamCore
