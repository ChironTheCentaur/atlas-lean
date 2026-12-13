/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAizenmanGrahamProof

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAizenmanGrahamProof`

* The coincidence term is at most `2d B χ_Λ`.
* The old box hypothesis implies the weaker one.
* The 4D log-ratio exponent from the weaker box hypothesis alone.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingBoxAizenmanGrahamProof

open _root_.StatMech.Ising _root_.StatMech.Ising.Triviality Set

/-- `T_Λ ≤ 2d B χ_Λ` in `d = 4`. -/
example {β : ℝ} (hβ : 0 ≤ β) (hlt : β < _root_.StatMech.Ising.betaC 4) (n : ℕ) :
    bagBoxT 4 n β ≤ (2 * (4 : ℕ) : ℝ) * isingBubble 4 β * isrBoxSusc 4 n β :=
  bag_boxT_le (by norm_num) hβ hlt n

/-- `BoxAizenmanGraham → BoxAizenmanGrahamT`. -/
example {beta0 C : ℝ} (hbeta0 : 0 ≤ beta0) (h : BoxAizenmanGraham 4 beta0 C) :
    BoxAizenmanGrahamT 4 beta0 C :=
  boxAizenmanGrahamT_of_box hbeta0 h

/-- The 4D log-ratio exponent from the weaker box hypothesis alone. -/
example {beta0 C : ℝ} (hbeta0 : 0 < beta0) (hlt : beta0 < _root_.StatMech.Ising.betaC 4)
    (hC : 0 ≤ C) (h : BoxAizenmanGrahamT 4 beta0 C) :
    Filter.Tendsto (fun β => Real.log (isingSusc 4 β) /
        Real.log (1 / (_root_.StatMech.Ising.betaC 4 - β)))
      (nhdsWithin (_root_.StatMech.Ising.betaC 4) (Iio (_root_.StatMech.Ising.betaC 4)))
      (nhds 1) :=
  ising4dSusc_log_ratio_tendsto_one_of_boxT hbeta0 hlt hC h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingBoxAizenmanGrahamProof
