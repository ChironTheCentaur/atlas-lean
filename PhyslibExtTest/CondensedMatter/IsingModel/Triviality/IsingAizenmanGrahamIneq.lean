/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamIneq

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamIneq`

* `IsingAizenmanGraham` splits into differentiability and the integrated form.
* The 4D log window and the `d = 5` window need only the integrated form.
* The derivative-free ODE bridge on a concrete function.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamIneq

open _root_.StatMech.Ising _root_.StatMech.Ising.Triviality Set

/-- The packet's Prop is exactly differentiability plus the integrated form. -/
example {beta0 : ℝ} (hbeta0 : 0 ≤ beta0) :
    IsingAizenmanGraham 4 beta0 1 ↔
      IsingSuscDifferentiable 4 beta0 ∧ IsingAGIntegrated 4 beta0 1 :=
  isingAizenmanGraham_iff (by norm_num) hbeta0 one_pos

/-- The 4D log-ratio exponent from the integrated form alone. -/
example {beta0 : ℝ} (hbeta0 : 0 < beta0) (hlt : beta0 < _root_.StatMech.Ising.betaC 4)
    (hint : IsingAGIntegrated 4 beta0 1) :
    Filter.Tendsto (fun β => Real.log (isingSusc 4 β) /
        Real.log (1 / (_root_.StatMech.Ising.betaC 4 - β)))
      (nhdsWithin (_root_.StatMech.Ising.betaC 4) (Iio (_root_.StatMech.Ising.betaC 4)))
      (nhds 1) :=
  ising4dSusc_log_ratio_tendsto_one_of_integrated hbeta0 hlt one_pos hint

/-- `χ ≍ (β_c - β)⁻¹` in `d = 5` from the integrated form alone. -/
example {beta0 β : ℝ} (hbeta0 : 0 < beta0) (hint : IsingAGIntegrated 5 beta0 1)
    (hβ : β ∈ Ico beta0 (_root_.StatMech.Ising.betaC 5)) :
    1 / ((2 * (5 : ℕ) : ℝ) * (_root_.StatMech.Ising.betaC 5 - β)) ≤ isingSusc 5 β ∧
      isingSusc 5 β ≤ (1 + bubbleConstant 5 / beta0 ^ 2) /
        (1 * (_root_.StatMech.Ising.betaC 5 - β)) :=
  isingSusc_two_sided_dim_ge_five_of_integrated (le_refl 5) hbeta0 one_pos hint hβ

/-- The derivative-free bridge on `f(t) = 1 / (1 - t)` on `[0, 1)`, `a = 1`, `K = 0`:
`c (1 - 0) ≤ Φ(f 0) = 1` with `c = 1`. -/
example : (1 : ℝ) * (1 - 0) ≤ i4lPhi 1 0 ((fun t : ℝ => 1 / (1 - t)) 0) := by
  refine iag_phi_ge_of_intIneq (f := fun t : ℝ => 1 / (1 - t)) zero_lt_one one_pos one_pos
    le_rfl ?_ ?_ ?_
  · intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    rw [le_div_iff₀ h1]
    linarith [ht.1]
  · intro t ht
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1).continuousWithinAt
  · intro s t hs hst ht
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 1 - s := by linarith
    simp only [zero_mul, add_zero]
    rw [div_sub_div _ _ h1.ne' h2.ne']
    field_simp
    nlinarith

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamIneq
