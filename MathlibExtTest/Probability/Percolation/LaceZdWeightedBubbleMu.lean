/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceZdWeightedBubbleMu

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceZdWeightedBubbleMu`

* The `μ`-weighted bubble holds at `d = 32` with the explicit `A = 288 + 256 K Q`.
* With it, `lz2_zdDiagramSums_abs`'s weighted half is no longer a hypothesis of its own.
* Translation invariance of the torus for a function of `D̂`, and `β_d ≥ 1/(8d)`.
-/

@[expose] public section

namespace StatMech.Percolation

open StatMech.Lattice MeasureTheory

example (K : ℝ) : lz2_WeightedBubbleMu 32 K (288 + 256 * K * lwm_Q) :=
  lwm_weightedBubbleMu le_rfl le_rfl

example {d : ℕ} (hd : 32 ≤ d) {K A : ℝ} (hA : 288 + 256 * K * lwm_Q ≤ A) :
    lz2_WeightedBubbleMu d K A :=
  lwm_weightedBubbleMu hd hA

/-- Translation invariance: `∫ D̂(l - k)² = ∫ D̂(l)²`. -/
example {d : ℕ} (hd : 0 < d) (k : Fin d → ℝ) :
    ∫ l, htc_Dhat (l - k) ^ 2 ∂htc_torus d = ∫ l, htc_Dhat l ^ 2 ∂htc_torus d :=
  lwm_integral_shift_Dhat hd (Φ := fun x => x ^ 2) (continuous_pow 2).continuousOn k

example {d : ℕ} (hd : 16 ≤ d) : 1 / (8 * d) ≤ lbc_beta d := lwm_beta_ge hd

example : 0 ≤ lwm_Q := lwm_Q_nonneg

end StatMech.Percolation
