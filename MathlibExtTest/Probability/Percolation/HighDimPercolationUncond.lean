/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.HighDimPercolationUncond

/-!
# Tests for `MathlibExt.Probability.Percolation.HighDimPercolationUncond`

* The four lace `Prop`s give the triangle condition in high dimension.
* The triangle condition gives each of the five mean-field statements.
* The capstone instantiates at `K = 1000`.
-/

@[expose] public section

open Filter Topology

namespace StatMech.Percolation

example {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, hdp_LaceProps d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d :=
  hdp_triangleCondition hK hA h

example {d : ℕ} (hd : 2 ≤ d) (hT : tri_TriangleCondition d) : tbd_theta d (pc d) = 0 :=
  (hdp_meanFieldExponents_of_triangle hd hT).2.2.2.1

example {d : ℕ} (hd : 2 ≤ d) (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tbd_theta d p) / Real.log (p - pc d)) (𝓝[>] (pc d : ℝ))
      (𝓝 1) :=
  (hdp_meanFieldExponents_of_triangle hd hT).2.1

example {A : ℝ} (hA : 0 ≤ A) {d₀ : ℕ} (h : ∀ d ≥ d₀, hdp_LaceProps d 1000 A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  hdp_highDimPercolation le_rfl hA h

example (h : hdp_LacePropsEventually) : ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  hdp_highDimPercolation_of_eventually h

end StatMech.Percolation
