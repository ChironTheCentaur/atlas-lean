/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceBoxLimitProof

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceBoxLimitProof`

* P37-E2's two named `Prop`s hold in every dimension `d ≥ 1`, so `lbc_BoxLimit d` does.
* The box coefficients converge to `lbc_Pi`, and `τ_{Λ_n} → τ`.
* The capstone from the `ℤ^d` diagram sums alone at `K = 1000`.
-/

@[expose] public section

open Filter Topology

namespace StatMech.Percolation

open StatMech.Lattice

example {d : ℕ} (hd : 0 < d) : lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d :=
  ⟨lbp_boxConvergence hd, lbp_xSpaceIdentity hd⟩

example {d : ℕ} (hd : 0 < d) : lbc_BoxLimit d := lbp_boxLimit hd

example {d : ℕ} (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (N : ℕ) (x : Site d) :
    Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 (lbc_Pi d p N x)) :=
  lbp_tendsto_Pi hd hp0 hp N x

example {d : ℕ} (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (a c : Site d) :
    Tendsto (fun n => lbp_taub d p n a c) atTop (𝓝 (tri_conn d p a c)) :=
  lbp_taub_tendsto hd hp0 hp a c

example {A : ℝ} (hA : 0 ≤ A) {d₀ : ℕ} (h : ∀ d ≥ d₀, lzd_ZdDiagramSums d 1000 A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lbp_highDimPercolation le_rfl hA h

end StatMech.Percolation
