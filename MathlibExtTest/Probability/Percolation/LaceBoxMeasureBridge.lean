/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceBoxMeasureBridge

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceBoxMeasureBridge`

* `lzd_BoxTauLe` holds in every dimension, so P37-E3's diagram bounds need only the
  `ℤ^d` diagram sums.
* The bridge applied to connection events.
* The capstone from the three remaining lace `Prop`s at `K = 1000`.
-/

@[expose] public section

open MeasureTheory

namespace StatMech.Percolation

open StatMech.Lattice

example (d n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : lbc_Box d n) :
    lei_tau (lbc_boxQ d n p) a b ≤ tri_conn d p a.1 b.1 :=
  lbm_boxTauLe d n p hp0 hp1 a b

example (d n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p.toNNReal ≤ 1) (a b : lbc_Box d n) :
    lei_tau (lbc_boxQ d n p) a b =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1).real
        {ω | lei_conn (lbm_proj d n ω) a b} :=
  lbm_lei_P_eq n hp0 hp1 _

example {d : ℕ} {K A : ℝ} (hL : lbc_BoxLimit d) (hS : lzd_ZdDiagramSums d K A) :
    lbc_DiagramBounds d K A :=
  lzd_diagramBounds_of_boxLimit hL (lbm_boxTauLe d) hS

example {A : ℝ} (hA : 0 ≤ A) {d₀ : ℕ} (h : ∀ d ≥ d₀, lbm_LaceProps d 1000 A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lbm_highDimPercolation le_rfl hA h

end StatMech.Percolation
