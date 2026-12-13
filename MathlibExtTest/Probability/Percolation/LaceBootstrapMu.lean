/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceBootstrapMu

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceBootstrapMu`

* The `f₂` improvement on the `μ` weight at the extreme `β = 1/4`, and at `μ = 1`, `D = 1`.
* `ltb_DiagAt` is the general-weight bounds at `W = 1 - D̂`.
* The `μ`-weighted diagram bounds at `p` from the re-spec'd `Prop`s at `d = 32`, `A = 256`.
-/

@[expose] public section

namespace StatMech.Percolation

open StatMech.Lattice

example {m μ D A A0 t : ℝ} (hm : 0 ≤ m) (hμ1 : μ ≤ 1) (hD1 : D ≤ 1) (hD2 : -1 ≤ D)
    (hA : |A - 1| ≤ 1 / 4) (hA0 : |A0 - 1| ≤ 1 / 4) (hdiff : |A0 - A| ≤ 1 / 4 * (1 - μ * D))
    (hk0 : 1 - m * A0 = A0 * (1 - μ)) (ht : t * (1 - m * D * A) = A) :
    |t| * (1 - D) ≤ 9 / 2 :=
  lbm_improve_abs hm (by norm_num) le_rfl hμ1 hD1 hD2 hA hA0 hdiff hk0 ht

/-- At `μ = 1` the `k = 0` identity forces `m A₀ = 1`; the bound still holds. -/
example {t : ℝ} (ht : t * (1 - 1 * (-1) * 1) = 1) : |t| * (1 - (-1)) ≤ 9 / 2 :=
  lbm_improve_abs (m := 1) (μ := 1) (D := -1) (A := 1) (A0 := 1) (β := 1 / 4) zero_le_one
    (by norm_num) le_rfl le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht

example {d : ℕ} {p A : ℝ} :
    ltb_DiagAt d p A ↔ lbm_DiagAtW d p A (fun k => 1 - htc_Dhat k) :=
  lbm_diagAt_iff

example {K : ℝ} (hL : lbc_BoxLimit 32) (hT : lzd_BoxTauLe 32)
    (hDN : lz2_DiagramSumsNMu 32 K (288 + 256 * K * lwm_Q)) (hK : 0 ≤ K) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < pc 32) (h1 : lsb_f1 32 p ≤ 2) (h2 : lsb_f2_abs 32 p ≤ 8)
    (h3 : lsb_f3 32 p ≤ K) : lbm_DiagAtMu 32 p (288 + 256 * K * lwm_Q) :=
  lbm_diagAtMu (by norm_num) (by nlinarith [lwm_Q_nonneg]) hL hT
    (lwm_weightedBubbleMu le_rfl le_rfl) hDN hp0 hp h1 h2 h3

example {d : ℕ} (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : ltb_LaceInputMu d K) :
    htc_FourierIRBound d :=
  lbm_fourierIR hd hK h
