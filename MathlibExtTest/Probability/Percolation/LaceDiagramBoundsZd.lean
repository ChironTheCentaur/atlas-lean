/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceDiagramBoundsZd

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceDiagramBoundsZd`

* With the kernel `t = τ` itself, the general-kernel diagram bounds recover P37-D's.
* The two narrower named `Prop`s give P37-E's `lbc_DiagramBounds` and the P37 target.
-/

@[expose] public section

namespace StatMech.Percolation

example {V : Type*} [Fintype V] [DecidableEq V] {q : Sym2 V → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) (N : ℕ) :
    lei_Pi q o x (N + 1) ≤ lzd_top q (lei_tau q) (lzd_H q (lei_tau q) x N) o :=
  (lzd_Pi_succ_le hq (fun _ _ => le_rfl) (ldz_tau_nonneg hq) o x N).2

example {V : Type*} [Fintype V] [DecidableEq V] {q : Sym2 V → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) :
    lei_Pi q o x 0 ≤ (1 - lei_delta o x) * lei_tau q o x ^ 2 :=
  (lzd_Pi_zero_le hq (fun _ _ => le_rfl) o x).2

example {d : ℕ} {K A : ℝ} (hL : lbc_BoxLimit d) (hT : lzd_BoxTauLe d)
    (hS : lzd_ZdDiagramSums d K A) : lbc_DiagramBounds d K A :=
  lzd_diagramBounds_of_boxLimit hL hT hS

example {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lzd_BoxTauLe d ∧ lzd_ZdDiagramSums d K A ∧
      lbc_F3Improvement d K) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d :=
  lzd_triangleCondition hK hA h

end StatMech.Percolation
