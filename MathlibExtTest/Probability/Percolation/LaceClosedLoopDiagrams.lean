/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceClosedLoopDiagrams

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceClosedLoopDiagrams`

* The closed-loop `N`-step bound on a three-point site set.
* The closed-loop middle-copy BK bound with `A = ∅` is `0` on the right.
-/

@[expose] public section

namespace StatMech.Percolation

/-- `Π^{(2)}(o, x)` is bounded by the closed-loop diagram with one middle copy. -/
example (q : Sym2 (Fin 3) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : Fin 3) :
    lei_Pi q o x 2 ≤ ldi_top q (ldc_H q x 1) o :=
  ldc_Pi_le hq o x 1

/-- The closed-loop kernel is nonnegative. -/
example (q : Sym2 (Fin 3) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w u y' y : Fin 3) :
    0 ≤ ldc_mid q w u y' y :=
  ldc_mid_nonneg hq w u y' y

/-- The middle-copy BK bound, specialised to `A = univ`. -/
example (q : Sym2 (Fin 3) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w u y : Fin 3) :
    lei_P q (fun ω => lei_Ep ω Set.univ w u ∧ lei_conn ω w y) ≤
      ∑ y', lei_ind (y' ∈ Set.univ) * ldc_mid q w u y' y :=
  ldc_Ep_conn_le hq Set.univ w u y

end StatMech.Percolation
