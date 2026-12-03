/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceF3Improvement
public import MathlibExt.Probability.Percolation.LaceBoxLimit
public import MathlibExt.Probability.Percolation.LaceDiagramBoundsZd
public import MathlibExt.Probability.Percolation.AizenmanNewmanTriangle
public import MathlibExt.Probability.Percolation.TriangleBeta
public import MathlibExt.Probability.Percolation.TriangleThetaPc
public import MathlibExt.Probability.Percolation.TriangleSecondMomentLower

/-!
# High-dimensional percolation: the mean-field capstone

Packet P37-F. This file wires the lace-expansion pieces P37-E1 (`LaceF3Improvement`),
P37-E2 (`LaceBoxLimit`) and P37-E3 (`LaceDiagramBoundsZd`) into P37-E's bootstrap closure
(`LaceBootstrapClosure`), and then feeds the resulting triangle condition into the
triangle-condition consequences already proved in this library:

* `γ = 1` (Aizenman–Newman; `anT_gamma_eq_one_of_triangleCondition`),
* `β = 1` (Barsky–Aizenman; `tbe_beta_eq_one`),
* `δ = 2` (Barsky–Aizenman; `tbz_delta_eq_two`),
* `θ(p_c) = 0` (`ttp_theta_pc_eq_zero`),
* `Δ = 2` (the gap exponent; `tsm_gap_eq_two`),

for nearest-neighbour bond percolation on `ℤ^d`, `d ≥ d₁`.

## What this file does NOT prove

The headline is **conditional**. P37-E2 and P37-E3 reduced, but did not discharge, their
targets. The capstone rests on exactly four named `Prop`s, bundled as `hdp_LaceProps d K A`:

* `lbx_BoxConvergence d` (P37-E2): each finite-box lace coefficient converges as `Λ_n ↑ ℤ^d`;
* `lbx_XSpaceIdentity d` (P37-E2): the `ℤ^d` form of the `M`-step lace identity with its
  remainder bound;
* `lzd_BoxTauLe d` (P37-E3): the box two-point function is at most the `ℤ^d` one;
* `lzd_ZdDiagramSums d K A` (P37-E3): the deterministic `ℤ^d` diagram sums in `A β_d`.

They must hold for one `K ≥ 1000` and one `A ≥ 0`, for all `d` from some `d₀` on
(`hdp_LacePropsEventually`). Nothing else is assumed: P37-E1 discharged
`lbc_F3Improvement` outright, and the five exponent consequences carry no named `Prop`.

A caveat recorded by P37-E3: `lzd_ZdDiagramSums` assumes the bootstrap bound
`htc_bootF d p ≤ 8`, which bounds `τ̂_p` from above only. The usual Parseval route to the
bubble and triangle diagrams uses `|τ̂_p|`, so discharging `lzd_ZdDiagramSums` as stated may
need a two-sided `f₂` (an upstream change to `htc_bootF`) or a separate lower bound on `τ̂_p`.
P37-E1 does not use `f₂`, so this caveat concerns only that one `Prop`.

## Main results

* `hdp_triangleCondition`: `∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d` from the four `Prop`s.
* `hdp_MeanFieldExponents d`: the conjunction of the five exponent statements.
* `hdp_meanFieldExponents_of_triangle`: the triangle condition gives them (`d ≥ 2`,
  no named `Prop`).
* `hdp_highDimPercolation`: the capstone, `∃ d₁, ∀ d ≥ d₁, hdp_MeanFieldExponents d`,
  from `hdp_LacePropsEventually` alone.

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation
  models*, J. Stat. Phys. 36 (1984) 107–143.
* D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536.
* R. Fitzner, R. van der Hofstad, *Mean-field behavior for nearest-neighbor percolation in
  d > 10*, Electron. J. Probab. 22 (2017) 1–65.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. The lace inputs -/

/-- **The four open lace `Prop`s at dimension `d`** (two from P37-E2, two from P37-E3). -/
def hdp_LaceProps (d : ℕ) (K A : ℝ) : Prop :=
  lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lzd_BoxTauLe d ∧ lzd_ZdDiagramSums d K A

/-- **The single hypothesis of the capstone**: the four lace `Prop`s hold with one
`K ≥ 1000` and one `A ≥ 0` for every `d` from some `d₀` on. -/
def hdp_LacePropsEventually : Prop :=
  ∃ K A : ℝ, 1000 ≤ K ∧ 0 ≤ A ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, hdp_LaceProps d K A

/-- P37-E2 + P37-E3: the four `Prop`s give P37-E's `lbc_BoxLimit` and
`lbc_DiagramBounds`. -/
theorem hdp_boxLimit_diagramBounds {d : ℕ} {K A : ℝ} (hd : 0 < d)
    (h : hdp_LaceProps d K A) : lbc_BoxLimit d ∧ lbc_DiagramBounds d K A := by
  obtain ⟨hC, hX, hT, hS⟩ := h
  have hL : lbc_BoxLimit d := lbx_boxLimit hd hC hX
  exact ⟨hL, lzd_diagramBounds_of_boxLimit hL hT hS⟩

/-- **The triangle condition in high dimension from the four lace `Prop`s** (P37-E1 wires in
through `lbf_triangleCondition`, which discharges `lbc_F3Improvement`). -/
theorem hdp_triangleCondition {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, hdp_LaceProps d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  refine lbf_triangleCondition hK hA (d₀ := max d₀ 1) fun d hd => ?_
  exact hdp_boxLimit_diagramBounds (by omega) (h d (le_trans (le_max_left _ _) hd))

/-- The triangle condition in high dimension from `hdp_LacePropsEventually`. -/
theorem hdp_triangleCondition_of_eventually (h : hdp_LacePropsEventually) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  obtain ⟨K, A, hK, hA, d₀, h⟩ := h
  exact hdp_triangleCondition hK hA h

/-! ## B. The mean-field exponents -/

/-- **Mean-field behaviour at dimension `d`**: `γ = 1`, `β = 1`, `δ = 2`, `θ(p_c) = 0` and
`Δ = 2`, each in the form proved by its source file:

* `γ = 1`: `log χ(p) / log (1/(p_c - p)) → 1` as `p ↑ p_c`;
* `β = 1`: `log θ(p) / log (p - p_c) → 1` as `p ↓ p_c`;
* `δ = 2`: `log P_{p_c}(|C| ≥ n) / log n → -1/2`;
* `θ(p_c) = 0`;
* `Δ = 2`: on some `[p₀, p_c)`, each ratio of consecutive cluster moments
  `E|C|^{k+2} / E|C|^{k+1}` is pinched between two constant multiples of `(p_c - p)^{-2}`. -/
def hdp_MeanFieldExponents (d : ℕ) : Prop :=
  Tendsto (fun p => Real.log (tri_chi d p) / Real.log (1 / ((pc d : ℝ) - p)))
      (𝓝[<] (pc d : ℝ)) (𝓝 1) ∧
    Tendsto (fun p => Real.log (tbd_theta d p) / Real.log (p - pc d)) (𝓝[>] (pc d : ℝ))
      (𝓝 1) ∧
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) ∧
    tbd_theta d (pc d) = 0 ∧
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧ ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ p : ℝ, p₀ ≤ p → p < pc d →
      ENNReal.ofReal (c₁ / ((pc d : ℝ) - p) ^ 2) * tcm_moment d p (k + 1) ≤
          tcm_moment d p (k + 2) ∧
        tcm_moment d p (k + 2) ≤
          ENNReal.ofReal (c₂ / ((pc d : ℝ) - p) ^ 2) * tcm_moment d p (k + 1)

/-- **The triangle condition gives mean-field behaviour** (`d ≥ 2`, no named `Prop`). -/
theorem hdp_meanFieldExponents_of_triangle {d : ℕ} (hd : 2 ≤ d)
    (hT : tri_TriangleCondition d) : hdp_MeanFieldExponents d :=
  ⟨anT_gamma_eq_one_of_triangleCondition hd hT, tbe_beta_eq_one hd hT, tbz_delta_eq_two hd hT,
    ttp_theta_pc_eq_zero (by omega) hT, tsm_gap_eq_two hd hT⟩

/-! ## C. The capstone -/

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`,
from the four lace `Prop`s.** If the P37-E2/E3 `Prop`s hold with one `K ≥ 1000` and one
`A ≥ 0` for all `d ≥ d₀`, then there is `d₁` such that every `d ≥ d₁` has `γ = 1`, `β = 1`,
`δ = 2`, `θ(p_c) = 0` and `Δ = 2`. -/
theorem hdp_highDimPercolation {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, hdp_LaceProps d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d := by
  obtain ⟨d₁, h₁⟩ := hdp_triangleCondition hK hA h
  refine ⟨max d₁ 2, fun d hd => ?_⟩
  exact hdp_meanFieldExponents_of_triangle (le_trans (le_max_right _ _) hd)
    (h₁ d (le_trans (le_max_left _ _) hd))

/-- **The capstone from its single hypothesis** `hdp_LacePropsEventually`. -/
theorem hdp_highDimPercolation_of_eventually (h : hdp_LacePropsEventually) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d := by
  obtain ⟨K, A, hK, hA, d₀, h⟩ := h
  exact hdp_highDimPercolation hK hA h

end StatMech.Percolation
