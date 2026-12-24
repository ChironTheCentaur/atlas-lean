/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrder
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.DyadicGaussianSum

/-!
# Two Centers in Even Order: Assembly of Eq. `(two)` (Qiu, `sec:two`, piece 2d-6e)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:two`: "On `|Im z| < Y₀ - 1`, summing absolute values and integrating over
`v` costs at most `C h^{-4} J^{o(1)} e^{-c(log R - Y)²}` per block. This gives local normal
convergence. [...] On the contours `Y = Y₀ - 2` we have `h⁻¹ ≤ C e^{μY}(1 + e^{Y - log R})`. After
division by `e^{4μY} J^{o(1)}` the absolute sum is uniformly bounded on these contours. [...] For
each chart sum over all dyadic `R` before changing charts. [...] uniqueness on overlaps and for
different heights gives an entire function. Its bound is `|Q_g(θ)| ≤ C exp{(4μ + o(1))Y}`."

This file assembles that paragraph. It mirrors `OddOrder.eq_one` (piece 2d-5C).
* `DyadicChart`: the data of one frame `α ∈ (π/4)ℤ` at one height `Y₀`: one holomorphic block
  function `G_R` on `|Re z| < a₀`, `|Im z| < Y₀ - 1` for each dyadic scale `R = 2^j`, with the
  per-block cost `‖G_R(z)‖ ≤ K_b h_R^{-4} e^{-c(log R - |Im z|)²}`, where `h_R` is eq. `(heven)`
  (`DyadicGaussianSum.hEven` at `Y₀ = Y + 2`). This field is the output of the four-index sum
  (`KernelSum.fourSum_le_of_kbound`, piece 2d-6c), the kernel bound `kbound_qiu`, `lem:cost` and the
  integral over `v`. Here it is a hypothesis.
* `DyadicChart.chart_holo`: `∑_R G_R` is holomorphic on the rectangle (local normal convergence,
  majorant `e^{c(Y₀-1)²} h_R^{-4} e^{-(c/2)(log R)²}`).
* `DyadicChart.norm_chart_le`: on `|Im z| = Y₀ - 2`,
  `|∑_R G_R(z)| ≤ K_b · hEvenConst^4 · dyadicConst 4 c · e^{4μ(Y₀ - 2)}`
  (`DyadicGaussianSum.dyadic_hEven_sum_le`, piece 2d-6d).
* `eq_two` (eq. `(two)`): with `K_b = K a_k`, `log a_k = o(Y₀(k))` (the `J^{o(1)}`), the chart sums
  that agree with `Q_g(α + x)` on the real segment glue to one entire `F = Q_g` on `ℝ`, and
  `|F(θ)| ≤ exp((4μ + o(1))Y)` on `|Im θ| = Y = Y₀ - 2`. The real-axis identity (the partition of
  unity summed over `R`, Lemma `lem:slab`, the contraction rule) is the hypothesis `hreal`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.EvenOrder

open Complex Set Filter Topology
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.DyadicGaussianSum
open scoped Real

/-! ### Two inequalities -/

/-- Moving the center of a Gaussian: for `|y| ≤ Y`,
`e^{-c(t - y)²} ≤ e^{cY²} e^{-(c/2)t²}`. -/
theorem gauss_shift_le {c t y Ym : ℝ} (hc : 0 ≤ c) (hy : |y| ≤ Ym) :
    Real.exp (-c * (t - y) ^ 2) ≤ Real.exp (c * Ym ^ 2) * Real.exp (-(c / 2) * t ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hy2 : y ^ 2 ≤ Ym ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have h1 : t ^ 2 / 2 - y ^ 2 ≤ (t - y) ^ 2 := by nlinarith [sq_nonneg (t - 2 * y)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left hy2 hc]

theorem onePlusExp_shift_le {Y : ℝ} (hY : 0 ≤ Y) (s : ℝ) :
    1 + Real.exp (Y - s) ≤ Real.exp Y * (1 + Real.exp (0 - s)) := by
  have h1 : 1 ≤ Real.exp Y := Real.one_le_exp hY
  have h2 : Real.exp Y * Real.exp (0 - s) = Real.exp (Y - s) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith

theorem dyadicConst_pos (N : ℕ) {c : ℝ} (hc : 0 < c) : 0 < dyadicConst N c := by
  have hb : 0 < c / 2 * Real.log 2 ^ 2 / 2 := by
    have := Real.log_pos one_lt_two; positivity
  have hs : 0 < ∑' m : ℤ, Real.exp (-(c / 2 * Real.log 2 ^ 2 / 2) * (m : ℝ) ^ 2) :=
    (summable_exp_neg_mul_int_sq hb).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  unfold dyadicConst
  positivity

theorem hEvenConst_pos {cs : ℝ} (hcs : 0 < cs) (μ : ℝ) : 0 < hEvenConst cs μ := by
  unfold hEvenConst
  exact mul_pos (inv_pos.mpr hcs) (lt_max_of_lt_left (Real.exp_pos _))

/-- `R ↦ h_R^{-4} e^{-c(log R)²}` is summable over `R ∈ 2^ℤ` (the majorant on a whole rectangle). -/
theorem summable_hEven_gauss {cs μ Y c : ℝ} (hcs : 0 < cs) (hμ : 1 ≤ μ) (hY : 0 ≤ Y)
    (hc : 0 < c) :
    Summable (fun j : ℤ => (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) := by
  set K : ℝ := (hEvenConst cs μ * Real.exp (μ * Y) * Real.exp Y) ^ 4
  have hs := ((dyadicSum_le 4 hc 0).1).mul_left K
  refine hs.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
  · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr
      (hEven_pos hcs (zpow_pos two_pos j)).le) _) (Real.exp_pos _).le
  · have hR : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
    have h1 := hEven_inv_le hcs hμ hY hR
    have h2 := onePlusExp_shift_le hY (Real.log ((2 : ℝ) ^ j))
    have hC := hEvenConst_pos hcs μ
    have h3 : (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ≤
        hEvenConst cs μ * Real.exp (μ * Y) * Real.exp Y *
          (1 + Real.exp (0 - Real.log ((2 : ℝ) ^ j))) := by
      refine h1.trans ?_
      rw [mul_assoc _ (Real.exp Y)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 := pow_le_pow_left₀ (inv_nonneg.mpr (hEven_pos (μ := μ) (Y := Y) hcs hR).le) h3 4
    rw [mul_pow] at h4
    rw [sub_zero]
    calc (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 * Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)
        ≤ K * (1 + Real.exp (0 - Real.log ((2 : ℝ) ^ j))) ^ 4 *
            Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = K * ((1 + Real.exp (0 - Real.log ((2 : ℝ) ^ j))) ^ 4 *
            Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) := by ring

/-! ### One chart at one height -/

/-- **The data of one frame at one height** (Qiu `sec:two`): a holomorphic block function `G_R`
for each dyadic scale `R = 2^j`, with the per-block cost of `sec:two`,
`‖G_R(z)‖ ≤ K_b h_R^{-4} e^{-c(log R - |Im z|)²}`, `h_R = c_* min{e^{-μY₀}, R e^{-2Y₀}}`. -/
structure DyadicChart (a₀ μ cs c Kb Y₀ : ℝ) where
  /-- The block of scale `R = 2^j` (after the four-index sum and the integral over `v`). -/
  G : ℤ → ℂ → ℂ
  hG : ∀ j, DifferentiableOn ℂ (G j) (rect a₀ (Y₀ - 1))
  norm_G : ∀ j, ∀ z ∈ rect a₀ (Y₀ - 1), ‖G j z‖ ≤
    Kb * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)

namespace DyadicChart

variable {a₀ μ cs c Kb Y₀ : ℝ}

/-- The chart function `∑_{R ∈ 2^ℤ} G_R`. -/
noncomputable def chartFn (D : DyadicChart a₀ μ cs c Kb Y₀) (z : ℂ) : ℂ := ∑' j : ℤ, D.G j z

/-- **Local normal convergence**: `∑_R G_R` is holomorphic on `|Re z| < a₀`, `|Im z| < Y₀ - 1`. -/
theorem chart_holo (D : DyadicChart a₀ μ cs c Kb Y₀) (hcs : 0 < cs) (hμ : 1 ≤ μ) (hc : 0 < c)
    (hY₀ : 2 ≤ Y₀) (hKb : 0 ≤ Kb) :
    DifferentiableOn ℂ D.chartFn (rect a₀ (Y₀ - 1)) := by
  have hU : IsOpen (rect a₀ (Y₀ - 1)) := isOpen_Ioo.reProdIm isOpen_Ioo
  set u : ℤ → ℝ := fun j => Kb * Real.exp (c * (Y₀ - 1) ^ 2) *
    ((hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2))
  have hu : Summable u :=
    (summable_hEven_gauss hcs hμ (by linarith) (by positivity : 0 < c / 2)).mul_left _
  refine differentiableOn_tsum_of_summable_norm hu D.hG hU (fun j z hz => ?_)
  have him := (ChartPairing.abs_le_of_mem_rect hz).2
  have hg := gauss_shift_le (t := Real.log ((2 : ℝ) ^ j)) hc.le (abs_abs z.im ▸ him)
  have hh : 0 ≤ (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 :=
    pow_nonneg (inv_nonneg.mpr (hEven_pos hcs (zpow_pos two_pos j)).le) _
  refine (D.norm_G j z hz).trans ?_
  calc Kb * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
        Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)
      ≤ Kb * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
        (Real.exp (c * (Y₀ - 1) ^ 2) * Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hg (mul_nonneg hKb hh)
    _ = u j := by simp only [u]; ring

/-- **The bound on the contour** `|Im z| = Y₀ - 2` (Qiu `sec:two`, with 2d-6d):
`|∑_R G_R(z)| ≤ K_b · hEvenConst^4 · dyadicConst 4 c · e^{4μ(Y₀ - 2)}`. -/
theorem norm_chart_le (D : DyadicChart a₀ μ cs c Kb Y₀) (hcs : 0 < cs) (hμ : 1 ≤ μ)
    (hc : 0 < c) (hY₀ : 2 ≤ Y₀) (hKb : 0 ≤ Kb) {z : ℂ} (hz : z ∈ rect a₀ (Y₀ - 1))
    (him : |z.im| = Y₀ - 2) :
    ‖D.chartFn z‖ ≤
      Kb * (hEvenConst cs μ ^ 4 * dyadicConst 4 c * Real.exp (4 * μ * (Y₀ - 2))) := by
  obtain ⟨hs, hle⟩ := dyadic_hEven_sum_le 4 hc hcs hμ (Y := Y₀ - 2) (by linarith)
  have hb : ∀ j, ‖D.G j z‖ ≤ Kb * ((hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - (Y₀ - 2)) ^ 2)) := fun j => by
    have h := D.norm_G j z hz
    rw [him] at h
    rw [← mul_assoc]; exact h
  have hs' := hs.mul_left Kb
  have hn : Summable (fun j => ‖D.G j z‖) := hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc ‖D.chartFn z‖ ≤ ∑' j, ‖D.G j z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j, Kb * ((hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - (Y₀ - 2)) ^ 2)) :=
        Summable.tsum_le_tsum hb hn hs'
    _ = Kb * ∑' j : ℤ, (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - (Y₀ - 2)) ^ 2) := tsum_mul_left
    _ ≤ Kb * (hEvenConst cs μ ^ 4 * dyadicConst 4 c *
          Real.exp (((4 : ℕ) : ℝ) * μ * (Y₀ - 2))) := mul_le_mul_of_nonneg_left hle hKb
    _ = _ := by norm_num

end DyadicChart

/-! ### Eq. `(two)` -/

/-- **Eq. `(two)`** (Qiu `sec:two`): heights `Y₀(k) → ∞` with `Y₀ ≥ 2`, `μ ≥ 1`, slab widths
`h_{k,R} = c_* min{e^{-μY₀(k)}, R e^{-2Y₀(k)}}` (eq. `(heven)`), per-block costs
`K a_k h^{-4} e^{-c(log R - |Im z|)²}` with `log a_k = o(Y₀(k))` (`a_k = J^{o(1)}`), and for every
frame `α ∈ (π/4)ℤ` and height `k` the dyadic chart data `D α k`, constants uniform in `α` and `k`.
If the dyadic sum equals the moment on the real chart, `∑_R G_R(x) = Q_g(α + x)`, then `Q_g`
extends to an entire `F` and `|F(θ)| ≤ exp((4μ + o(1))Y)` on `|Im θ| = Y = Y₀ - 2`. -/
theorem eq_two {Q : ℝ → ℂ} {μ a₀ cs c K : ℝ} (hμ : 1 ≤ μ) (ha₀ : π / 8 < a₀) (hcs : 0 < cs)
    (hc : 0 < c) (hK : 0 < K) {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (D : ℝ → ∀ k : ℕ, DyadicChart a₀ μ cs c (K * a k) (Y₀ k))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀, (D α k).chartFn x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hKa : ∀ k, 0 ≤ K * a k := fun k => (mul_pos hK (ha k)).le
  have hYk : ∀ t : ℝ, ∃ k, t < Y₀ k - 1 := fun t =>
    ((tendsto_atTop_add_const_right _ (-1) hY₀).eventually_gt_atTop t).exists.imp
      fun k hk => by linarith
  -- the chart functions in the rotated coordinate `z = θ - α`
  set G' : ℝ → ℕ → ℂ → ℂ := fun α k θ => (D α k).chartFn (θ - α)
  have hd' : ∀ α ∈ frames, ∀ k, DifferentiableOn ℂ (G' α k) (chart α a₀ (Y₀ k - 1)) :=
    fun α _ k => ((D α k).chart_holo hcs hμ hc (hY₀2 k) (hKa k)).comp
      ((differentiable_id.sub_const _).differentiableOn)
      (fun θ hθ => sub_mem_rect_of_mem_chart hθ)
  have hreal' : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (α - a₀) (α + a₀), G' α k x = Q x := by
    intro α hα k x hx
    simp only [G']
    rw [show (x : ℂ) - α = ((x - α : ℝ) : ℂ) by push_cast; ring, hreal α hα k (x - α)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel]
  obtain ⟨F, hF, hFQ, hFG⟩ := entire_of_charts (frames_cover ha₀) hYk hd' hreal'
  -- the constant
  set K' : ℝ := K * (hEvenConst cs μ ^ 4 * dyadicConst 4 c) * Real.exp (-(8 * μ))
  have hK' : 0 < K' := by
    have := hEvenConst_pos hcs μ
    have := dyadicConst_pos 4 hc
    positivity
  obtain ⟨ε, hε, hεk⟩ := exists_rate_of_isLittleO (μ := 2 * μ) hK' ha hY₀ hlog
  refine ⟨F, hF, hFQ, ε, by simpa using hε, ?_⟩
  filter_upwards [hεk] with k hk θ hθ
  have hbound := norm_le_of_charts (frames_cover ha₀) hFG (k := k) (t := Y₀ k - 2)
    (B := K * a k * (hEvenConst cs μ ^ 4 * dyadicConst 4 c * Real.exp (4 * μ * (Y₀ k - 2))))
    (by linarith) (fun α _ z hz hzt =>
      (D α k).norm_chart_le hcs hμ hc (hY₀2 k) (hKa k) (sub_mem_rect_of_mem_chart hz)
        (by simpa using hzt)) hθ
  refine hbound.trans (le_of_eq ?_)
  rw [show 4 * μ + ε k = 2 * (2 * μ) + ε k by ring, ← hk]
  simp only [K']
  rw [show 4 * μ * (Y₀ k - 2) = 2 * (2 * μ) * Y₀ k + -(8 * μ) by ring, Real.exp_add]
  ring

end StatMech.Ising.Scaling.EvenOrder
