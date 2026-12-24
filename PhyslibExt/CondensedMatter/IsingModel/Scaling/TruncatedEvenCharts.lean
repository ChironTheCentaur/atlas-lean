/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelWiring

/-!
# Eq. `(two)` Through Truncations (Qiu, `sec:two` with the truncation limit of `lem:cost`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`. The slab operators of eq. `(two)` are, as in eq. `(one)`, the slab operators of the
truncated blocks `B_{j,n} 1{|h² B_{j,n}| ≤ L}`, and the chart functions of eq. `(two)` are limits
in `L` (Qiu, proof of `lem:cost`: "This constructs the required single action on each vector
without taking powers of an unbounded operator"). This file is the even-order analogue of
`OddOrder.TruncatedCharts` (T1/T2 for eq. `(one)`, PR #1122): every hypothesis about the slab
actions is asked per truncation level `L`, the real-axis identity is a limit in `L`, and the
uniform Cauchy property in `L` comes from the cost of the truncation differences `D_{L'} - D_L`.

* `eq_two_of_charts`: the end of the proof of `EvenOrder.eq_two` for any holomorphic chart
  functions with the contour bound of `DyadicChart.norm_chart_le`.
* `eq_two_of_truncations` (T1 for eq. `(two)`): `DyadicChart` data `D α k L` for every truncation
  level, uniformly Cauchy in `L` on each rectangle, with the real-axis identity as a limit in `L`.
* `DyadicChart.summable_and_tsum_le`, `uniformCauchySeqOn_of_le`: the dyadic sum on the whole
  rectangle and the Cauchy criterion used for T2.
* `BlockHyp.integrableOn_tsum`, `blockFn_sub`: the block is bilinear in its edge vectors (and
  `BlockHypW.integrableOn_tsum`, `blockFn_subW` for the weighted form).
* `blockHyp_of_cost₂`: `BlockInputs.blockHyp_of_cost` with different costs on the two sides.
* `eq_two_of_cost_truncations_offCentre` (T1 + T2 for eq. `(two)` on Qiu's chart): the hypotheses
  of `OffCentreCharts.eq_two_of_cost_offCentre` per truncation level, plus `lem:cost` for the
  differences `Dm_{L'} - Dm_L`, `Dp_{L'} - Dp_L` at cost `M δ_L` with `δ_L → 0` (the shape of
  the S-cost difference bound, `HANDOFF_R6b4.md` output (b), with the offset Fourier weight of
  `CostRealInputW`), and the real-axis identity as a limit in `L`.
* `eq_two_of_truncations_qiu`: the same with Qiu's kernel (`KernelWiring`, rungs K3/K4), so the
  kernel hypotheses are discharged; left are `lem:cost` per level and for the differences, and
  the real-axis limit (S-real).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TruncatedEvenCharts

open Complex Set Filter Topology MeasureTheory Metric
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.DyadicGaussianSum
open StatMech.Ising.Scaling.EvenOrder StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.OffCentreCharts
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.KernelWiring
open StatMech.Ising.Scaling.KernelChart StatMech.Ising.Scaling.TorusFourierDecay
open scoped Real

/-! ### The end of the proof of eq. `(two)`, for any chart functions -/

/-- **Eq. `(two)` from chart functions** (Qiu `sec:two`, the end of `EvenOrder.eq_two`): for every
frame `α ∈ (π/4)ℤ` and height `k`, a function holomorphic on `|Re z| < a₀`, `|Im z| < Y₀(k) - 1`
with the contour bound of `DyadicChart.norm_chart_le` and equal to `Q(α + x)` on the real chart. -/
theorem eq_two_of_charts {Q : ℝ → ℂ} {μ a₀ cs c K : ℝ} (ha₀ : π / 8 < a₀) (hcs : 0 < cs)
    (hc : 0 < c) (hK : 0 < K) {Y₀ : ℕ → ℝ} (hY₀ : Tendsto Y₀ atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (G : ℝ → ℕ → ℂ → ℂ)
    (hd : ∀ α ∈ frames, ∀ k, DifferentiableOn ℂ (G α k) (rect a₀ (Y₀ k - 1)))
    (hb : ∀ α ∈ frames, ∀ k, ∀ z ∈ rect a₀ (Y₀ k - 1), |z.im| = Y₀ k - 2 →
      ‖G α k z‖ ≤ K * a k * (hEvenConst cs μ ^ 4 * dyadicConst 4 c *
        Real.exp (4 * μ * (Y₀ k - 2))))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀, G α k x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hYk : ∀ t : ℝ, ∃ k, t < Y₀ k - 1 := fun t =>
    ((tendsto_atTop_add_const_right _ (-1) hY₀).eventually_gt_atTop t).exists.imp
      fun k hk => by linarith
  -- the chart functions in the rotated coordinate `z = θ - α`
  set G' : ℝ → ℕ → ℂ → ℂ := fun α k θ => G α k (θ - α)
  have hd' : ∀ α ∈ frames, ∀ k, DifferentiableOn ℂ (G' α k) (chart α a₀ (Y₀ k - 1)) :=
    fun α hα k => (hd α hα k).comp ((differentiable_id.sub_const _).differentiableOn)
      (fun θ hθ => sub_mem_rect_of_mem_chart hθ)
  have hreal' : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (α - a₀) (α + a₀), G' α k x = Q x := by
    intro α hα k x hx
    simp only [G']
    rw [show (x : ℂ) - α = ((x - α : ℝ) : ℂ) by push_cast; ring, hreal α hα k (x - α)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel]
  obtain ⟨F, hF, hFQ, hFG⟩ := entire_of_charts (frames_cover ha₀) hYk hd' hreal'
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
    (by linarith) (fun α hα z hz hzt =>
      hb α hα k (z - α) (sub_mem_rect_of_mem_chart hz) (by simpa using hzt)) hθ
  refine hbound.trans (le_of_eq ?_)
  rw [show 4 * μ + ε k = 2 * (2 * μ) + ε k by ring, ← hk]
  simp only [K']
  rw [show 4 * μ * (Y₀ k - 2) = 2 * (2 * μ) * Y₀ k + -(8 * μ) by ring, Real.exp_add]
  ring

/-! ### T1: eq. `(two)` through the truncation limit -/

/-- **Eq. `(two)` through truncations** (T1 for eq. `(two)`; Qiu, proof of `lem:cost`). For
every frame `α`, height `k` and truncation level `L`, `DyadicChart` data `D α k L` (the blocks of
the truncated slab actions `D_L`), all constants uniform in `α, k, L`. If the chart functions are
uniformly Cauchy in `L` on each rectangle and converge to the moment on the real chart, the
conclusion of `EvenOrder.eq_two` holds. -/
theorem eq_two_of_truncations {Q : ℝ → ℂ} {μ a₀ cs c K : ℝ} (hμ : 1 ≤ μ) (ha₀ : π / 8 < a₀)
    (hcs : 0 < cs) (hc : 0 < c) (hK : 0 < K) {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k)
    (hY₀ : Tendsto Y₀ atTop atTop) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (D : ℝ → ∀ k : ℕ, ℕ → DyadicChart a₀ μ cs c (K * a k) (Y₀ k))
    (hcauchy : ∀ α ∈ frames, ∀ k,
      UniformCauchySeqOn (fun L => (D α k L).chartFn) atTop (rect a₀ (Y₀ k - 1)))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      Tendsto (fun L => (D α k L).chartFn x) atTop (𝓝 (Q (α + x)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hKa : ∀ k, 0 ≤ K * a k := fun k => (mul_pos hK (ha k)).le
  have hU : ∀ k, IsOpen (rect a₀ (Y₀ k - 1)) := fun k => isOpen_Ioo.reProdIm isOpen_Ioo
  -- the limit chart functions
  have hlim : ∀ α k, ∃ g : ℂ → ℂ, (α ∈ frames →
      DifferentiableOn ℂ g (rect a₀ (Y₀ k - 1)) ∧
      ∀ z ∈ rect a₀ (Y₀ k - 1), Tendsto (fun L => (D α k L).chartFn z) atTop (𝓝 (g z))) := by
    intro α k
    by_cases hα : α ∈ frames
    · have hc' := hcauchy α hα k
      have hpt : ∀ z ∈ rect a₀ (Y₀ k - 1), ∃ w,
          Tendsto (fun L => (D α k L).chartFn z) atTop (𝓝 w) := fun z hz =>
        cauchySeq_tendsto_of_complete (hc'.cauchySeq hz)
      choose! g hg using hpt
      have hu := hc'.tendstoUniformlyOn_of_tendsto hg
      exact ⟨g, fun _ => ⟨hu.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun L => (D α k L).chart_holo hcs hμ hc (hY₀2 k) (hKa k)) (hU k),
        hg⟩⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose G hG using hlim
  refine eq_two_of_charts (K := K) ha₀ hcs hc hK hY₀ ha hlog G
    (fun α hα k => (hG α k hα).1) (fun α hα k z hz hzt => ?_) (fun α hα k x hx => ?_)
  · exact le_of_tendsto ((hG α k hα).2 z hz).norm (Eventually.of_forall fun L =>
      ((D α k L).norm_chart_le hcs hμ hc (hY₀2 k) (hKa k) hz hzt).trans_eq (by ring))
  · have hxr : (x : ℂ) ∈ rect a₀ (Y₀ k - 1) := by
      simp only [rect, mem_reProdIm, mem_Ioo, ofReal_re, ofReal_im]
      exact ⟨hx, by linarith [hY₀2 k], by linarith [hY₀2 k]⟩
    exact tendsto_nhds_unique ((hG α k hα).2 x hxr) (hreal α hα k x hx)

/-! ### T2 tools: the dyadic sum on the whole rectangle, and the Cauchy criterion -/

/-- The majorant constant of `DyadicChart.chart_holo` on `|Im z| ≤ Y₀ - 1`:
`e^{c(Y₀-1)²} ∑_R h_R^{-4} e^{-(c/2)(log R)²}`. -/
noncomputable def gaussRectConst (cs μ c Y₀ : ℝ) : ℝ :=
  Real.exp (c * (Y₀ - 1) ^ 2) * ∑' j : ℤ, (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
    Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)

/-- **The dyadic sum on the whole rectangle**: blocks with the per-block cost of `DyadicChart` at
one height `y`, `|y| ≤ Y₀ - 1`, are absolutely summable with sum at most `K_b · gaussRectConst`. -/
theorem summable_and_tsum_le {G : ℤ → ℂ} {cs μ c Y₀ Kb y : ℝ} (hcs : 0 < cs) (hμ : 1 ≤ μ)
    (hc : 0 < c) (hY₀ : 2 ≤ Y₀) (hKb : 0 ≤ Kb) (hy : |y| ≤ Y₀ - 1)
    (hG : ∀ j, ‖G j‖ ≤ Kb * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - y) ^ 2)) :
    Summable (fun j => ‖G j‖) ∧ ∑' j, ‖G j‖ ≤ Kb * gaussRectConst cs μ c Y₀ := by
  set u : ℤ → ℝ := fun j => Kb * Real.exp (c * (Y₀ - 1) ^ 2) *
    ((hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2))
  have hu : Summable u :=
    (summable_hEven_gauss hcs hμ (by linarith) (by positivity : 0 < c / 2)).mul_left _
  have hle : ∀ j, ‖G j‖ ≤ u j := fun j => by
    have hg := gauss_shift_le (t := Real.log ((2 : ℝ) ^ j)) hc.le hy
    have hh : 0 ≤ (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 :=
      pow_nonneg (inv_nonneg.mpr (hEven_pos hcs (zpow_pos two_pos j)).le) _
    refine (hG j).trans ?_
    calc Kb * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - y) ^ 2)
        ≤ Kb * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          (Real.exp (c * (Y₀ - 1) ^ 2) * Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg hKb hh)
      _ = u j := by simp only [u]; ring
  have hs : Summable (fun j => ‖G j‖) := hu.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hs, (Summable.tsum_le_tsum hle hs hu).trans_eq ?_⟩
  simp only [u, gaussRectConst]
  rw [tsum_mul_left]
  ring

/-- **The Cauchy criterion of T2**: if `‖f_{L'} - f_L‖ ≤ T δ_L` on `U` for `L ≤ L'`, with
`δ_L → 0`, then `f_L` is uniformly Cauchy on `U`. -/
theorem uniformCauchySeqOn_of_le {U : Set ℂ} {f : ℕ → ℂ → ℂ} {T : ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ L L', L ≤ L' → ∀ z ∈ U, ‖f L' z - f L z‖ ≤ T * δ L) :
    UniformCauchySeqOn f atTop U := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have h0 : T * 0 < ε / 2 := by rw [mul_zero]; exact half_pos hε
  obtain ⟨L₀, hL₀⟩ := ((hδ.const_mul T).eventually (gt_mem_nhds h0)).exists_forall_of_atTop
  refine ⟨L₀, fun m hm n hn z hz => ?_⟩
  have hmn : ‖f m z - f L₀ z‖ < ε / 2 := (hd L₀ m hm z hz).trans_lt (hL₀ L₀ le_rfl)
  have hnn : ‖f n z - f L₀ z‖ < ε / 2 := (hd L₀ n hn z hz).trans_lt (hL₀ L₀ le_rfl)
  rw [dist_eq_norm]
  calc ‖f m z - f n z‖ = ‖(f m z - f L₀ z) - (f n z - f L₀ z)‖ := by ring_nf
    _ ≤ ‖f m z - f L₀ z‖ + ‖f n z - f L₀ z‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmn hnn
    _ = ε := add_halves ε

/-! ### The block is bilinear in its edge vectors -/

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set ℂ} {B : E →L[ℂ] E →L[ℂ] ℂ} {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {R c C₄ r s : ℝ}
  {l : ℕ}

/-- The four-index sum of one block is integrable in `v` over the range `[R/4, 3R]`. -/
theorem _root_.StatMech.Ising.Scaling.BlockCost.BlockHyp.integrableOn_tsum
    {a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E} {A Bc : ℝ}
    (H : BlockHyp U B a b K R c A Bc C₄ r s l) {z : ℂ} (hz : z ∈ U) :
    IntegrableOn (fun v => ∑' x : Idx, term B a b K x z v) (Icc (R / 4) (3 * R)) := by
  obtain ⟨m, hm, -, hmb⟩ := H.summable_majorant
  have htv : ∀ x, ContinuousOn (term B a b K x z) (Icc (R / 4) (3 * R)) :=
    fun x => (B (a x.1.1 x.2.1 z)).continuous.comp_continuousOn
      ((H.hKv _ z hz).clm_apply continuousOn_const)
  exact (continuousOn_tsum htv hm (fun x v hv => hmb x z hz v hv)).integrableOn_Icc

/-- **The block is bilinear in its edge vectors**: for edges with `a₁ = a' - a`, `b₁ = b' - b`
(pointwise at `z`), `G(a', b') - G(a, b) = G(a₁, b') + G(a, b₁)`. -/
theorem blockFn_sub {a a' a₁ b b' b₁ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
    {A Bc A' Bc' A₁ Bc₁ A₂ Bc₂ : ℝ}
    (H : BlockHyp U B a b K R c A Bc C₄ r s l) (H' : BlockHyp U B a' b' K R c A' Bc' C₄ r s l)
    (H₁ : BlockHyp U B a₁ b' K R c A₁ Bc₁ C₄ r s l) (H₂ : BlockHyp U B a b₁ K R c A₂ Bc₂ C₄ r s l)
    {z : ℂ} (hz : z ∈ U) (ha : ∀ i p, a₁ i p z = a' i p z - a i p z)
    (hb : ∀ j q, b₁ j q z = b' j q z - b j q z) :
    blockFn B a' b' K R z - blockFn B a b K R z =
      blockFn B a₁ b' K R z + blockFn B a b₁ K R z := by
  unfold blockFn
  rw [← integral_sub (H'.integrableOn_tsum hz) (H.integrableOn_tsum hz),
    ← integral_add (H₁.integrableOn_tsum hz) (H₂.integrableOn_tsum hz)]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  have hs : ∀ {a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E} {A Bc : ℝ},
      BlockHyp U B a b K R c A Bc C₄ r s l → Summable (fun x : Idx => term B a b K x z v) :=
    fun H => (H.summable_and_le hz hv).1.of_norm
  rw [← (hs H').tsum_sub (hs H), ← (hs H₁).tsum_add (hs H₂)]
  refine tsum_congr fun x => ?_
  simp only [term, ha, hb, map_sub, sub_apply]
  ring

variable {w : (Fin 2 → ℤ) → ℝ}

/-- `BlockHyp.integrableOn_tsum` for `BlockHypW`: the four-index sum of one block is integrable
in `v` over the range `[R/4, 3R]`. -/
theorem _root_.StatMech.Ising.Scaling.BlockCost.BlockHypW.integrableOn_tsum
    {a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E} {A Bc : ℝ}
    (H : BlockHypW U B a b K R c A Bc C₄ w l) {z : ℂ} (hz : z ∈ U) :
    IntegrableOn (fun v => ∑' x : Idx, term B a b K x z v) (Icc (R / 4) (3 * R)) := by
  obtain ⟨m, hm, -, hmb⟩ := H.summable_majorant
  have htv : ∀ x, ContinuousOn (term B a b K x z) (Icc (R / 4) (3 * R)) :=
    fun x => (B (a x.1.1 x.2.1 z)).continuous.comp_continuousOn
      ((H.hKv _ z hz).clm_apply continuousOn_const)
  exact (continuousOn_tsum htv hm (fun x v hv => hmb x z hz v hv)).integrableOn_Icc

/-- **`blockFn_sub` for `BlockHypW`**: for edges with `a₁ = a' - a`, `b₁ = b' - b`
(pointwise at `z`), `G(a', b') - G(a, b) = G(a₁, b') + G(a, b₁)`. -/
theorem blockFn_subW {a a' a₁ b b' b₁ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
    {A Bc A' Bc' A₁ Bc₁ A₂ Bc₂ : ℝ}
    (H : BlockHypW U B a b K R c A Bc C₄ w l) (H' : BlockHypW U B a' b' K R c A' Bc' C₄ w l)
    (H₁ : BlockHypW U B a₁ b' K R c A₁ Bc₁ C₄ w l) (H₂ : BlockHypW U B a b₁ K R c A₂ Bc₂ C₄ w l)
    {z : ℂ} (hz : z ∈ U) (ha : ∀ i p, a₁ i p z = a' i p z - a i p z)
    (hb : ∀ j q, b₁ j q z = b' j q z - b j q z) :
    blockFn B a' b' K R z - blockFn B a b K R z =
      blockFn B a₁ b' K R z + blockFn B a b₁ K R z := by
  unfold blockFn
  rw [← integral_sub (H'.integrableOn_tsum hz) (H.integrableOn_tsum hz),
    ← integral_add (H₁.integrableOn_tsum hz) (H₂.integrableOn_tsum hz)]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  have hs : ∀ {a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E} {A Bc : ℝ},
      BlockHypW U B a b K R c A Bc C₄ w l → Summable (fun x : Idx => term B a b K x z v) :=
    fun H => (H.summable_and_le hz hv).1.of_norm
  rw [← (hs H').tsum_sub (hs H), ← (hs H₁).tsum_add (hs H₂)]
  refine tsum_congr fun x => ?_
  simp only [term, ha, hb, map_sub, sub_apply]
  ring

end Bilinear

/-! ### `lem:cost` with different costs on the two sides -/

section Cost

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **`BlockInputs.blockHyp_of_cost` with two costs**: left edges at cost `Mm`, right edges at
cost `Mp` (the truncation differences carry `M δ_L` on one side, `M` on the other). The kernel
hypotheses are asked on a sub-domain `U ⊆ rect a₀ (Y - 1)`. -/
theorem blockHyp_of_cost₂ {U : Set ℂ} {B : H →L[ℂ] H →L[ℂ] ℂ} (hB : ‖B‖ ≤ 1)
    {Dm Dp : ℤ × ℤ → H →L[ℂ] H} {Wm Wp : ℤ × ℤ → ℂ → H}
    {K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H} {μ Y a₀ K₀ Mm Mp C₀ C₁ R c C₄ : ℝ} {N l : ℕ}
    (hU : U ⊆ rect a₀ (Y - 1))
    (hMm : 0 < Mm) (hMp : 0 < Mp) (hμ : 0 < μ) (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ))
    (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    (hWm : CoeffDecay Wm (π / (2 * μ)) Y C₀) (hWp : CoeffDecay Wp (π / (2 * μ)) Y C₀)
    (hcm : CostRealInputW Dm Wm (π / (2 * μ)) N Mm C₁)
    (hcp : CostRealInputW Dp Wp (π / (2 * μ)) N Mp C₁)
    (hR : 0 < R) (hc : 0 ≤ c) (hC₄ : 0 ≤ C₄) (hl : 4 < l)
    (hKz : ∀ n, ∀ v ∈ Icc (R / 4) (3 * R), DifferentiableOn ℂ (fun z => K n z v) U)
    (hKv : ∀ n, ∀ z ∈ U, ContinuousOn (K n z) (Icc (R / 4) (3 * R)))
    (hKb : ∀ n, ∀ z ∈ U, ∀ v ∈ Icc (R / 4) (3 * R), ‖K n z v‖ ≤
      C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) :
    BlockHypW U B (edge Dm Wm) (edge Dp Wp) K R c
      (Mm * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) (Mp * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) C₄ fw l where
  hB := hB
  hR := hR
  hA := mul_nonneg hMm.le (Real.sqrt_nonneg _)
  hBc := mul_nonneg hMp.le (Real.sqrt_nonneg _)
  hC := hC₄
  hc := hc
  hw0 := fw_nonneg
  hw := summable_fw
  hl := hl
  ha i p := (edge_holo ha₀ hWm i p).mono hU
  hb j q := (edge_holo ha₀ hWp j q).mono hU
  hKz := hKz
  hKv := hKv
  norm_a i p _ hz := norm_edge_le hMm hμ hY ha₀ hNK hK hWm hcm i p (hU hz)
  norm_b j q _ hz := norm_edge_le hMp hμ hY ha₀ hNK hK hWp hcp j q (hU hz)
  norm_K := hKb

/-- `costM² (C₀² + C₁²) = C² (C₀² + C₁²) a² h^{-4}`: the product of the two edge costs. -/
theorem costM_sq_mul {C cs μ Y₀ a C₀ C₁ : ℝ} (j : ℤ) :
    costM C cs μ Y₀ a j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) *
        (costM C cs μ Y₀ a j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) =
      C ^ 2 * (C₀ ^ 2 + C₁ ^ 2) * a ^ 2 * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 := by
  have hsq : Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) = C₀ ^ 2 + C₁ ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  unfold costM
  calc C * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 2 * a * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) *
        (C * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 2 * a * Real.sqrt (C₀ ^ 2 + C₁ ^ 2))
      = C ^ 2 * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 * a ^ 2 *
        (Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) := by ring
    _ = _ := by rw [hsq]; ring

/-- **Eq. `(two)` through truncations on Qiu's chart** (T1 + T2 for eq. `(two)`; Qiu `sec:two`
and the proof of `lem:cost`). The hypotheses of `OffCentreCharts.eq_two_of_cost_offCentre` with
slab actions `Dm, Dp` for every truncation level `L` (the slabs of the truncated blocks, `lem:cost`
at cost `M = C h^{-2} a_k` per level), and in addition `lem:cost` for the truncation differences
`D_{L'} - D_L` (`L ≤ L'`) at cost `M δ_L`, `0 < δ_L → 0` (the S-cost difference bound). The test
coefficients `Wm, Wp`, the pairing `B` and the kernel do not depend on `L`. If the dyadic block
sums converge in `L` to `Q(α + x)` on the real chart `b < x < a₀`, eq. `(two)` holds. -/
theorem eq_two_of_cost_truncations_offCentre {Q : ℝ → ℂ} {μ b a₀ cs c C C₀ C₁ K₀ C₄ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b) (ha₀' : a₀ ≤ π / (2 * μ))
    (hcs : 0 < cs) (hc : 0 < c) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1)
    (Dm Dp : ℝ → ℕ → ℤ → ℕ → ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → H)
    (K : ℝ → ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hcm : ∀ α k j L, CostRealInputW (Dm α k j L) (Wm α k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    (hcp : ∀ α k j L, CostRealInputW (Dp α k j L) (Wp α k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    {δ : ℝ → ℕ → ℕ → ℝ} (hδ0 : ∀ α k L, 0 < δ α k L)
    (hδ : ∀ α k, Tendsto (δ α k) atTop (𝓝 0))
    (hdm : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dm α k j L' n - Dm α k j L n) (Wm α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * δ α k L) C₁)
    (hdp : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dp α k j L' n - Dp α k j L n) (Wp α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * δ α k L) C₁)
    (hKz : ∀ α k j n, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      DifferentiableOn ℂ (fun z => K α k j n z v) (offRect b a₀ (Y₀ k - 1)))
    (hKv : ∀ α k j n, ∀ z ∈ offRect b a₀ (Y₀ k - 1),
      ContinuousOn (K α k j n z) (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)))
    (hKb : ∀ α k j n, ∀ z ∈ offRect b a₀ (Y₀ k - 1),
      ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      ‖K α k j n z v‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (((2 : ℝ) ^ j)⁻¹ * Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn (B α) (edge (Dm α k j L) (Wm α k j))
        (edge (Dp α k j L) (Wp α k j)) (K α k j) ((2 : ℝ) ^ j) x) atTop (𝓝 (Q (α + x)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hμ0 : 0 < μ := by linarith
  set c₀ : ℝ := (b + a₀) / 2 with hc₀
  have ha' : π / 8 < (a₀ - b) / 2 := by linarith
  have hS : 0 < sumConstW fw l :=
    sumConstW_pos fw_nonneg summable_fw (by rw [fw_zero]; norm_num) hl
  set sq : ℝ := Real.sqrt (C₀ ^ 2 + C₁ ^ 2)
  set Kc : ℝ := C ^ 2 * (C₀ ^ 2 + C₁ ^ 2)
  set Kt : ℝ := 11 / 4 * Kc * C₄ * sumConstW fw l
  have hKt : 0 < Kt := by simp only [Kt, Kc]; positivity
  set M : ℕ → ℤ → ℝ := fun k j => costM C cs μ (Y₀ k) (a k) j
  have hM : ∀ k j, 0 < M k j := fun k j => costM_pos hC hcs (ha k) j
  have hR : ∀ j : ℤ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => zpow_pos two_pos j
  -- the block hypotheses on the chart, with two costs
  have H₂ : ∀ α k j {Dm' Dp' : ℤ × ℤ → H →L[ℂ] H} {Mm Mp : ℝ}, 0 < Mm → 0 < Mp →
      CostRealInputW Dm' (Wm α k j) (π / (2 * μ)) (N k) Mm C₁ →
      CostRealInputW Dp' (Wp α k j) (π / (2 * μ)) (N k) Mp C₁ →
      BlockHypW (offRect b a₀ (Y₀ k - 1)) (B α) (edge Dm' (Wm α k j)) (edge Dp' (Wp α k j))
        (K α k j) ((2 : ℝ) ^ j) c (Mm * sq) (Mp * sq) C₄ fw l :=
    fun α k j _ _ _ _ hMm hMp hm hp => blockHyp_of_cost₂ (hB α) (offRect_subset_rect hb)
      hMm hMp hμ0 (by linarith [hY₀2 k]) ha₀' (hNK k) hK (hWm α k j) (hWp α k j) hm hp
      (hR j) hc.le hC₄.le hl (hKz α k j) (hKv α k j) (hKb α k j)
  have HL : ∀ α k j L, BlockHypW (offRect b a₀ (Y₀ k - 1)) (B α) (edge (Dm α k j L) (Wm α k j))
      (edge (Dp α k j L) (Wp α k j)) (K α k j) ((2 : ℝ) ^ j) c (M k j * sq) (M k j * sq)
      C₄ fw l := fun α k j L => H₂ α k j (hM k j) (hM k j) (hcm α k j L) (hcp α k j L)
  have hAB : ∀ k j, M k j * sq * (M k j * sq) ≤
      Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 := fun k j =>
    le_of_eq ((costM_sq_mul j).trans (by simp only [Kc]))
  -- the dyadic charts in the centred coordinate `z = θ - c₀`, one for each truncation level
  set DC : ℝ → ∀ k : ℕ, ℕ → DyadicChart ((a₀ - b) / 2) μ cs c (Kt * a k ^ 2) (Y₀ k) :=
    fun α k L => dyadicChart_of_blocksW (K₀ := Kc * a k ^ 2) (fun _ => B α)
      (fun j i p z => edge (Dm α k j L) (Wm α k j) i p (z + c₀))
      (fun j i p z => edge (Dp α k j L) (Wp α k j) i p (z + c₀))
      (fun j n z v => K α k j n (z + c₀) v) (fun j => M k j * sq) (fun j => M k j * sq)
      (fun j => ((HL α k j L).shift c₀).mono fun _ hz => add_mem_offRect hz) (hAB k) hcs
      (le_of_eq (by simp only [Kt]; ring))
  have hDC : ∀ α k L z, (DC α k L).chartFn z = ∑' j : ℤ, blockFn (B α)
      (edge (Dm α k j L) (Wm α k j)) (edge (Dp α k j L) (Wp α k j)) (K α k j) ((2 : ℝ) ^ j)
      (z + c₀) := fun _ _ _ _ => rfl
  have hcauchy : ∀ α ∈ frames, ∀ k, UniformCauchySeqOn (fun L => (DC α k L).chartFn) atTop
      (rect ((a₀ - b) / 2) (Y₀ k - 1)) := by
    intro α _ k
    refine uniformCauchySeqOn_of_le (T := 2 * Kt * a k ^ 2 * gaussRectConst cs μ c (Y₀ k))
      (hδ α k) fun L L' hLL' z hz => ?_
    have hw : z + (c₀ : ℂ) ∈ offRect b a₀ (Y₀ k - 1) := add_mem_offRect hz
    have hzim : |z.im| ≤ Y₀ k - 1 := (ChartPairing.abs_le_of_mem_rect hz).2
    have hka : 0 ≤ Kt * a k ^ 2 := by positivity
    have hs : ∀ L, Summable (fun j => (DC α k L).G j z) := fun L =>
      ((summable_and_tsum_le hcs hμ hc (hY₀2 k) hka (y := |z.im|) (by rwa [abs_abs])
        (fun j => ((DC α k L).norm_G j z hz).trans_eq (by ring))).1).of_norm
    -- the block of the differences
    set H₁ := fun j => H₂ α k j (mul_pos (hM k j) (hδ0 α k L)) (hM k j) (hdm α k j L L' hLL')
      (hcp α k j L')
    set H₃ := fun j => H₂ α k j (hM k j) (mul_pos (hM k j) (hδ0 α k L)) (hcm α k j L)
      (hdp α k j L L' hLL')
    have hdiff : ∀ j, ‖(DC α k L').G j z - (DC α k L).G j z‖ ≤
        2 * δ α k L * (Kt * a k ^ 2) * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by
      intro j
      change ‖blockFn (B α) (edge (Dm α k j L') (Wm α k j)) (edge (Dp α k j L') (Wp α k j))
          (K α k j) ((2 : ℝ) ^ j) (z + c₀) - blockFn (B α) (edge (Dm α k j L) (Wm α k j))
          (edge (Dp α k j L) (Wp α k j)) (K α k j) ((2 : ℝ) ^ j) (z + c₀)‖ ≤ _
      rw [blockFn_subW (HL α k j L) (HL α k j L') (H₁ j) (H₃ j) hw
        (fun i p => by simp [edge]) (fun i p => by simp [edge])]
      have h1 := (H₁ j).norm_blockFn_le hw
      have h3 := (H₃ j).norm_blockFn_le hw
      rw [im_add_ofReal] at h1 h3
      have he : (M k j * δ α k L * sq) * (M k j * sq) =
          δ α k L * (Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) := by
        rw [← (hAB k j).antisymm (le_of_eq ((costM_sq_mul j).trans (by simp only [Kc])).symm)]
        ring
      have he' : (M k j * sq) * (M k j * δ α k L * sq) =
          δ α k L * (Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) := by
        rw [← he]; ring
      refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans_eq ?_)
      rw [show M k j * δ α k L * sq * (M k j * sq) * C₄ * sumConstW fw l =
          (M k j * δ α k L * sq) * (M k j * sq) * (C₄ * sumConstW fw l) by ring,
        show M k j * sq * (M k j * δ α k L * sq) * C₄ * sumConstW fw l =
          (M k j * sq) * (M k j * δ α k L * sq) * (C₄ * sumConstW fw l) by ring, he, he']
      simp only [Kt]
      ring
    have hδk := (hδ0 α k L).le
    obtain ⟨hsd, hled⟩ := summable_and_tsum_le hcs hμ hc (hY₀2 k)
      (by positivity : 0 ≤ 2 * δ α k L * (Kt * a k ^ 2)) (y := |z.im|) (by rwa [abs_abs]) hdiff
    change ‖∑' j, (DC α k L').G j z - ∑' j, (DC α k L).G j z‖ ≤ _
    rw [← (hs L').tsum_sub (hs L)]
    refine (norm_tsum_le_tsum_norm hsd).trans (hled.trans_eq ?_)
    ring
  have hrealC : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-((a₀ - b) / 2)) ((a₀ - b) / 2),
      Tendsto (fun L => (DC α k L).chartFn x) atTop (𝓝 (Q (α + x + c₀))) := by
    intro α hα k x hx
    have hx' : x + c₀ ∈ Ioo b a₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := hreal α hα k (x + c₀) hx'
    simp only [hDC]
    rw [← ofReal_add, show α + x + c₀ = α + (x + c₀) by ring]
    exact h
  obtain ⟨F, hF, hFQ, ε, hε, hbd⟩ := eq_two_of_truncations (Q := fun θ => Q (θ + c₀))
    (K := Kt) (a := fun k => a k ^ 2) hμ ha' hcs hc hKt hY₀2 hY₀ (fun k => pow_pos (ha k) 2)
    (by
      have h := hlog.const_mul 2
      rw [mul_zero] at h
      refine h.congr fun k => ?_
      rw [Real.log_pow]; push_cast; ring)
    DC hcauchy hrealC
  refine ⟨fun θ => F (θ - c₀), hF.comp (differentiable_id.sub_const _), fun x => ?_, ε, hε, ?_⟩
  · change F ((x : ℂ) - c₀) = Q x
    rw [← ofReal_sub, hFQ, sub_add_cancel]
  · filter_upwards [hbd] with k hk θ hθ
    refine hk (θ - c₀) ?_
    simpa using hθ

/-- **Eq. `(two)` through truncations with Qiu's kernel** (Qiu `sec:two`, eq. `(chart)`; rungs
K3/K4 discharge the kernel hypotheses). The hypotheses of
`KernelWiring.eq_two_of_cost_offCentre_qiu` with slab actions for every truncation level `L`
and `lem:cost` for the truncation differences at cost `M δ_L`, `δ_L → 0`; the kernel
`qiuKernel (Φ α k j) χ η σ m (h α k j) 2^j` does not depend on `L`. Left as inputs: `lem:cost`
per level and for the differences (S-cost) and the real-axis limit (S-real). -/
theorem eq_two_of_truncations_qiu {Q : ℝ → ℂ} {μ b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ)) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1)
    (Dm Dp : ℝ → ℕ → ℤ → ℕ → ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → H)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hcm : ∀ α k j L, CostRealInputW (Dm α k j L) (Wm α k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    (hcp : ∀ α k j L, CostRealInputW (Dp α k j L) (Wp α k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    {δ : ℝ → ℕ → ℕ → ℝ} (hδ0 : ∀ α k L, 0 < δ α k L)
    (hδ : ∀ α k, Tendsto (δ α k) atTop (𝓝 0))
    (hdm : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dm α k j L' n - Dm α k j L n) (Wm α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * δ α k L) C₁)
    (hdp : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dp α k j L' n - Dp α k j L n) (Wp α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * δ α k L) C₁)
    (Φ : ℝ → ℕ → ℤ → ℂ → H →L[ℂ] H) (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn (B α) (edge (Dm α k j L) (Wm α k j))
        (edge (Dp α k j L) (Wp α k j))
        (qiuKernel (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j)) ((2 : ℝ) ^ j) x) atTop
        (𝓝 (Q (α + x)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hM : 0 ≤ Mχ * Mη := mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
    ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0))
  have hc1 := chartConst_one_nonneg (l := l) hM σ m hsb
  have hNU : 0 ≤ CΦ := (norm_nonneg _).trans (hΦb 0 0 0 1 (by simp))
  have hC₄ : 0 < chartConst l Mχ Mη σ m b CΦ + 1 := by
    rw [chartConst_eq_mul]; positivity
  have hR : ∀ j : ℤ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => zpow_pos two_pos j
  refine eq_two_of_cost_truncations_offCentre (c := 1 / (8 * σ ^ 2))
    (C₄ := chartConst l Mχ Mη σ m b CΦ + 1) hμ hb hba ha₀' hcs (by positivity) hC hC₀ hC₄ hl hK
    hY₀2 hY₀ hNK ha hlog B hB Dm Dp Wm Wp
    (fun α k j => qiuKernel (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j)) hWm hWp hcm hcp hδ0 hδ
    hdm hdp
    (fun α k j n v _ => differentiableOn_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη
      hχbox hηsupp hσ hb0
      ha₀π (hR j) (hh α k j) (hhR α k j) n)
    (fun α k j n z hz => by
      obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact (continuous_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0
        ha₀π h0 h1 h2
        (hR j) (hh α k j) (hhR α k j) n).continuousOn)
    (fun α k j n z hz v _ => ?_) hreal
  obtain ⟨h0, h1, h2⟩ := offRect_facts hz
  refine (kbound_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
    h0 h1 h2 (hR j) (hh α k j) (hhR α k j) n).trans ?_
  have hR0 := hR j
  gcongr
  linarith

end Cost

end StatMech.Ising.Scaling.TruncatedEvenCharts
