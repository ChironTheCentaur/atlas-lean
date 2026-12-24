/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawJ

/-!
# Eq. `(two)` with one Hilbert space per frame

`TruncatedEvenLawJ.eq_two_of_lawPolar_sepTwoJ` treats all frames `α ∈ (π/4)ℤ` in one reflection
space. Qiu's chart at the frame `α` (arXiv:2612.26587, `angle.tex`, `sec:two`) uses the mirror
orthogonal to `R_α e`, so the coordinate frame `α = 0` and the diagonal frame `α = -π/4` have
different reflections and different reflection spaces.

* `HasEvenChart Q α …`: the part of eq. `(two)` that lives at one frame, with no Hilbert space in
  the statement: chart functions at every height, with Qiu's contour bound and equal to `Q(α + x)`
  on the real chart;
* `hasEvenChart_of_lawPolar_sepTwo`: it holds from the inputs of `eq_two_of_lawPolar_sepTwoJ` at
  that frame alone;
* `eq_two_of_hasEvenChart`: charts at `α = 0` and `α = -π/4` and the period `π/2` of `Q` give
  eq. `(two)`.

The proofs of the chain are those of `TruncatedEvenLawJ` at one frame. Following Qiu (credit:
Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TruncatedEvenFrame

open Complex Set Filter Topology MeasureTheory ENNReal UniformSpace
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.TruncatedLawCost StatMech.Ising.Scaling.TruncatedEvenCharts
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.KernelChart
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.EvenOrder
open StatMech.Ising.Scaling.DyadicGaussianSum StatMech.Ising.Scaling.OffCentreCharts
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.TruncatedEvenLawPolar
open StatMech.Ising.Scaling.TruncatedEvenLawReal StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.TruncatedEvenLawJ
open scoped Real

/-! ### The chart of one frame -/

/-- **The chart data of eq. `(two)` at one frame `α`**: at every height `Y₀ k` a function `G k` of
the centred coordinate `z = θ - α - (a₀ + b)/2`, holomorphic on `|Re z| < (a₀ - b)/2`,
`|Im z| < Y₀ k - 1`, with the contour bound of `DyadicChart.norm_chart_le` on `|Im z| = Y₀ k - 2`,
equal to `Q` on the real chart. -/
def HasEvenChart (Q : ℝ → ℂ) (α μ b a₀ cs c : ℝ) (Y₀ a : ℕ → ℝ) : Prop :=
  ∃ K > 0, ∃ G : ℕ → ℂ → ℂ,
    (∀ k, DifferentiableOn ℂ (G k) (rect ((a₀ - b) / 2) (Y₀ k - 1))) ∧
    (∀ k, ∀ z ∈ rect ((a₀ - b) / 2) (Y₀ k - 1), |z.im| = Y₀ k - 2 →
      ‖G k z‖ ≤ K * a k ^ 2 * (hEvenConst cs μ ^ 4 * dyadicConst 4 c *
        Real.exp (4 * μ * (Y₀ k - 2)))) ∧
    ∀ k, ∀ x ∈ Ioo (-((a₀ - b) / 2)) ((a₀ - b) / 2), G k x = Q (α + x + (b + a₀) / 2)

/-- The chart only depends on `α` modulo the period `π/2` of `Q`. -/
theorem HasEvenChart.add_period {Q : ℝ → ℂ} {α μ b a₀ cs c : ℝ} {Y₀ a : ℕ → ℝ}
    (H : HasEvenChart Q α μ b a₀ cs c Y₀ a) (hper : ∀ x, Q (x + π / 2) = Q x) (n : ℤ) :
    HasEvenChart Q (α + n * (π / 2)) μ b a₀ cs c Y₀ a := by
  obtain ⟨K, hK, G, hd, hb, hr⟩ := H
  refine ⟨K, hK, G, hd, hb, fun k x hx => ?_⟩
  have hp : Function.Periodic Q (π / 2) := hper
  rw [hr k x hx, show α + n * (π / 2) + x + (b + a₀) / 2 =
    α + x + (b + a₀) / 2 + n * (π / 2) by ring, hp.int_mul n]

/-- **Eq. `(two)` from the coordinate and the diagonal chart** (Qiu, `sec:two`): charts at `α = 0`
and `α = -π/4`, with constants that may differ, and the period `π/2` of `Q`, extend `Q` to an
entire function with `|F(θ)| ≤ exp((4μ + o(1))Y)` on `|Im θ| = Y = Y₀ - 2`. -/
theorem eq_two_of_hasEvenChart {Q : ℝ → ℂ} {μ b a₀ cs c : ℝ} (hba : π / 4 < a₀ - b)
    (hcs : 0 < cs) (hc : 0 < c) {Y₀ : ℕ → ℝ} (hY₀ : Tendsto Y₀ atTop atTop) {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (hper : ∀ x, Q (x + π / 2) = Q x) (H₀ : HasEvenChart Q 0 μ b a₀ cs c Y₀ a)
    (H₁ : HasEvenChart Q (-(π / 4)) μ b a₀ cs c Y₀ a) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  obtain ⟨K₀, hK₀, G₀, hd₀, hb₀, hr₀⟩ := H₀
  obtain ⟨K₁, hK₁, G₁, hd₁, hb₁, hr₁⟩ := H₁
  have hE := pow_pos (hEvenConst_pos hcs μ) 4
  have hD := dyadicConst_pos 4 hc
  -- every frame is one of the two modulo the period
  have hall : ∀ α : ℝ, ∃ G : ℕ → ℂ → ℂ, α ∈ frames →
      (∀ k, DifferentiableOn ℂ (G k) (rect ((a₀ - b) / 2) (Y₀ k - 1))) ∧
      (∀ k, ∀ z ∈ rect ((a₀ - b) / 2) (Y₀ k - 1), |z.im| = Y₀ k - 2 →
        ‖G k z‖ ≤ (K₀ + K₁) * a k ^ 2 * (hEvenConst cs μ ^ 4 * dyadicConst 4 c *
          Real.exp (4 * μ * (Y₀ k - 2)))) ∧
      ∀ k, ∀ x ∈ Ioo (-((a₀ - b) / 2)) ((a₀ - b) / 2), G k x = Q (α + x + (b + a₀) / 2) := by
    intro α
    by_cases hα : α ∈ frames
    swap
    · exact ⟨0, fun h => absurd h hα⟩
    have hp : Function.Periodic Q (π / 2) := hper
    obtain ⟨n, rfl⟩ := hα
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · refine ⟨G₀, fun _ => ⟨hd₀, fun k z hz hzt => (hb₀ k z hz hzt).trans ?_, fun k x hx => ?_⟩⟩
      · gcongr; linarith
      · rw [hr₀ k x hx, ← hp.int_mul m]
        congr 1; push_cast; ring
    · refine ⟨G₁, fun _ => ⟨hd₁, fun k z hz hzt => (hb₁ k z hz hzt).trans ?_, fun k x hx => ?_⟩⟩
      · gcongr; linarith
      · rw [hr₁ k x hx, ← hp.int_mul (m + 1)]
        congr 1; push_cast; ring
  choose G hG using hall
  obtain ⟨F, hF, hFQ, ε, hε, hbd⟩ := eq_two_of_charts (Q := fun θ => Q (θ + (b + a₀) / 2))
    (a₀ := (a₀ - b) / 2) (K := K₀ + K₁) (a := fun k => a k ^ 2) (by linarith) hcs hc
    (add_pos hK₀ hK₁) hY₀ (fun k => pow_pos (ha k) 2)
    (by
      have h := hlog.const_mul 2
      rw [mul_zero] at h
      refine h.congr fun k => ?_
      rw [Real.log_pow]; push_cast; ring)
    G (fun α hα => (hG α hα).1) (fun α hα => (hG α hα).2.1) (fun α hα => (hG α hα).2.2)
  refine ⟨fun θ => F (θ - ((b + a₀) / 2 : ℝ)), hF.comp (differentiable_id.sub_const _),
    fun x => ?_, ε, hε, ?_⟩
  · change F ((x : ℂ) - ((b + a₀) / 2 : ℝ)) = Q x
    rw [← Complex.ofReal_sub, hFQ, sub_add_cancel]
  · filter_upwards [hbd] with k hk θ hθ
    refine hk (θ - ((b + a₀) / 2 : ℝ)) ?_
    simpa using hθ

/-- The chart of one frame through the truncation limit (`TruncatedEvenCharts.eq_two_of_truncations`
at one frame). -/
theorem hasEvenChart_of_truncations {Q : ℝ → ℂ} {α μ b a₀ cs c K : ℝ} (hμ : 1 ≤ μ)
    (hcs : 0 < cs) (hc : 0 < c) (hK : 0 < K) {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k)
    (D : ∀ k : ℕ, ℕ → DyadicChart ((a₀ - b) / 2) μ cs c (K * a k ^ 2) (Y₀ k))
    (hcauchy : ∀ k, UniformCauchySeqOn (fun L => (D k L).chartFn) atTop
      (rect ((a₀ - b) / 2) (Y₀ k - 1)))
    (hreal : ∀ k, ∀ x ∈ Ioo (-((a₀ - b) / 2)) ((a₀ - b) / 2),
      Tendsto (fun L => (D k L).chartFn x) atTop (𝓝 (Q (α + x + (b + a₀) / 2)))) :
    HasEvenChart Q α μ b a₀ cs c Y₀ a := by
  have hKa : ∀ k, 0 ≤ K * a k ^ 2 := fun k => (mul_pos hK (pow_pos (ha k) 2)).le
  have hU : ∀ k, IsOpen (rect ((a₀ - b) / 2) (Y₀ k - 1)) := fun k =>
    isOpen_Ioo.reProdIm isOpen_Ioo
  have hlim : ∀ k, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (rect ((a₀ - b) / 2) (Y₀ k - 1)) ∧
      ∀ z ∈ rect ((a₀ - b) / 2) (Y₀ k - 1),
        Tendsto (fun L => (D k L).chartFn z) atTop (𝓝 (g z)) := by
    intro k
    have hpt : ∀ z ∈ rect ((a₀ - b) / 2) (Y₀ k - 1), ∃ w,
        Tendsto (fun L => (D k L).chartFn z) atTop (𝓝 w) := fun z hz =>
      cauchySeq_tendsto_of_complete ((hcauchy k).cauchySeq hz)
    choose! g hg using hpt
    have hu := (hcauchy k).tendstoUniformlyOn_of_tendsto hg
    exact ⟨g, hu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun L => (D k L).chart_holo hcs hμ hc (hY₀2 k) (hKa k)) (hU k), hg⟩
  choose G hG using hlim
  refine ⟨K, hK, G, fun k => (hG k).1, fun k z hz hzt => ?_, fun k x hx => ?_⟩
  · exact le_of_tendsto ((hG k).2 z hz).norm (Eventually.of_forall fun L =>
      ((D k L).norm_chart_le hcs hμ hc (hY₀2 k) (hKa k) hz hzt).trans_eq (by ring))
  · have hxr : (x : ℂ) ∈ rect ((a₀ - b) / 2) (Y₀ k - 1) := by
      simp only [rect, mem_reProdIm, mem_Ioo, ofReal_re, ofReal_im]
      exact ⟨hx, by linarith [hY₀2 k], by linarith [hY₀2 k]⟩
    exact tendsto_nhds_unique ((hG k).2 x hxr) (hreal k x hx)

/-! ### The chain of `TruncatedEvenLawJ` at one frame -/

section Cost

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The chart of one frame: `eq_two_of_cost_truncations_offCentreJ` at the frame `α`. -/
theorem hasEvenChart_of_cost_truncations {Q : ℝ → ℂ} {α : ℝ} {μ b a₀ cs c C C₀ C₁ K₀ C₄ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (hb : -a₀ ≤ b) (ha₀' : a₀ ≤ π / (2 * μ))
    (hcs : 0 < cs) (hc : 0 < c) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (B : H →L[ℂ] H →L[ℂ] ℂ) (hB : ‖B‖ ≤ 1)
    (Dm Dp : ℕ → ℤ → ℕ → ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℕ → ℤ → ℤ × ℤ → ℂ → H)
    (K : ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H)
    (hWm : ∀ k j, CoeffDecay (Wm k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hWp : ∀ k j, CoeffDecay (Wp k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hcm : ∀ k j L, CostRealInputW (Dm k j L) (Wm k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    (hcp : ∀ k j L, CostRealInputW (Dp k j L) (Wp k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    {ρ : ℕ → ℤ → ℝ} {γ : ℕ → ℕ → ℝ} {Aρ : ℕ → ℝ} {p : ℕ}
    (hρ0 : ∀ k j, 0 < ρ k j)
    (hρ : ∀ k j, ρ k j ≤ Aρ k * (1 + (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p))
    (hγ0 : ∀ k L, 0 < γ k L) (hγ : ∀ k, Tendsto (γ k) atTop (𝓝 0))
    (hdm : ∀ k j L L', L ≤ L' →
      CostRealInputW (fun n => Dm k j L' n - Dm k j L n) (Wm k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ k j * γ k L)) C₁)
    (hdp : ∀ k j L L', L ≤ L' →
      CostRealInputW (fun n => Dp k j L' n - Dp k j L n) (Wp k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ k j * γ k L)) C₁)
    (hKz : ∀ k j n, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      DifferentiableOn ℂ (fun z => K k j n z v) (offRect b a₀ (Y₀ k - 1)))
    (hKv : ∀ k j n, ∀ z ∈ offRect b a₀ (Y₀ k - 1), ∀ w,
      ContinuousOn (fun v => K k j n z v w) (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)))
    (hKb : ∀ k j n, ∀ z ∈ offRect b a₀ (Y₀ k - 1),
      ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      ‖K k j n z v‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (((2 : ℝ) ^ j)⁻¹ * Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)))
    (hreal : ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn B (edge (Dm k j L) (Wm k j))
        (edge (Dp k j L) (Wp k j)) (K k j) ((2 : ℝ) ^ j) x) atTop (𝓝 (Q (α + x)))) :
    HasEvenChart Q α μ b a₀ cs c Y₀ a := by
  have hμ0 : 0 < μ := by linarith
  set c₀ : ℝ := (b + a₀) / 2 with hc₀
  have hS : 0 < sumConstW fw l :=
    sumConstW_pos fw_nonneg summable_fw (by rw [fw_zero]; norm_num) hl
  set sq : ℝ := Real.sqrt (C₀ ^ 2 + C₁ ^ 2)
  set Kc : ℝ := C ^ 2 * (C₀ ^ 2 + C₁ ^ 2)
  set Kt : ℝ := 11 / 4 * Kc * C₄ * sumConstW fw l
  have hKt : 0 < Kt := by simp only [Kt, Kc]; positivity
  set M : ℕ → ℤ → ℝ := fun k j => costM C cs μ (Y₀ k) (a k) j
  have hM : ∀ k j, 0 < M k j := fun k j => costM_pos hC hcs (ha k) j
  have hR : ∀ j : ℤ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => zpow_pos two_pos j
  have hρs : ∀ k, Summable (fun j : ℤ => ρ k j * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)) := fun k =>
    summable_weight hcs hμ (by linarith [hY₀2 k]) (by positivity) (fun j => (hρ0 k j).le)
      (hρ k)
  -- the block hypotheses on the chart, with two costs
  have H₂ : ∀ k j {Dm' Dp' : ℤ × ℤ → H →L[ℂ] H} {Mm Mp : ℝ}, 0 < Mm → 0 < Mp →
      CostRealInputW Dm' (Wm k j) (π / (2 * μ)) (N k) Mm C₁ →
      CostRealInputW Dp' (Wp k j) (π / (2 * μ)) (N k) Mp C₁ →
      BlockHypW (offRect b a₀ (Y₀ k - 1)) B (edge Dm' (Wm k j)) (edge Dp' (Wp k j))
        (K k j) ((2 : ℝ) ^ j) c (Mm * sq) (Mp * sq) C₄ fw l :=
    fun k j _ _ _ _ hMm hMp hm hp => blockHyp_of_cost₂S hB (offRect_subset_rect hb)
      hMm hMp hμ0 (by linarith [hY₀2 k]) ha₀' (hNK k) hK (hWm k j) (hWp k j) hm hp
      (hR j) hc.le hC₄.le hl (hKz k j) (hKv k j) (hKb k j)
  have HL : ∀ k j L, BlockHypW (offRect b a₀ (Y₀ k - 1)) B (edge (Dm k j L) (Wm k j))
      (edge (Dp k j L) (Wp k j)) (K k j) ((2 : ℝ) ^ j) c (M k j * sq) (M k j * sq)
      C₄ fw l := fun k j L => H₂ k j (hM k j) (hM k j) (hcm k j L) (hcp k j L)
  have hAB : ∀ k j, M k j * sq * (M k j * sq) ≤
      Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 := fun k j =>
    le_of_eq ((costM_sq_mul j).trans (by simp only [Kc]))
  -- the dyadic charts in the centred coordinate `z = θ - c₀`, one for each truncation level
  set DC : ∀ k : ℕ, ℕ → DyadicChart ((a₀ - b) / 2) μ cs c (Kt * a k ^ 2) (Y₀ k) :=
    fun k L => dyadicChart_of_blocksW (K₀ := Kc * a k ^ 2) (fun _ => B)
      (fun j i p z => edge (Dm k j L) (Wm k j) i p (z + c₀))
      (fun j i p z => edge (Dp k j L) (Wp k j) i p (z + c₀))
      (fun j n z v => K k j n (z + c₀) v) (fun j => M k j * sq) (fun j => M k j * sq)
      (fun j => ((HL k j L).shift c₀).mono fun _ hz => add_mem_offRect hz) (hAB k) hcs
      (le_of_eq (by simp only [Kt]; ring))
  have hDC : ∀ k L z, (DC k L).chartFn z = ∑' j : ℤ, blockFn B
      (edge (Dm k j L) (Wm k j)) (edge (Dp k j L) (Wp k j)) (K k j) ((2 : ℝ) ^ j)
      (z + c₀) := fun _ _ _ => rfl
  have hcauchy : ∀ k, UniformCauchySeqOn (fun L => (DC k L).chartFn) atTop
      (rect ((a₀ - b) / 2) (Y₀ k - 1)) := by
    intro k
    refine uniformCauchySeqOn_of_le (T := 2 * Kt * a k ^ 2 * gaussRectConstJ cs μ c (Y₀ k) (ρ k))
      (hγ k) fun L L' hLL' z hz => ?_
    have hw : z + (c₀ : ℂ) ∈ offRect b a₀ (Y₀ k - 1) := add_mem_offRect hz
    have hzim : |z.im| ≤ Y₀ k - 1 := (ChartPairing.abs_le_of_mem_rect hz).2
    have hka : 0 ≤ Kt * a k ^ 2 := by positivity
    have hs : ∀ L, Summable (fun j => (DC k L).G j z) := fun L =>
      ((summable_and_tsum_le hcs hμ hc (hY₀2 k) hka (y := |z.im|) (by rwa [abs_abs])
        (fun j => ((DC k L).norm_G j z hz).trans_eq (by ring))).1).of_norm
    -- the block of the differences
    set H₁ := fun j => H₂ k j (mul_pos (hM k j) (mul_pos (hρ0 k j) (hγ0 k L))) (hM k j)
      (hdm k j L L' hLL')
      (hcp k j L')
    set H₃ := fun j => H₂ k j (hM k j) (mul_pos (hM k j) (mul_pos (hρ0 k j) (hγ0 k L)))
      (hcm k j L)
      (hdp k j L L' hLL')
    have hdiff : ∀ j, ‖(DC k L').G j z - (DC k L).G j z‖ ≤
        2 * (ρ k j * γ k L) * (Kt * a k ^ 2) * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by
      intro j
      change ‖blockFn B (edge (Dm k j L') (Wm k j)) (edge (Dp k j L') (Wp k j))
          (K k j) ((2 : ℝ) ^ j) (z + c₀) - blockFn B (edge (Dm k j L) (Wm k j))
          (edge (Dp k j L) (Wp k j)) (K k j) ((2 : ℝ) ^ j) (z + c₀)‖ ≤ _
      rw [blockFn_subW (HL k j L) (HL k j L') (H₁ j) (H₃ j) hw
        (fun i p => by simp [edge]) (fun i p => by simp [edge])]
      have h1 := (H₁ j).norm_blockFn_le hw
      have h3 := (H₃ j).norm_blockFn_le hw
      rw [im_add_ofReal] at h1 h3
      have he : (M k j * (ρ k j * γ k L) * sq) * (M k j * sq) =
          (ρ k j * γ k L) * (Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) := by
        rw [← (hAB k j).antisymm (le_of_eq ((costM_sq_mul j).trans (by simp only [Kc])).symm)]
        ring
      have he' : (M k j * sq) * (M k j * (ρ k j * γ k L) * sq) =
          (ρ k j * γ k L) * (Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) := by
        rw [← he]; ring
      refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans_eq ?_)
      rw [show M k j * (ρ k j * γ k L) * sq * (M k j * sq) * C₄ * sumConstW fw l =
          (M k j * (ρ k j * γ k L) * sq) * (M k j * sq) * (C₄ * sumConstW fw l) by ring,
        show M k j * sq * (M k j * (ρ k j * γ k L) * sq) * C₄ * sumConstW fw l =
          (M k j * sq) * (M k j * (ρ k j * γ k L) * sq) * (C₄ * sumConstW fw l) by ring,
        he, he']
      simp only [Kt]
      ring
    have hγk := (hγ0 k L).le
    obtain ⟨hsd, hled⟩ := summable_and_tsum_le_J hcs hc
      (by positivity : 0 ≤ 2 * γ k L * (Kt * a k ^ 2)) (y := |z.im|) (by rwa [abs_abs])
      (fun j => (hρ0 k j).le) (hρs k) (fun j => (hdiff j).trans_eq (by ring))
    change ‖∑' j, (DC k L').G j z - ∑' j, (DC k L).G j z‖ ≤ _
    rw [← (hs L').tsum_sub (hs L)]
    refine (norm_tsum_le_tsum_norm hsd).trans (hled.trans_eq ?_)
    ring
  have hrealC : ∀ k, ∀ x ∈ Ioo (-((a₀ - b) / 2)) ((a₀ - b) / 2),
      Tendsto (fun L => (DC k L).chartFn x) atTop (𝓝 (Q (α + x + c₀))) := by
    intro k x hx
    have hx' : x + c₀ ∈ Ioo b a₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := hreal k (x + c₀) hx'
    simp only [hDC]
    rw [← Complex.ofReal_add, show α + x + c₀ = α + (x + c₀) by ring]
    exact h
  exact hasEvenChart_of_truncations hμ hcs hc hKt hY₀2 ha DC hcauchy fun k x hx => by
    simpa only [hc₀] using hrealC k x hx

/-- The chart of one frame: `eq_two_of_truncations_qiuJ` at the frame `α`. -/
theorem hasEvenChart_of_truncations_qiu {Q : ℝ → ℂ} {α : ℝ} {μ b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : b < a₀)
    (ha₀' : a₀ ≤ π / (2 * μ)) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (B : H →L[ℂ] H →L[ℂ] ℂ) (hB : ‖B‖ ≤ 1)
    (Dm Dp : ℕ → ℤ → ℕ → ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℕ → ℤ → ℤ × ℤ → ℂ → H)
    (hWm : ∀ k j, CoeffDecay (Wm k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hWp : ∀ k j, CoeffDecay (Wp k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hcm : ∀ k j L, CostRealInputW (Dm k j L) (Wm k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    (hcp : ∀ k j L, CostRealInputW (Dp k j L) (Wp k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    {ρ : ℕ → ℤ → ℝ} {γ : ℕ → ℕ → ℝ} {Aρ : ℕ → ℝ} {p : ℕ}
    (hρ0 : ∀ k j, 0 < ρ k j)
    (hρ : ∀ k j, ρ k j ≤ Aρ k * (1 + (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p))
    (hγ0 : ∀ k L, 0 < γ k L) (hγ : ∀ k, Tendsto (γ k) atTop (𝓝 0))
    (hdm : ∀ k j L L', L ≤ L' →
      CostRealInputW (fun n => Dm k j L' n - Dm k j L n) (Wm k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ k j * γ k L)) C₁)
    (hdp : ∀ k j L L', L ≤ L' →
      CostRealInputW (fun n => Dp k j L' n - Dp k j L n) (Wp k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ k j * γ k L)) C₁)
    (Φ : ℕ → ℤ → ℂ → H →L[ℂ] H) (hΦ : ∀ k j, DifferentiableOn ℂ (Φ k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ k j, ∀ w : ℂ, 0 < w.re → ‖Φ k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℕ → ℤ → ℝ) (hh : ∀ k j, 0 ≤ h k j)
    (hhR : ∀ k j, 32 * h k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℕ → ℤ → ℝ → H →L[ℂ] H) (hU1 : ∀ k j v, ‖U k j v‖ ≤ 1)
    (hUc : ∀ k j w, Continuous (fun v => U k j v w))
    (hreal : ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn B (edge (Dm k j L) (Wm k j))
        (edge (Dp k j L) (Wp k j))
        (qiuKernelU (Φ k j) χ η σ m (h k j) ((2 : ℝ) ^ j) (U k j)) ((2 : ℝ) ^ j) x) atTop
        (𝓝 (Q (α + x)))) :
    HasEvenChart Q α μ b a₀ cs (1 / (8 * σ ^ 2)) Y₀ a := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hM : 0 ≤ Mχ * Mη := mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
    ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0))
  have hc1 := chartConst_one_nonneg (l := l) hM σ m hsb
  have hNU : 0 ≤ CΦ := (norm_nonneg _).trans (hΦb 0 0 1 (by simp))
  have hC₄ : 0 < chartConst l Mχ Mη σ m b CΦ + 1 := by
    rw [chartConst_eq_mul]; positivity
  have hR : ∀ j : ℤ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => zpow_pos two_pos j
  refine hasEvenChart_of_cost_truncations (c := 1 / (8 * σ ^ 2))
    (C₄ := chartConst l Mχ Mη σ m b CΦ + 1) hμ hb ha₀' hcs (by positivity) hC hC₀ hC₄ hl hK
    hY₀2 hNK ha B hB Dm Dp Wm Wp
    (fun k j => qiuKernelU (Φ k j) χ η σ m (h k j) ((2 : ℝ) ^ j) (U k j))
    hWm hWp hcm hcp hρ0 hρ hγ0 hγ
    hdm hdp
    (fun k j n v _ => DifferentiableOn.clm_comp (differentiableOn_qiuKernel (Φ k j) (hΦ k j)
      (hΦb k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π (hR j) (hh k j) (hhR k j) n)
      (differentiableOn_const _))
    (fun k j n z hz w => by
      obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact (continuous_qiuKernel (Φ k j) (hΦ k j) (hΦb k j) hχ hη hMχ hMη hχbox hηsupp hσ
        hb0 ha₀π h0 h1 h2 (hR j) (hh k j) (hhR k j) n).continuousOn.clm_apply
        (hUc k j w).continuousOn)
    (fun k j n z hz v _ => ?_) hreal
  obtain ⟨h0, h1, h2⟩ := offRect_facts hz
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (hU1 k j v)).trans ?_
  refine (kbound_qiuKernel (Φ k j) (hΦ k j) (hΦb k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
    h0 h1 h2 (hR j) (hh k j) (hhR k j) n).trans ?_
  have hR0 := hR j
  gcongr
  linarith

end Cost

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- The chart of one frame: `eq_two_of_polar_truncations_qiuJ` at the frame `α`. -/
theorem hasEvenChart_of_polar {Q : ℝ → ℂ} {α : ℝ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : b < a₀)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ‖B‖ ≤ 1) (Sm Sp : ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ k j, CoeffDecay (Wm k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ k j, CoeffDecay (Wp k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ k j, RealL4 (Wm k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ k j, RealL4 (Wp k j) (π / (2 * μ')) C₁)
    (hpm : ∀ k j, (Sm k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j))
    (hpp : ∀ k j, (Sp k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j))
    {ρ : ℕ → ℤ → ℝ} {γ : ℕ → ℕ → ℝ} {Aρ : ℕ → ℝ} {p : ℕ}
    (hρ0 : ∀ k j, 0 < ρ k j)
    (hρ : ∀ k j, ρ k j ≤ Aρ k * (1 + (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p))
    (hγ0 : ∀ k L, 0 < γ k L) (hγ : ∀ k, Tendsto (γ k) atTop (𝓝 0))
    (htm : ∀ k j L, (Sm k j).PolarTail (N k) L
      (costM C cs μ' (Y₀ k) (a k) j * (ρ k j * γ k L)))
    (htp : ∀ k j L, (Sp k j).PolarTail (N k) L
      (costM C cs μ' (Y₀ k) (a k) j * (ρ k j * γ k L)))
    (Φ : ℕ → ℤ → ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (hΦ : ∀ k j, DifferentiableOn ℂ (Φ k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ k j, ∀ w : ℂ, 0 < w.re → ‖Φ k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℕ → ℤ → ℝ) (hh : ∀ k j, 0 ≤ h k j)
    (hhR : ∀ k j, 32 * h k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℕ → ℤ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V) (hU1 : ∀ k j v, ‖U k j v‖ ≤ 1)
    (hUc : ∀ k j w, Continuous (fun v => U k j v w))
    (hreal : ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn B (edge ((Sm k j).D L) (Wm k j))
        (edge ((Sp k j).D L) (Wp k j))
        (qiuKernelU (Φ k j) χ η σ m (h k j) ((2 : ℝ) ^ j) (U k j)) ((2 : ℝ) ^ j) x) atTop
        (𝓝 (Q (α + x)))) :
    HasEvenChart Q α μ' b a₀ cs (1 / (8 * σ ^ 2)) Y₀ a := by
  have hM : ∀ k j, 0 ≤ costM C cs μ' (Y₀ k) (a k) j := fun k j => (costM_pos hC hcs (ha k) j).le
  exact hasEvenChart_of_truncations_qiu hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hl hK hY₀2 hNK ha
    B hB (fun k j L => (Sm k j).D L) (fun k j L => (Sp k j).D L) Wm Wp hWm hWp
    (fun k j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpm k j) (hWm4 k j) L)
    (fun k j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpp k j) (hWp4 k j) L)
    hρ0 hρ hγ0 hγ
    (fun k j L L' hLL => costRealInputW_sub_of_polar _
      (fun L => mul_nonneg (hM k j) (mul_pos (hρ0 k j) (hγ0 k L)).le) hC₁ (htm k j)
      (hWm4 k j) hLL)
    (fun k j L L' hLL => costRealInputW_sub_of_polar _
      (fun L => mul_nonneg (hM k j) (mul_pos (hρ0 k j) (hγ0 k L)).le) hC₁ (htp k j)
      (hWp4 k j) hLL)
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc hreal

end Law

section LawPolarSec

variable {d : ℕ} [MomentScales d] {T : TestFamily d} {hd : 2 < d} {Θ : (ℕ → ℝ) → (ℕ → ℝ)}
  {hΘ : MeasurePreserving Θ (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd : Measure (ℕ → ℝ))}
  {V : Submodule ℂ (Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)))}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- The chart of one frame: `eq_two_of_lawPolar_qiuJ` at the frame `α`. -/
theorem hasEvenChart_of_lawPolar {Q : ℝ → ℂ} {α : ℝ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : b < a₀)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k)
    {N : ℕ → ℕ} (hN1 : ∀ k, 1 ≤ N k) (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ‖B‖ ≤ 1) (Sm Sp : ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ k j, CoeffDecay (Wm k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ k j, CoeffDecay (Wp k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ k j, RealL4 (Wm k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ k j, RealL4 (Wp k j) (π / (2 * μ')) C₁)
    (Am Ap : ℕ → ℤ → ℕ) (Bm Bp : ℕ → ℤ → ℝ) (hBm : ∀ k j, 0 ≤ Bm k j)
    (hBp : ∀ k j, 0 ≤ Bp k j)
    (hdm : ∀ k j, LawPolarData T hd (Sm k j) (N k) (Am k j) (Bm k j))
    (hdp : ∀ k j, LawPolarData T hd (Sp k j) (N k) (Ap k j) (Bp k j))
    (K₄ : ℕ → ℤ → ℝ) (hK₄ : ∀ k j, 0 < K₄ k j) {A₄ : ℕ → ℝ} {p : ℕ}
    (hA₄ : ∀ k, 0 ≤ A₄ k)
    (hK₄h : ∀ k j, K₄ k j ≤ A₄ k * (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p)
    (hm4 : ∀ k j n, eLpNorm ((Sm k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ k j))
    (hp4 : ∀ k j n, eLpNorm ((Sp k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ k j))
    (hcm : ∀ k j, polarConst d (Am k j) 4 (Bm k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (hcp : ∀ k j, polarConst d (Ap k j) 4 (Bp k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (Φ : ℕ → ℤ → ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (hΦ : ∀ k j, DifferentiableOn ℂ (Φ k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ k j, ∀ w : ℂ, 0 < w.re → ‖Φ k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℕ → ℤ → ℝ) (hh : ∀ k j, 0 ≤ h k j)
    (hhR : ∀ k j, 32 * h k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℕ → ℤ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V) (hU1 : ∀ k j v, ‖U k j v‖ ≤ 1)
    (hUc : ∀ k j w, Continuous (fun v => U k j v w))
    (hreal : ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn B (edge ((Sm k j).D L) (Wm k j))
        (edge ((Sp k j).D L) (Wp k j))
        (qiuKernelU (Φ k j) χ η σ m (h k j) ((2 : ℝ) ^ j) (U k j)) ((2 : ℝ) ^ j) x) atTop
        (𝓝 (Q (α + x)))) :
    HasEvenChart Q α μ' b a₀ cs (1 / (8 * σ ^ 2)) Y₀ a :=
  hasEvenChart_of_polar hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hC₁ hl hK hY₀2 hNK ha
    B hB Sm Sp Wm Wp hWm hWp hWm4 hWp4
    (fun k j => polar_of_lawPolarData _ (hN1 k) (hBm k j) (hdm k j)
      ((polarConst_mono_r d _ (hBm k j) (by norm_num)).trans (hcm k j)))
    (fun k j => polar_of_lawPolarData _ (hN1 k) (hBp k j) (hdp k j)
      ((polarConst_mono_r d _ (hBp k j) (by norm_num)).trans (hcp k j)))
    (ρ := fun k j => K₄ k j ^ (1 / (2 * N k : ℝ))) (γ := fun k L => tailGain 1 (N k) L)
    (Aρ := fun k => 1 + A₄ k) (p := p)
    (fun k j => Real.rpow_pos_of_pos (hK₄ k j) _)
    (fun k j => rpow_le_of_le_mul (hN1 k) (hK₄ k j).le (hA₄ k)
      (pow_nonneg (inv_nonneg.mpr (hEven_pos hcs (zpow_pos two_pos j)).le) _) (hK₄h k j))
    (fun k L => tailGain_pos one_pos _ L) (fun k => tendsto_tailGain _ (hN1 k))
    (fun k j L => by
      have h := polarTail_of_lawPolarData _ (hN1 k) (hBm k j) (hK₄ k j).le (hdm k j)
        (hm4 k j) (hcm k j) L
      rwa [tailGain_eq_mul (hK₄ k j).le] at h)
    (fun k j L => by
      have h := polarTail_of_lawPolarData _ (hN1 k) (hBp k j) (hK₄ k j).le (hdp k j)
        (hp4 k j) (hcp k j) L
      rwa [tailGain_eq_mul (hK₄ k j).le] at h)
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc hreal

/-- The chart of one frame: `eq_two_of_lawPolar_sepTwoJ` at the frame `α`. -/
theorem hasEvenChart_of_lawPolar_sepTwo {Q : ℝ → ℂ} {α : ℝ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : b < a₀)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k)
    {N : ℕ → ℕ} (hN1 : ∀ k, 1 ≤ N k) (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ‖B‖ ≤ 1) (Sm Sp : ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ k j, CoeffDecay (Wm k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ k j, CoeffDecay (Wp k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ k j, RealL4 (Wm k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ k j, RealL4 (Wp k j) (π / (2 * μ')) C₁)
    (Am Ap : ℕ → ℤ → ℕ) (Bm Bp : ℕ → ℤ → ℝ) (hBm : ∀ k j, 0 ≤ Bm k j)
    (hBp : ∀ k j, 0 ≤ Bp k j)
    (hdm : ∀ k j, LawPolarData T hd (Sm k j) (N k) (Am k j) (Bm k j))
    (hdp : ∀ k j, LawPolarData T hd (Sp k j) (N k) (Ap k j) (Bp k j))
    (K₄ : ℕ → ℤ → ℝ) (hK₄ : ∀ k j, 0 < K₄ k j) {A₄ : ℕ → ℝ} {p : ℕ}
    (hA₄ : ∀ k, 0 ≤ A₄ k)
    (hK₄h : ∀ k j, K₄ k j ≤ A₄ k * (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p)
    (hm4 : ∀ k j n, eLpNorm ((Sm k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ k j))
    (hp4 : ∀ k j n, eLpNorm ((Sp k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ k j))
    (hcm : ∀ k j, polarConst d (Am k j) 4 (Bm k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (hcp : ∀ k j, polarConst d (Ap k j) 4 (Bp k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (Φ : ℕ → ℤ → ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (hΦ : ∀ k j, DifferentiableOn ℂ (Φ k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ k j, ∀ w : ℂ, 0 < w.re → ‖Φ k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℕ → ℤ → ℝ) (hh : ∀ k j, 0 ≤ h k j)
    (hhR : ∀ k j, 32 * h k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℕ → ℤ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V) (hU1 : ∀ k j v, ‖U k j v‖ ≤ 1)
    (hUc : ∀ k j w, Continuous (fun v => U k j v w))
    (hsep : ∀ k, ∀ x ∈ Ioo b a₀,
      TwoSepIdentity Q α x B (Sm k) (Sp k) (Wm k) (Wp k)
        (fun j => qiuKernelU (Φ k j) χ η σ m (h k j) ((2 : ℝ) ^ j) (U k j))) :
    HasEvenChart Q α μ' b a₀ cs (1 / (8 * σ ^ 2)) Y₀ a := by
  have hM : ∀ k j, 0 ≤ costM C cs μ' (Y₀ k) (a k) j := fun k j => (costM_pos hC hcs (ha k) j).le
  have hpolm : ∀ k j, (Sm k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j) := fun k j =>
    polar_of_lawPolarData _ (hN1 k) (hBm k j) (hdm k j)
      ((polarConst_mono_r d _ (hBm k j) (by norm_num)).trans (hcm k j))
  have hpolp : ∀ k j, (Sp k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j) := fun k j =>
    polar_of_lawPolarData _ (hN1 k) (hBp k j) (hdp k j)
      ((polarConst_mono_r d _ (hBp k j) (by norm_num)).trans (hcp k j))
  have hB4 : ∀ (S : TruncBlocks Θ hΘ V) (K : ℝ),
      (∀ n, eLpNorm (S.B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal K) →
      ∀ n, MemLp (S.B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) := fun S K h4 n =>
    lt_of_le_of_lt (h4 n) ENNReal.ofReal_lt_top
  refine hasEvenChart_of_lawPolar (m := m) hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hC₁ hl hK hY₀2
    hN1 hNK ha B hB Sm Sp Wm Wp hWm hWp hWm4 hWp4 Am Ap Bm Bp hBm hBp hdm hdp K₄ hK₄ hA₄ hK₄h
    hm4 hp4
    hcm hcp
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc ?_
  intro k x hx
  have hxa : |x| ≤ π / (2 * μ') := by
    rw [abs_of_pos (hb0.trans hx.1)]; exact hx.2.le.trans ha₀'
  rw [← hsep k x hx]
  exact tendsto_dyadic_of_edges_qiuU hμ hb0 ha₀π hb ha₀' hcs hC (ha k) hl hK (hY₀2 k) (hNK k)
    B hB (fun j L => (Sm k j).D L) (fun j L => (Sp k j).D L) (Wm k) (Wp k)
    (hWm k) (hWp k)
    (fun j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpolm k j) (hWm4 k j) L)
    (fun j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpolp k j) (hWp4 k j) L)
    (Φ k) (hΦ k) (hΦb k) hχ hη hMχ hMη hχbox hηsupp hσ (h k) (hh k) (hhR k)
    (U k) (hU1 k) (hUc k) hx
    (fun j => edgeLim (Sm k j) (Wm k j) x) (fun j => edgeLim (Sp k j) (Wp k j) x)
    (fun j i p => tendsto_edgeLim _ (hWm4 k j) (hB4 _ _ (hm4 k j)) hxa i p)
    (fun j i q => tendsto_edgeLim _ (hWp4 k j) (hB4 _ _ (hp4 k j)) hxa i q)

end LawPolarSec

end StatMech.Ising.Scaling.TruncatedEvenFrame
