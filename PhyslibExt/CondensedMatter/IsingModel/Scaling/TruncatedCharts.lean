/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrder
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Eq. `(one)` from Truncated Middle Insertions (route T1 + T2)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, proof of `lem:cost`: "Let `D` denote either orientation of the slab for
`B_{j,n} 1{|h² B_{j,n}| ≤ L}`. All operator powers below refer to this bounded truncation. [...]
For the difference of truncations at `L' > L ≥ 1` [...] one may take `M = C h⁻² a_J L^{-1/(2N)}` for
this difference. [...] The factor `L^{-1/J}` gives local uniform convergence in the Hilbert space.
On real angles the limit agrees with the representative formula by ordinary `L⁴` approximation."

The middle label of eq. `(block)` is an unbounded field; only its truncations `D_L` are bounded
operators. This file runs `OddOrder.eq_one` through the truncation limit:

* `ChartPairing.summable_term`, `ChartPairing.hasSum_pairing`: the paired sum of one chart
  converges absolutely on the rectangle;
* `uniformCauchySeqOn_of_truncations` (T2): chart data `P L` with the same pairing and outer
  coefficients and slab actions `D_L`, whose differences `D_{L'} - D_L` (`L ≤ L'`) obey the real
  `lem:cost` input at cost `M δ_L` with `δ_L → 0`, have uniformly Cauchy chart functions;
* `eq_one_of_truncations` (T1): eq. `(one)` from a family `P α k L` of truncated chart data with
  constants uniform in `L`, chart functions uniformly Cauchy in `L` on each rectangle, and the
  real-axis identity only in the limit: `pairing_L(x) → Q(α + x)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.OddOrder

open Complex Set Filter Topology
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace ChartPairing

variable {μ a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}

/-- The paired terms of one chart are bounded by `C₋ M √(C₀²+C₁²) w(p) w(q)`. -/
theorem norm_term_le (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hM : 0 < M) (hμ : 0 < μ)
    (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ)) (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) (p q : ℤ × ℤ) {z : ℂ}
    (hz : z ∈ rect a₀ (Y - 1)) :
    ‖P.term p q z‖ ≤ Cm * (M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) *
      (fourierWeight p * fourierWeight q) := by
  have hCm : 0 ≤ Cm := by
    have := (norm_nonneg _).trans (P.norm_Wm 0 z hz)
    exact nonneg_of_mul_nonneg_left this (by unfold fourierWeight; simp)
  have hB : ‖P.term p q z‖ ≤ ‖P.Wm p z‖ * ‖P.D (p + q) (P.Wp q z)‖ := by
    calc ‖P.term p q z‖ ≤ ‖P.B‖ * ‖P.Wm p z‖ * ‖P.D (p + q) (P.Wp q z)‖ := P.B.le_opNorm₂ _ _
      _ ≤ 1 * ‖P.Wm p z‖ * ‖P.D (p + q) (P.Wp q z)‖ := by gcongr; exact P.norm_B
      _ = _ := by ring
  refine hB.trans ((mul_le_mul (P.norm_Wm p z hz)
    (P.norm_D_Wp_le hM hμ hY ha₀ hNK hK (p + q) q hz)
    (norm_nonneg _) (mul_nonneg hCm (fourierWeight_nonneg p))).trans_eq ?_)
  ring

/-- **The paired sum of one chart converges absolutely** on the rectangle. -/
theorem summable_term (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hM : 0 < M) (hμ : 0 < μ)
    (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ)) (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) {z : ℂ}
    (hz : z ∈ rect a₀ (Y - 1)) :
    Summable fun pq : (ℤ × ℤ) × (ℤ × ℤ) => P.term pq.1 pq.2 z :=
  Summable.of_norm_bounded (summable_fourierWeight_pair.mul_left _)
    (fun pq => P.norm_term_le hM hμ hY ha₀ hNK hK pq.1 pq.2 hz)

end ChartPairing

/-! ### T2: uniform Cauchy property from the cost of truncation differences -/

/-- The chart data of the difference of two truncations: same pairing and outer coefficients,
slab actions `D_{L'} - D_L`, cost `M'`. -/
noncomputable def ChartPairing.diff {μ a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (P P' : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (_hB : P'.B = P.B) (_hWm : P'.Wm = P.Wm)
    (_hWp : P'.Wp = P.Wp) {M' : ℝ}
    (hcost : ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μ) →
      ‖((slabAbs (P'.D n - P.D n)) ^ N : E →L[ℂ] E) (P.Wp q x)‖ ≤
        C₁ * fourierWeight q * M' ^ N) :
    ChartPairing E μ a₀ K₀ Y N M' Cm C₀ C₁ where
  B := P.B
  norm_B := P.norm_B
  D n := P'.D n - P.D n
  Wm := P.Wm
  Wp := P.Wp
  hWm := P.hWm
  norm_Wm := P.norm_Wm
  hWp := P.hWp
  norm_Wp := P.norm_Wp
  cost_real := hcost

theorem ChartPairing.diff_pairing {μ a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (P P' : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hB : P'.B = P.B) (hWm : P'.Wm = P.Wm)
    (hWp : P'.Wp = P.Wp) {M' : ℝ}
    (hcost : ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μ) →
      ‖((slabAbs (P'.D n - P.D n)) ^ N : E →L[ℂ] E) (P.Wp q x)‖ ≤
        C₁ * fourierWeight q * M' ^ N)
    (hM : 0 < M) (hμ : 0 < μ) (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ))
    (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) {z : ℂ}
    (hz : z ∈ rect a₀ (Y - 1)) :
    (P.diff P' hB hWm hWp hcost).pairing z = P'.pairing z - P.pairing z := by
  have h1 := P.summable_term hM hμ hY ha₀ hNK hK hz
  have h2 := P'.summable_term hM hμ hY ha₀ hNK hK hz
  rw [ChartPairing.pairing, ChartPairing.pairing, ChartPairing.pairing, ← h2.tsum_sub h1]
  congr 1
  funext pq
  simp only [ChartPairing.term, ChartPairing.diff, hB, hWm, hWp]
  rw [sub_apply, map_sub]

/-- **T2: truncation removal** (Qiu, proof of `lem:cost`). Chart data `P L` with the same pairing
and outer coefficients, whose truncation differences `D_{L'} - D_L` (`L ≤ L'`) obey the real
`lem:cost` input at cost `M δ_L`, `0 < δ_L → 0`: the chart functions are uniformly Cauchy on the
rectangle. -/
theorem uniformCauchySeqOn_of_truncations {μ a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (P : ℕ → ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hB : ∀ L, (P L).B = (P 0).B)
    (hWm : ∀ L, (P L).Wm = (P 0).Wm) (hWp : ∀ L, (P L).Wp = (P 0).Wp) {δ : ℕ → ℝ}
    (hδ0 : ∀ L, 0 < δ L) (hδ : Tendsto δ atTop (𝓝 0))
    (hcost : ∀ L L', L ≤ L' → ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μ) →
      ‖((slabAbs ((P L').D n - (P L).D n)) ^ N : E →L[ℂ] E) ((P L).Wp q x)‖ ≤
        C₁ * fourierWeight q * (M * δ L) ^ N)
    (hM : 0 < M) (hμ : 0 < μ) (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ))
    (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) :
    UniformCauchySeqOn (fun L => (P L).pairing) atTop (rect a₀ (Y - 1)) := by
  set K : ℝ := Cm * (M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) * (∑' p, fourierWeight p) ^ 2
  -- the difference of the chart functions at `L ≤ L'` is bounded by `K δ_L`
  have hd : ∀ L L', L ≤ L' → ∀ z ∈ rect a₀ (Y - 1),
      ‖(P L').pairing z - (P L).pairing z‖ ≤ K * δ L := by
    intro L L' hLL' z hz
    have hBL : (P L').B = (P L).B := (hB L').trans (hB L).symm
    have hWmL : (P L').Wm = (P L).Wm := (hWm L').trans (hWm L).symm
    have hWpL : (P L').Wp = (P L).Wp := (hWp L').trans (hWp L).symm
    set Pd := (P L).diff (P L') hBL hWmL hWpL (hcost L L' hLL')
    rw [← (P L).diff_pairing (P L') hBL hWmL hWpL (hcost L L' hLL') hM hμ hY ha₀ hNK hK hz]
    refine ((Pd.pairing_holo (mul_pos hM (hδ0 L)) hμ hY ha₀ hNK hK).2 z hz).trans_eq ?_
    simp only [K]; ring
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have h0 : K * 0 < ε / 2 := by rw [mul_zero]; exact half_pos hε
  obtain ⟨L₀, hL₀⟩ := ((hδ.const_mul K).eventually (gt_mem_nhds h0)).exists_forall_of_atTop
  refine ⟨L₀, fun m hm n hn z hz => ?_⟩
  have hmn : ‖(P m).pairing z - (P L₀).pairing z‖ < ε / 2 :=
    (hd L₀ m hm z hz).trans_lt (hL₀ L₀ le_rfl)
  have hnn : ‖(P n).pairing z - (P L₀).pairing z‖ < ε / 2 :=
    (hd L₀ n hn z hz).trans_lt (hL₀ L₀ le_rfl)
  rw [dist_eq_norm]
  calc ‖(P m).pairing z - (P n).pairing z‖
      = ‖((P m).pairing z - (P L₀).pairing z) - ((P n).pairing z - (P L₀).pairing z)‖ := by
        ring_nf
    _ ≤ ‖(P m).pairing z - (P L₀).pairing z‖ + ‖(P n).pairing z - (P L₀).pairing z‖ :=
        norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmn hnn
    _ = ε := add_halves ε

/-! ### T1: eq. `(one)` through the truncation limit -/

/-- The limit of uniformly Cauchy chart functions keeps holomorphy and the chart bound. -/
theorem limit_chart {U : Set ℂ} (hU : IsOpen U) {G : ℕ → ℂ → ℂ}
    (hc : UniformCauchySeqOn G atTop U) (hd : ∀ L, DifferentiableOn ℂ (G L) U) {K : ℝ}
    (hb : ∀ L, ∀ z ∈ U, ‖G L z‖ ≤ K) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, ‖g z‖ ≤ K) ∧
      ∀ z ∈ U, Tendsto (fun L => G L z) atTop (𝓝 (g z)) := by
  have hpt : ∀ z ∈ U, ∃ w, Tendsto (fun L => G L z) atTop (𝓝 w) := fun z hz =>
    cauchySeq_tendsto_of_complete (hc.cauchySeq hz)
  choose! g hg using hpt
  have hu : TendstoUniformlyOn G g atTop U := hc.tendstoUniformlyOn_of_tendsto hg
  refine ⟨g, hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hd) hU,
    fun z hz => le_of_tendsto (hg z hz).norm (Eventually.of_forall fun L => hb L z hz), hg⟩

/-- **Eq. `(one)` through truncations** (T1; Qiu, proof of `lem:cost`: "This constructs the
required single action on each vector without taking powers of an unbounded operator"). For every
frame `α`, height `k` and truncation level `L` the chart data `P α k L` carry a bounded slab action
`D_L` (the slab of the truncated block `B_{j,n} 1{|h² B_{j,n}| ≤ L}`), with all constants uniform in
`α, k, L`. If the chart functions are uniformly Cauchy in `L` on each rectangle (T2) and converge
to the moment on the real chart (the representative formula, by `L⁴` approximation), the
conclusion of `OddOrder.eq_one` holds. -/
theorem eq_one_of_truncations {Q : ℝ → ℂ} {μ a₀ K₀ : ℝ} (hμ : 0 < μ) (ha₀ : π / 8 < a₀)
    (ha₀μ : a₀ ≤ π / (2 * μ)) (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {cs C : ℝ} (hcs : 0 < cs) (hC : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) {Cm C₀ C₁ : ℝ} (hCm : 0 < Cm)
    (P : ℝ → ∀ k : ℕ, ℕ → ChartPairing E μ a₀ K₀ (Y₀ k) (N k)
      (C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k) Cm C₀ C₁)
    (hcauchy : ∀ α ∈ frames, ∀ k,
      UniformCauchySeqOn (fun L => (P α k L).pairing) atTop (rect a₀ (Y₀ k - 1)))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      Tendsto (fun L => (P α k L).pairing x) atTop (𝓝 (Q (α + x)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μ + ε k) * (Y₀ k - 2)) := by
  set M : ℕ → ℝ := fun k => C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k
  have hM : ∀ k, 0 < M k := fun k => by simp only [M]; have := ha k; positivity
  set S : ℝ := (∑' p, fourierWeight p) ^ 2
  set Bd : ℕ → ℝ := fun k => Cm * (M k * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) * S
  have hU : ∀ k, IsOpen (rect a₀ (Y₀ k - 1)) := fun k => isOpen_Ioo.reProdIm isOpen_Ioo
  have hhol : ∀ α k L, DifferentiableOn ℂ (P α k L).pairing (rect a₀ (Y₀ k - 1)) ∧
      ∀ z ∈ rect a₀ (Y₀ k - 1), ‖(P α k L).pairing z‖ ≤ Bd k := fun α k L =>
    (P α k L).pairing_holo (hM k) hμ (by linarith [hY₀2 k]) ha₀μ (hN k) hK
  -- the limit chart functions
  have hlim : ∀ α k, ∃ g : ℂ → ℂ, (α ∈ frames → DifferentiableOn ℂ g (rect a₀ (Y₀ k - 1)) ∧
      (∀ z ∈ rect a₀ (Y₀ k - 1), ‖g z‖ ≤ Bd k) ∧
      ∀ z ∈ rect a₀ (Y₀ k - 1), Tendsto (fun L => (P α k L).pairing z) atTop (𝓝 (g z))) := by
    intro α k
    by_cases hα : α ∈ frames
    · obtain ⟨g, h1, h2, h3⟩ := limit_chart (hU k) (hcauchy α hα k) (fun L => (hhol α k L).1)
        (fun L => (hhol α k L).2)
      exact ⟨g, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose G hG using hlim
  have hYk : ∀ t : ℝ, ∃ k, t < Y₀ k - 1 := fun t =>
    ((tendsto_atTop_add_const_right _ (-1) hY₀).eventually_gt_atTop t).exists.imp
      fun k hk => by linarith
  have hrealG : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀, G α k x = Q (α + x) := by
    intro α hα k x hx
    have hxr : (x : ℂ) ∈ rect a₀ (Y₀ k - 1) := by
      simp only [rect, mem_reProdIm, mem_Ioo, ofReal_re, ofReal_im]
      exact ⟨hx, by linarith [hY₀2 k], by linarith [hY₀2 k]⟩
    exact tendsto_nhds_unique ((hG α k hα).2.2 x hxr) (hreal α hα k x hx)
  obtain ⟨F, hF, hFQ, hFB⟩ := entire_of_rect_charts (Y := fun k => Y₀ k - 1) (Q := Q) ha₀ hYk
    (G := G) (fun α hα k => (hG α k hα).1) hrealG
  have hS : 0 < S := by
    have : 0 < ∑' p, fourierWeight p :=
      summable_fourierWeight.tsum_pos fourierWeight_nonneg 0 (by unfold fourierWeight; positivity)
    positivity
  set K' : ℝ := Cm * (Real.sqrt (C₀ ^ 2 + C₁ ^ 2) + 1) * S * C * cs ^ (-2 : ℤ)
  have hK' : 0 < K' := by simp only [K']; have := Real.sqrt_nonneg (C₀ ^ 2 + C₁ ^ 2); positivity
  obtain ⟨ε, hε, hεk⟩ := exists_rate_of_isLittleO (μ := μ) hK' ha hY₀ hlog
  refine ⟨F, hF, hFQ, ε, hε, ?_⟩
  filter_upwards [hεk] with k hk θ hθ
  have hbound := hFB k (t := Y₀ k - 2) (B := Bd k) (by simp)
    (fun α hα z hz => (hG α k hα).2.1 z hz) θ hθ
  refine hbound.trans ?_
  rw [← hk]
  have hexp : (Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) = Real.exp (2 * μ * Y₀ k) := by
    rw [zpow_neg, zpow_two, ← Real.exp_add, ← Real.exp_neg]; ring_nf
  have hMk : M k = C * cs ^ (-2 : ℤ) * Real.exp (2 * μ * Y₀ k) * a k := by
    simp only [M, mul_zpow, hexp]; ring
  have hak := ha k
  calc Bd k
      = (Cm * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * S * C * cs ^ (-2 : ℤ)) *
          (Real.exp (2 * μ * Y₀ k) * a k) := by simp only [Bd]; rw [hMk]; ring
    _ ≤ K' * (Real.exp (2 * μ * Y₀ k) * a k) := by
        gcongr ?_ * _
        simp only [K']
        gcongr
        linarith
    _ = K' * Real.exp (2 * μ * Y₀ k) * a k := by ring

end StatMech.Ising.Scaling.OddOrder
