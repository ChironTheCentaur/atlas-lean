/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngleCharts
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SlabCost

/-!
# One Center in Odd Order: Assembly of Eq. `(one)` (Qiu, `sec:odd`, piece 2d-5C)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:odd`: "Pairing the two Fourier coefficients across this slab gives a
holomorphic function on every smaller rectangle. Lemma `lem:cost` on one side and the ordinary
Fourier bound on the other make the sum absolutely convergent. Take `h = c_* e^{-μ Y₀}` for each
height in `(heights)`. By uniqueness these extensions agree at different heights and on overlapping
real charts. Consequently `Q` is entire and, on `|Im θ| = Y = Y₀ - 2`,
`|Q(θ)| ≤ C exp{(2μ + o(1)) Y}`."

This file assembles that paragraph from the pieces already proved:
* `ChartPairing`: the data of one frame `α ∈ (π/4)ℤ` at one height `Y₀`: left and right Fourier
  coefficients `W⁻_p`, `W⁺_q` (in the offset `A`), the slab actions `D_n` (one per block index
  `n = p + q`), and a continuous bilinear pairing `𝓑`, with the left decay bound, the right
  closed-rectangle bound and the real-axis input of `lem:cost` as fields.
* `ChartPairing.pairing_holo` (step (iii)): `∑_{p,q} 𝓑(W⁻_p, D_{p+q} W⁺_q)` is holomorphic on
  `|Re z| < a₀`, `|Im z| < Y₀ - 1`, bounded by `C₋ · M √(C₀² + C₁²) · (∑ w)²`, via
  `SlabCost.norm_apply_le_cost` on each right coefficient and `AngleCharts.pairing_bound`.
* `entire_of_rect_charts` (step (v), gluing): chart functions in the rotated coordinate `z = θ - α`,
  `α ∈ (π/4)ℤ`, `a₀ > π/8`, that agree with `Q(α + x)` on the real segment glue to one entire
  function; bounds pass to the lines `|Im θ| = Y₀ - 2`.
* `exists_rate_of_isLittleO` (step (v), bookkeeping): `K e^{2μY₀} a_k` with `log a_k = o(Y₀)` is
  `exp((2μ + o(1))(Y₀ - 2))`.
* `eq_one` (eq. `(one)`): the assembly, with `h_k = c_* e^{-μ Y₀(k)}`, `M_k = C h_k^{-2} a_k`
  (`a_k = J^{o(1)}` from eq. `(polar)`). The real-axis identity (iv) is the hypothesis `hreal`.

The concrete outer vectors of eq. `(move)` and the two physics inputs (Fourier decay in the offset,
real-axis identity) are stated in `OddOrderVectors.lean`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.OddOrder

open Complex Set Filter Topology
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open scoped Real

/-! ### Weights -/

/-- `(1 + |p₁| + |p₂|)⁻⁴ ≤ fourierWeight p`: Qiu's decay `(1 + |i|)^{-r}` at `r = 4` dominates the
summable weight of `AngleCharts`. -/
theorem inv_pow_four_le_fourierWeight (p : ℤ × ℤ) :
    ((1 + (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) ^ 4)⁻¹ ≤ fourierWeight p := by
  have ha := abs_nonneg (p.1 : ℝ)
  have hb := abs_nonneg (p.2 : ℝ)
  rw [fourierWeight, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have h : (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) ≤ (1 + (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) ^ 2 := by
    nlinarith
  calc (1 + |(p.1 : ℝ)|) ^ 2 * (1 + |(p.2 : ℝ)|) ^ 2
      = ((1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|)) ^ 2 := by ring
    _ ≤ ((1 + (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by ring

/-! ### One chart at one height -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The slab operator `Q = (D^*D)^{1/2}` of `lem:cost`. -/
noncomputable abbrev slabAbs (D : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt (star D * D)

/-- **The data of one frame at one height** (Qiu `sec:odd`, with `lem:cost`).
`μ, a₀, K₀`: the constants of `lem:cost` (`μ = 6/5`, `a₀ = π/3`); `Y`: the height `Y₀`;
`N`: the power `N = J/2 ≥ K₀ e^{μY₀}`; `M`: the cost per label (`M = C h^{-2} a_J`);
`Cm`: the left decay constant, `C₀`: the right closed-rectangle constant, `C₁`: the right
real-axis constant (eq. `(polar)` and the `L⁴` representative bounds). -/
structure ChartPairing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (μ a₀ K₀ Y : ℝ) (N : ℕ) (M Cm C₀ C₁ : ℝ) where
  /-- The bilinear pairing across the slab (Qiu's `𝓑`, holomorphic in both slots). -/
  B : E →L[ℂ] E →L[ℂ] ℂ
  norm_B : ‖B‖ ≤ 1
  /-- The slab action of the central block with index `n` (eq. `(block)`, `D_{4h}(B_{j,n})`). -/
  D : ℤ × ℤ → E →L[ℂ] E
  /-- The Fourier coefficients in the offset `A` of the left vector `W⁻`. -/
  Wm : ℤ × ℤ → ℂ → E
  /-- The Fourier coefficients in the offset `B` of the right vector `W⁺`. -/
  Wp : ℤ × ℤ → ℂ → E
  hWm : ∀ p, DifferentiableOn ℂ (Wm p) (rect a₀ (Y - 1))
  norm_Wm : ∀ p, ∀ z ∈ rect a₀ (Y - 1), ‖Wm p z‖ ≤ Cm * fourierWeight p
  hWp : ∀ q, DiffContOnCl ℂ (Wp q) (rect (π / (2 * μ)) Y)
  norm_Wp : ∀ q, ∀ z : ℂ, |z.re| ≤ π / (2 * μ) → |z.im| ≤ Y → ‖Wp q z‖ ≤ C₀ * fourierWeight q
  /-- The real-axis input of `lem:cost`: `‖Q^N W⁺_q(x)‖ ≤ C₁ w(q) M^N` for every block. -/
  cost_real : ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μ) →
    ‖((slabAbs (D n)) ^ N : E →L[ℂ] E) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N

namespace ChartPairing

variable {μ a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}

/-- The paired term `𝓑(W⁻_p(z), D_{p+q} W⁺_q(z))` (eq. `(block)` with `n = p + q`). -/
noncomputable def term (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (p q : ℤ × ℤ) (z : ℂ) : ℂ :=
  P.B (P.Wm p z) (P.D (p + q) (P.Wp q z))

/-- The chart function: the full pairing `∑_{p,q} 𝓑(W⁻_p, D_{p+q} W⁺_q)`. -/
noncomputable def pairing (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (z : ℂ) : ℂ :=
  ∑' pq : (ℤ × ℤ) × (ℤ × ℤ), P.term pq.1 pq.2 z

theorem rect_subset {a₀ μ Y : ℝ} (ha₀ : a₀ ≤ π / (2 * μ)) :
    rect a₀ (Y - 1) ⊆ rect (π / (2 * μ)) Y := by
  intro z hz
  simp only [rect, mem_reProdIm, mem_Ioo] at hz ⊢
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

theorem abs_le_of_mem_rect {a Y : ℝ} {z : ℂ} (hz : z ∈ rect a Y) : |z.re| ≤ a ∧ |z.im| ≤ Y := by
  simp only [rect, mem_reProdIm, mem_Ioo] at hz
  exact ⟨abs_le.2 ⟨hz.1.1.le, hz.1.2.le⟩, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩

/-- **The cost of the central label on one right coefficient** (`lem:cost` per block). -/
theorem norm_D_Wp_le (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hM : 0 < M) (hμ : 0 < μ)
    (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ)) (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) (n q : ℤ × ℤ) {z : ℂ}
    (hz : z ∈ rect a₀ (Y - 1)) :
    ‖P.D n (P.Wp q z)‖ ≤ M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * fourierWeight q := by
  have hw := fourierWeight_nonneg q
  obtain ⟨hre, him⟩ := abs_le_of_mem_rect hz
  rw [← norm_sqrt_apply]
  have h := norm_apply_le_cost (isSelfAdjoint_sqrt (P.D n)) hM hμ hY ha₀ hNK hK (P.hWp q)
    (C₀ := C₀ * fourierWeight q) (C₁ := C₁ * fourierWeight q) (P.norm_Wp q)
    (fun x hx => (P.cost_real n q x hx).trans_eq (by ring)) hre him
  refine h.trans_eq ?_
  rw [show (C₀ * fourierWeight q) ^ 2 + (C₁ * fourierWeight q) ^ 2 =
      fourierWeight q ^ 2 * (C₀ ^ 2 + C₁ ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hw]
  ring

/-- **Step (iii): the pairing on one chart** is holomorphic on `|Re z| < a₀`, `|Im z| < Y₀ - 1`,
with `|∑_{p,q} 𝓑(W⁻_p, D_{p+q} W⁺_q)| ≤ C₋ M √(C₀² + C₁²) (∑ w)²`. -/
theorem pairing_holo (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hM : 0 < M) (hμ : 0 < μ)
    (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ)) (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) :
    DifferentiableOn ℂ P.pairing (rect a₀ (Y - 1)) ∧ ∀ z ∈ rect a₀ (Y - 1),
      ‖P.pairing z‖ ≤ Cm * (M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) * (∑' p, fourierWeight p) ^ 2 := by
  have hU : IsOpen (rect a₀ (Y - 1)) := isOpen_Ioo.reProdIm isOpen_Ioo
  refine pairing_bound hU (P := P.term) (fun p q => ?_) (fun p q z hz => ?_)
  · have h1 : DifferentiableOn ℂ (fun z => P.B (P.Wm p z)) (rect a₀ (Y - 1)) :=
      P.B.differentiable.comp_differentiableOn (P.hWm p)
    have h2 : DifferentiableOn ℂ (fun z => P.D (p + q) (P.Wp q z)) (rect a₀ (Y - 1)) :=
      (P.D (p + q)).differentiable.comp_differentiableOn
        ((P.hWp q).differentiableOn.mono (rect_subset ha₀))
    exact h1.clm_apply h2
  · have hB : ‖P.term p q z‖ ≤ ‖P.Wm p z‖ * ‖P.D (p + q) (P.Wp q z)‖ := by
      calc ‖P.term p q z‖ ≤ ‖P.B‖ * ‖P.Wm p z‖ * ‖P.D (p + q) (P.Wp q z)‖ :=
            P.B.le_opNorm₂ _ _
        _ ≤ 1 * ‖P.Wm p z‖ * ‖P.D (p + q) (P.Wp q z)‖ := by gcongr; exact P.norm_B
        _ = _ := by ring
    have hCm : 0 ≤ Cm := by
      have := (norm_nonneg _).trans (P.norm_Wm 0 z hz)
      exact nonneg_of_mul_nonneg_left this (by
        unfold fourierWeight; simp)
    refine hB.trans ((mul_le_mul (P.norm_Wm p z hz)
      (P.norm_D_Wp_le hM hμ hY ha₀ hNK hK (p + q) q hz) (norm_nonneg _)
      (mul_nonneg hCm (fourierWeight_nonneg p))).trans_eq ?_)
    ring

end ChartPairing

/-! ### Gluing the charts -/

/-- The chart centers `α ∈ (π/4)ℤ` (eight frames modulo a full turn). -/
def frames : Set ℝ := {α | ∃ n : ℤ, α = n * (π / 4)}

/-- The charts `|θ - α| < a₀`, `α ∈ (π/4)ℤ`, cover the real line once `a₀ > π/8`. -/
theorem frames_cover {a₀ : ℝ} (ha₀ : π / 8 < a₀) (x : ℝ) :
    ∃ c ∈ frames, x ∈ Ioo (c - a₀) (c + a₀) := by
  have hπ : 0 < π / 4 := by positivity
  set n : ℤ := round (x / (π / 4))
  have h := abs_sub_round (x / (π / 4))
  have h' : |x - n * (π / 4)| ≤ π / 8 := by
    have : x - n * (π / 4) = (x / (π / 4) - n) * (π / 4) := by field_simp
    rw [this, abs_mul, abs_of_pos hπ]
    calc |x / (π / 4) - n| * (π / 4) ≤ 1 / 2 * (π / 4) := by gcongr
      _ = π / 8 := by ring
  refine ⟨n * (π / 4), ⟨n, rfl⟩, ?_, ?_⟩ <;> linarith [abs_le.1 h']

theorem sub_mem_rect_of_mem_chart {c a Y : ℝ} {θ : ℂ} (h : θ ∈ chart c a Y) :
    θ - c ∈ rect a Y := by
  simp only [chart, rect, mem_reProdIm, mem_Ioo, sub_re, sub_im, ofReal_re, ofReal_im,
    sub_zero] at h ⊢
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩

/-- **Step (v), gluing in the rotated coordinate** `z = θ - α`: chart functions `G α k`
holomorphic on `|Re z| < a₀`, `|Im z| < Y k`, agreeing with `Q(α + x)` on the real segment, glue to
one entire `F = Q` on `ℝ`; a bound `B k` on chart `k` holds for `F` on `|Im θ| = t < Y k`. -/
theorem entire_of_rect_charts {Q : ℝ → ℂ} {a₀ : ℝ} (ha₀ : π / 8 < a₀) {Y : ℕ → ℝ}
    (hY : ∀ t : ℝ, ∃ k, t < Y k) {G : ℝ → ℕ → ℂ → ℂ}
    (hd : ∀ α ∈ frames, ∀ k, DifferentiableOn ℂ (G α k) (rect a₀ (Y k)))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀, G α k x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∀ k, ∀ {t B : ℝ}, t < Y k → (∀ α ∈ frames, ∀ z ∈ rect a₀ (Y k), ‖G α k z‖ ≤ B) →
        ∀ θ : ℂ, |θ.im| = t → ‖F θ‖ ≤ B := by
  set G' : ℝ → ℕ → ℂ → ℂ := fun c k θ => G c k (θ - c)
  have hd' : ∀ c ∈ frames, ∀ k, DifferentiableOn ℂ (G' c k) (chart c a₀ (Y k)) := fun c hc k =>
    (hd c hc k).comp ((differentiable_id.sub_const _).differentiableOn)
      (fun θ hθ => sub_mem_rect_of_mem_chart hθ)
  have hreal' : ∀ c ∈ frames, ∀ k, ∀ x ∈ Ioo (c - a₀) (c + a₀), G' c k x = Q x := by
    intro c hc k x hx
    simp only [G']
    rw [show (x : ℂ) - c = ((x - c : ℝ) : ℂ) by push_cast; ring, hreal c hc k (x - c)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel]
  obtain ⟨F, hF, hFQ, hFG⟩ := entire_of_charts (frames_cover ha₀) hY hd' hreal'
  refine ⟨F, hF, hFQ, fun k t B ht hB θ hθ => norm_le_of_charts (frames_cover ha₀) hFG ht
    (fun c hc z hz _ => hB c hc _ (sub_mem_rect_of_mem_chart hz)) hθ⟩

/-! ### Bookkeeping of the exponent -/

/-- **Step (v), bookkeeping**: `K e^{2μY₀(k)} a_k` with `log a_k = o(Y₀(k))` equals
`exp((2μ + ε_k)(Y₀(k) - 2))` with `ε_k → 0` (Qiu: `h^{-2} J^{o(1)} = e^{(2μ + o(1))Y}`). -/
theorem exists_rate_of_isLittleO {μ K : ℝ} (hK : 0 < K) {Y₀ : ℕ → ℝ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hY : Tendsto Y₀ atTop atTop)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      K * Real.exp (2 * μ * Y₀ k) * a k = Real.exp ((2 * μ + ε k) * (Y₀ k - 2)) := by
  set ε : ℕ → ℝ := fun k => (Real.log K + 4 * μ + Real.log (a k)) / (Y₀ k - 2)
  have hY2 : Tendsto (fun k => Y₀ k - 2) atTop atTop := tendsto_atTop_add_const_right _ _ hY
  have h1 : Tendsto (fun k => (Real.log K + 4 * μ) / (Y₀ k - 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hY2
  have hratio : Tendsto (fun k => Y₀ k / (Y₀ k - 2)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun k => 2 / (Y₀ k - 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hY2
    have h3 := h2.const_add 1
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hY2.eventually_gt_atTop 0] with k hk
    field_simp
    ring
  have h4 : Tendsto (fun k => Real.log (a k) / Y₀ k * (Y₀ k / (Y₀ k - 2))) atTop (𝓝 0) := by
    simpa using hlog.mul hratio
  have h5 : Tendsto (fun k => Real.log (a k) / (Y₀ k - 2)) atTop (𝓝 0) := by
    refine h4.congr' ?_
    filter_upwards [hY2.eventually_gt_atTop 0, hY.eventually_gt_atTop 0] with k hk hk'
    field_simp
  refine ⟨ε, ?_, ?_⟩
  · simpa [ε, add_div] using h1.add h5
  · filter_upwards [hY2.eventually_gt_atTop 0] with k hk
    have hk' : Y₀ k - 2 ≠ 0 := hk.ne'
    have : (2 * μ + ε k) * (Y₀ k - 2) = Real.log K + 2 * μ * Y₀ k + Real.log (a k) := by
      simp only [ε]; field_simp; ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_log hK, Real.exp_log (ha k)]

/-! ### Eq. `(one)` -/

/-- **Eq. `(one)`** (Qiu `sec:odd`): heights `Y₀(k) → ∞` with `Y₀ ≥ 2`, slab widths
`h_k = c_* e^{-μY₀(k)}`, powers `N_k ≥ K₀ e^{μY₀(k)}`, costs `M_k = C h_k^{-2} a_k` with
`log a_k = o(Y₀(k))` (`a_J = J^{o(1)}`, eq. `(polar)`), and for every frame `α ∈ (π/4)ℤ` and height
`k` the chart data `P α k` (`lem:cost` inputs, Fourier decay in the offset), with constants
uniform in `α` and `k`. If the pairing equals the moment on the real chart,
`∑_{p,q} 𝓑(W⁻_p(x), D_{p+q}W⁺_q(x)) = Q(α + x)` (the real-axis identity, step (iv)), then `Q`
extends to an entire `F` and `|F(θ)| ≤ exp((2μ + o(1))Y)` on `|Im θ| = Y = Y₀ - 2`. -/
theorem eq_one {Q : ℝ → ℂ} {μ a₀ K₀ : ℝ} (hμ : 0 < μ) (ha₀ : π / 8 < a₀)
    (ha₀μ : a₀ ≤ π / (2 * μ)) (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {cs C : ℝ} (hcs : 0 < cs) (hC : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) {Cm C₀ C₁ : ℝ} (hCm : 0 < Cm)
    (P : ℝ → ∀ k : ℕ, ChartPairing E μ a₀ K₀ (Y₀ k) (N k)
      (C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k) Cm C₀ C₁)
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀, (P α k).pairing x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μ + ε k) * (Y₀ k - 2)) := by
  set M : ℕ → ℝ := fun k => C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k
  have hM : ∀ k, 0 < M k := fun k => by simp only [M]; have := ha k; positivity
  have hYk : ∀ t : ℝ, ∃ k, t < Y₀ k - 1 := fun t =>
    ((tendsto_atTop_add_const_right _ (-1) hY₀).eventually_gt_atTop t).exists.imp
      fun k hk => by linarith
  obtain ⟨F, hF, hFQ, hFB⟩ := entire_of_rect_charts (Y := fun k => Y₀ k - 1) (Q := Q) ha₀ hYk
    (G := fun α k => (P α k).pairing)
    (fun α _ k => ((P α k).pairing_holo (hM k) hμ (by linarith [hY₀2 k]) ha₀μ (hN k) hK).1)
    hreal
  set S : ℝ := (∑' p, fourierWeight p) ^ 2
  have hS : 0 < S := by
    have : 0 < ∑' p, fourierWeight p :=
      summable_fourierWeight.tsum_pos fourierWeight_nonneg 0 (by unfold fourierWeight; positivity)
    positivity
  -- `K' > 0` even when `C₀ = C₁ = 0`, so that `log K'` is honest.
  set K' : ℝ := Cm * (Real.sqrt (C₀ ^ 2 + C₁ ^ 2) + 1) * S * C * cs ^ (-2 : ℤ)
  have hK' : 0 < K' := by simp only [K']; have := Real.sqrt_nonneg (C₀ ^ 2 + C₁ ^ 2); positivity
  obtain ⟨ε, hε, hεk⟩ := exists_rate_of_isLittleO (μ := μ) hK' ha hY₀ hlog
  refine ⟨F, hF, hFQ, ε, hε, ?_⟩
  filter_upwards [hεk] with k hk θ hθ
  have hbound := hFB k (t := Y₀ k - 2) (B := Cm * (M k * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) * S)
    (by simp) (fun α _ z hz =>
      ((P α k).pairing_holo (hM k) hμ (by linarith [hY₀2 k]) ha₀μ (hN k) hK).2 z hz) θ hθ
  refine hbound.trans ?_
  rw [← hk]
  have hexp : (Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) = Real.exp (2 * μ * Y₀ k) := by
    rw [zpow_neg, zpow_two, ← Real.exp_add, ← Real.exp_neg]; ring_nf
  have hMk : M k = C * cs ^ (-2 : ℤ) * Real.exp (2 * μ * Y₀ k) * a k := by
    simp only [M, mul_zpow, hexp]; ring
  have hak := ha k
  calc Cm * (M k * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) * S
      = (Cm * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * S * C * cs ^ (-2 : ℤ)) *
          (Real.exp (2 * μ * Y₀ k) * a k) := by rw [hMk]; ring
    _ ≤ K' * (Real.exp (2 * μ * Y₀ k) * a k) := by
        gcongr ?_ * _
        simp only [K']
        gcongr
        linarith
    _ = K' * Real.exp (2 * μ * Y₀ k) * a k := by ring

end StatMech.Ising.Scaling.OddOrder
