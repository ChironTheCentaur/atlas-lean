/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BlockInputs

/-!
# Eq. `(two)` on Qiu's Off-Centre Charts (Qiu, `sec:two`, rung K1)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:two`: "For each `θ` use a normal at angle `α ∈ (π/4)ℤ`, so that
`z = θ - α` satisfies `π/32 < Re z < a₀` (eq. `(chart)`). These overlapping intervals cover the
real line since their length exceeds `π/4`."

`BlockCost.eq_two_of_blocks` and `BlockInputs.eq_two_of_cost` take their block data, and in
particular the kernel hypotheses, on the centred rectangle `|Re z| < a₀`. That rectangle contains
`z = 0`, where Qiu's kernel `b_z(u) = g(log u - log sin z)/u` is singular. This file restates both
on Qiu's chart `b < Re z < a₀` (`b = π/32` in the paper), by a real shift of the chart centre
`c₀ = (b + a₀)/2`: the shifted rectangles `|Re z'| < (a₀ - b)/2` cover `ℝ` once `a₀ - b > π/4`,
and a real shift leaves `Im z` and so the contour `|Im θ| = Y₀ - 2` unchanged. The cost input
`lem:cost` stays on its centred rectangle (`[b, a₀] ⊆ [-a₀, a₀]`), so `4μ < 8` is untouched.

* `offRect b a₀ Y`: the chart `b < Re z < a₀`, `|Im z| < Y`.
* `BlockHyp.mono`, `BlockHyp.shift`: the block hypotheses restrict to subsets and move with a real
  shift of the angle; `blockFn_shift` (the shifted block is the block at `z + c₀`);
  `BlockHypW.mono`, `BlockHypW.shift` for the weighted form.
* `eq_two_of_blocks_offCentre`: `eq_two_of_blocks` with block data on `offRect b a₀ (Y₀ - 1)` and
  the real-axis identity on `b < x < a₀`; `eq_two_of_blocksW_offCentre` for `BlockHypW`.
* `blockHyp_of_cost_on`: `BlockInputs.blockHyp_of_cost` on any `U ⊆ rect a₀ (Y - 1)`
  (`BlockHypW` with the offset Fourier weight `fw`).
* `eq_two_of_cost_offCentre` (headline): `eq_two_of_cost` with the kernel hypotheses
  (`hKz`, `hKv`, `hKb`) and the real-axis identity only on Qiu's chart.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.OffCentreCharts

open Complex Set Filter Topology
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.EvenOrder
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.DyadicGaussianSum
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.BlockInputs
open scoped Real

/-! ### The chart -/

/-- Qiu's off-centre chart `b < Re z < a₀`, `|Im z| < Y` (eq. `(chart)` with `b = π/32`). -/
def offRect (b a₀ Y : ℝ) : Set ℂ := Ioo b a₀ ×ℂ Ioo (-Y) Y

theorem isOpen_offRect (b a₀ Y : ℝ) : IsOpen (offRect b a₀ Y) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

theorem offRect_subset_rect {b a₀ Y : ℝ} (hb : -a₀ ≤ b) : offRect b a₀ Y ⊆ rect a₀ Y := by
  intro z hz
  simp only [offRect, rect, mem_reProdIm, mem_Ioo] at hz ⊢
  exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩

/-- The centred rectangle of half-width `(a₀ - b)/2`, moved by `c₀ = (b + a₀)/2`, is the chart. -/
theorem add_mem_offRect {b a₀ Y : ℝ} {z : ℂ} (hz : z ∈ rect ((a₀ - b) / 2) Y) :
    z + (((b + a₀) / 2 : ℝ) : ℂ) ∈ offRect b a₀ Y := by
  simp only [offRect, rect, mem_reProdIm, mem_Ioo, add_re, add_im, ofReal_re, ofReal_im,
    add_zero] at hz ⊢
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

theorem ofReal_mem_offRect {b a₀ Y : ℝ} (hY : 0 < Y) {x : ℝ} (hx : x ∈ Ioo b a₀) :
    (x : ℂ) ∈ offRect b a₀ Y := by
  simp only [offRect, mem_reProdIm, mem_Ioo, ofReal_re, ofReal_im]
  exact ⟨hx, by linarith, hY⟩

/-! ### Restricting and shifting block data -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set ℂ} {B : E →L[ℂ] E →L[ℂ] ℂ} {a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
  {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {R c A Bc C₄ r s : ℝ} {l : ℕ}

/-- The block hypotheses restrict to a subset of the angle domain. -/
theorem _root_.StatMech.Ising.Scaling.BlockCost.BlockHyp.mono
    (H : BlockHyp U B a b K R c A Bc C₄ r s l) (hVU : V ⊆ U) :
    BlockHyp V B a b K R c A Bc C₄ r s l where
  hB := H.hB
  hR := H.hR
  hA := H.hA
  hBc := H.hBc
  hC := H.hC
  hc := H.hc
  hs := H.hs
  hr := H.hr
  hl := H.hl
  ha i p := (H.ha i p).mono hVU
  hb j q := (H.hb j q).mono hVU
  hKz n v hv := (H.hKz n v hv).mono hVU
  hKv n z hz := H.hKv n z (hVU hz)
  norm_a i p z hz := H.norm_a i p z (hVU hz)
  norm_b j q z hz := H.norm_b j q z (hVU hz)
  norm_K n z hz v hv := H.norm_K n z (hVU hz) v hv

theorem im_add_ofReal (z : ℂ) (c₀ : ℝ) : (z + (c₀ : ℂ)).im = z.im := by simp

/-- The block hypotheses move with a real shift `z ↦ z + c₀` of the angle (`Im z` is unchanged,
so eq. `(kbound)` keeps its shape). -/
theorem _root_.StatMech.Ising.Scaling.BlockCost.BlockHyp.shift
    (H : BlockHyp U B a b K R c A Bc C₄ r s l) (c₀ : ℝ) :
    BlockHyp ((fun z => z + (c₀ : ℂ)) ⁻¹' U) B (fun i p z => a i p (z + c₀))
      (fun j q z => b j q (z + c₀)) (fun n z v => K n (z + c₀) v) R c A Bc C₄ r s l where
  hB := H.hB
  hR := H.hR
  hA := H.hA
  hBc := H.hBc
  hC := H.hC
  hc := H.hc
  hs := H.hs
  hr := H.hr
  hl := H.hl
  ha i p := (H.ha i p).comp (differentiable_id.add_const _).differentiableOn fun _ hz => hz
  hb j q := (H.hb j q).comp (differentiable_id.add_const _).differentiableOn fun _ hz => hz
  hKz n v hv := (H.hKz n v hv).comp (differentiable_id.add_const _).differentiableOn
    fun _ hz => hz
  hKv n z hz := H.hKv n (z + c₀) hz
  norm_a i p z hz := H.norm_a i p (z + c₀) hz
  norm_b j q z hz := H.norm_b j q (z + c₀) hz
  norm_K n z hz v hv := by
    have h := H.norm_K n (z + c₀) hz v hv
    rwa [im_add_ofReal] at h

/-- The block of the shifted data is the block at the shifted angle. -/
theorem blockFn_shift (c₀ : ℝ) (z : ℂ) :
    blockFn B (fun i p z => a i p (z + c₀)) (fun j q z => b j q (z + c₀))
      (fun n z v => K n (z + c₀) v) R z = blockFn B a b K R (z + c₀) := rfl

variable {w : (Fin 2 → ℤ) → ℝ}

/-- `BlockHyp.mono` for the weighted block hypotheses. -/
theorem _root_.StatMech.Ising.Scaling.BlockCost.BlockHypW.mono
    (H : BlockHypW U B a b K R c A Bc C₄ w l) (hVU : V ⊆ U) :
    BlockHypW V B a b K R c A Bc C₄ w l where
  hB := H.hB
  hR := H.hR
  hA := H.hA
  hBc := H.hBc
  hC := H.hC
  hc := H.hc
  hw0 := H.hw0
  hw := H.hw
  hl := H.hl
  ha i p := (H.ha i p).mono hVU
  hb j q := (H.hb j q).mono hVU
  hKz n v hv := (H.hKz n v hv).mono hVU
  hKv n z hz := H.hKv n z (hVU hz)
  norm_a i p z hz := H.norm_a i p z (hVU hz)
  norm_b j q z hz := H.norm_b j q z (hVU hz)
  norm_K n z hz v hv := H.norm_K n z (hVU hz) v hv

/-- `BlockHyp.shift` for the weighted block hypotheses. -/
theorem _root_.StatMech.Ising.Scaling.BlockCost.BlockHypW.shift
    (H : BlockHypW U B a b K R c A Bc C₄ w l) (c₀ : ℝ) :
    BlockHypW ((fun z => z + (c₀ : ℂ)) ⁻¹' U) B (fun i p z => a i p (z + c₀))
      (fun j q z => b j q (z + c₀)) (fun n z v => K n (z + c₀) v) R c A Bc C₄ w l where
  hB := H.hB
  hR := H.hR
  hA := H.hA
  hBc := H.hBc
  hC := H.hC
  hc := H.hc
  hw0 := H.hw0
  hw := H.hw
  hl := H.hl
  ha i p := (H.ha i p).comp (differentiable_id.add_const _).differentiableOn fun _ hz => hz
  hb j q := (H.hb j q).comp (differentiable_id.add_const _).differentiableOn fun _ hz => hz
  hKz n v hv := (H.hKz n v hv).comp (differentiable_id.add_const _).differentiableOn
    fun _ hz => hz
  hKv n z hz := H.hKv n (z + c₀) hz
  norm_a i p z hz := H.norm_a i p (z + c₀) hz
  norm_b j q z hz := H.norm_b j q (z + c₀) hz
  norm_K n z hz v hv := by
    have h := H.norm_K n (z + c₀) hz v hv
    rwa [im_add_ofReal] at h

end Shift

/-! ### Eq. `(two)` from block data on the off-centre chart -/

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Eq. `(two)` from block data on Qiu's chart** (eq. `(chart)`): the hypotheses of
`eq_two_of_blocks` with the block data on `b < Re z < a₀`, `|Im z| < Y₀(k) - 1`, and the
real-axis identity on `b < x < a₀`, where `a₀ - b > π/4`. -/
theorem eq_two_of_blocks_offCentre {Q : ℝ → ℂ} {μ b a₀ cs c K C₄ r s : ℝ} {l : ℕ} (hμ : 1 ≤ μ)
    (hba : π / 4 < a₀ - b) (hcs : 0 < cs) (hc : 0 < c) (hK : 0 < K) (hC₄ : 0 < C₄)
    (hr : s + 2 < r) (hl : 2 * s + 4 < l)
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (Bf : ℝ → ℕ → ℤ → E →L[ℂ] E →L[ℂ] ℂ) (af bf : ℝ → ℕ → ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (Kf : ℝ → ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (A Bc : ℝ → ℕ → ℤ → ℝ)
    (H : ∀ α k j, BlockHyp (offRect b a₀ (Y₀ k - 1)) (Bf α k j) (af α k j) (bf α k j) (Kf α k j)
      ((2 : ℝ) ^ j) c (A α k j) (Bc α k j) C₄ r s l)
    (hAB : ∀ α k j, A α k j * Bc α k j ≤
      K * a k * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4)
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      ∑' j : ℤ, blockFn (Bf α k j) (af α k j) (bf α k j) (Kf α k j) ((2 : ℝ) ^ j) x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  set c₀ : ℝ := (b + a₀) / 2 with hc₀
  have ha' : π / 8 < (a₀ - b) / 2 := by linarith
  obtain ⟨F, hF, hFQ, ε, hε, hbd⟩ := eq_two_of_blocks (Q := fun θ => Q (θ + c₀))
    (a₀ := (a₀ - b) / 2) hμ ha' hcs hc hK hC₄ hr hl hY₀2 hY₀ ha hlog Bf
    (fun α k j i p z => af α k j i p (z + c₀)) (fun α k j i p z => bf α k j i p (z + c₀))
    (fun α k j n z v => Kf α k j n (z + c₀) v) A Bc
    (fun α k j => ((H α k j).shift c₀).mono fun _ hz => add_mem_offRect hz) hAB
    (fun α hα k x hx => by
      have hx' : x + c₀ ∈ Ioo b a₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h := hreal α hα k (x + c₀) hx'
      rw [ofReal_add] at h
      rw [← add_assoc] at h
      exact h)
  refine ⟨fun θ => F (θ - c₀), hF.comp (differentiable_id.sub_const _), fun x => ?_, ε, hε, ?_⟩
  · change F ((x : ℂ) - c₀) = Q x
    rw [← ofReal_sub, hFQ, sub_add_cancel]
  · filter_upwards [hbd] with k hk θ hθ
    refine hk (θ - c₀) ?_
    simpa using hθ

/-- **Eq. `(two)` from weighted block data on Qiu's chart**: `eq_two_of_blocks_offCentre`
with `BlockHypW` (`s = 0`, summable outer weight `w`); the hypotheses of
`eq_two_of_blocksW` with the block data on `b < Re z < a₀`, `|Im z| < Y₀(k) - 1`, and the
real-axis identity on `b < x < a₀`, where `a₀ - b > π/4`. -/
theorem eq_two_of_blocksW_offCentre {Q : ℝ → ℂ} {μ b a₀ cs c K C₄ : ℝ} {w : (Fin 2 → ℤ) → ℝ}
    {l : ℕ} (hμ : 1 ≤ μ) (hba : π / 4 < a₀ - b) (hcs : 0 < cs) (hc : 0 < c) (hK : 0 < K)
    (hC₄ : 0 < C₄) (hw0 : ∀ m, 0 ≤ w m) (hw : Summable w) (hw1 : 0 < w 0) (hl : 4 < l)
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (Bf : ℝ → ℕ → ℤ → E →L[ℂ] E →L[ℂ] ℂ) (af bf : ℝ → ℕ → ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (Kf : ℝ → ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (A Bc : ℝ → ℕ → ℤ → ℝ)
    (H : ∀ α k j, BlockHypW (offRect b a₀ (Y₀ k - 1)) (Bf α k j) (af α k j) (bf α k j) (Kf α k j)
      ((2 : ℝ) ^ j) c (A α k j) (Bc α k j) C₄ w l)
    (hAB : ∀ α k j, A α k j * Bc α k j ≤
      K * a k * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4)
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      ∑' j : ℤ, blockFn (Bf α k j) (af α k j) (bf α k j) (Kf α k j) ((2 : ℝ) ^ j) x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  set c₀ : ℝ := (b + a₀) / 2 with hc₀
  have ha' : π / 8 < (a₀ - b) / 2 := by linarith
  obtain ⟨F, hF, hFQ, ε, hε, hbd⟩ := eq_two_of_blocksW (Q := fun θ => Q (θ + c₀))
    (a₀ := (a₀ - b) / 2) hμ ha' hcs hc hK hC₄ hw0 hw hw1 hl hY₀2 hY₀ ha hlog Bf
    (fun α k j i p z => af α k j i p (z + c₀)) (fun α k j i p z => bf α k j i p (z + c₀))
    (fun α k j n z v => Kf α k j n (z + c₀) v) A Bc
    (fun α k j => ((H α k j).shift c₀).mono fun _ hz => add_mem_offRect hz) hAB
    (fun α hα k x hx => by
      have hx' : x + c₀ ∈ Ioo b a₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h := hreal α hα k (x + c₀) hx'
      rw [ofReal_add] at h
      rw [← add_assoc] at h
      exact h)
  refine ⟨fun θ => F (θ - c₀), hF.comp (differentiable_id.sub_const _), fun x => ?_, ε, hε, ?_⟩
  · change F ((x : ℂ) - c₀) = Q x
    rw [← ofReal_sub, hFQ, sub_add_cancel]
  · filter_upwards [hbd] with k hk θ hθ
    refine hk (θ - c₀) ?_
    simpa using hθ

end Blocks

/-! ### Eq. `(two)` from `lem:cost` on the off-centre chart -/

section Cost

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **`BlockInputs.blockHyp_of_cost` on a sub-domain**: the edge inputs of `lem:cost` on the
centred rectangle `rect a₀ (Y - 1)`, the kernel hypotheses only on `U ⊆ rect a₀ (Y - 1)`. -/
theorem blockHyp_of_cost_on {U : Set ℂ} {B : H →L[ℂ] H →L[ℂ] ℂ} (hB : ‖B‖ ≤ 1)
    {Dm Dp : ℤ × ℤ → H →L[ℂ] H} {Wm Wp : ℤ × ℤ → ℂ → H}
    {K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H} {μ Y a₀ K₀ M C₀ C₁ R c C₄ : ℝ} {N l : ℕ}
    (hU : U ⊆ rect a₀ (Y - 1))
    (hM : 0 < M) (hμ : 0 < μ) (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ))
    (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    (hWm : CoeffDecay Wm (π / (2 * μ)) Y C₀) (hWp : CoeffDecay Wp (π / (2 * μ)) Y C₀)
    (hcm : CostRealInputW Dm Wm (π / (2 * μ)) N M C₁)
    (hcp : CostRealInputW Dp Wp (π / (2 * μ)) N M C₁)
    (hR : 0 < R) (hc : 0 ≤ c) (hC₄ : 0 ≤ C₄) (hl : 4 < l)
    (hKz : ∀ n, ∀ v ∈ Icc (R / 4) (3 * R), DifferentiableOn ℂ (fun z => K n z v) U)
    (hKv : ∀ n, ∀ z ∈ U, ContinuousOn (K n z) (Icc (R / 4) (3 * R)))
    (hKb : ∀ n, ∀ z ∈ U, ∀ v ∈ Icc (R / 4) (3 * R), ‖K n z v‖ ≤
      C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) :
    BlockHypW U B (edge Dm Wm) (edge Dp Wp) K R c
      (M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) (M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) C₄ fw l where
  hB := hB
  hR := hR
  hA := mul_nonneg hM.le (Real.sqrt_nonneg _)
  hBc := mul_nonneg hM.le (Real.sqrt_nonneg _)
  hC := hC₄
  hc := hc
  hw0 := fw_nonneg
  hw := summable_fw
  hl := hl
  ha i p := (edge_holo ha₀ hWm i p).mono hU
  hb j q := (edge_holo ha₀ hWp j q).mono hU
  hKz := hKz
  hKv n z hz _ := (hKv n z hz).clm_apply continuousOn_const
  norm_a i p _ hz := norm_edge_le hM hμ hY ha₀ hNK hK hWm hcm i p (hU hz)
  norm_b j q _ hz := norm_edge_le hM hμ hY ha₀ hNK hK hWp hcp j q (hU hz)
  norm_K := hKb

/-- **Eq. `(two)` from `lem:cost` on Qiu's chart** (Qiu `sec:two`, eq. `(chart)`): the hypotheses
of `BlockInputs.eq_two_of_cost`, except that the kernel hypotheses `hKz`, `hKv`, `hKb` and the
real-axis identity are asked only on `b < Re z < a₀` (Qiu: `b = π/32`, `a₀ = π/3`), where
`-a₀ ≤ b` and `a₀ - b > π/4`. The edge inputs of `lem:cost` stay on the centred rectangle. -/
theorem eq_two_of_cost_offCentre {Q : ℝ → ℂ} {μ b a₀ cs c C C₀ C₁ K₀ C₄ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b) (ha₀' : a₀ ≤ π / (2 * μ))
    (hcs : 0 < cs) (hc : 0 < c) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1)
    (Dm Dp : ℝ → ℕ → ℤ → ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → H)
    (K : ℝ → ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hcm : ∀ α k j, CostRealInputW (Dm α k j) (Wm α k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    (hcp : ∀ α k j, CostRealInputW (Dp α k j) (Wp α k j) (π / (2 * μ)) (N k)
      (costM C cs μ (Y₀ k) (a k) j) C₁)
    (hKz : ∀ α k j n, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      DifferentiableOn ℂ (fun z => K α k j n z v) (offRect b a₀ (Y₀ k - 1)))
    (hKv : ∀ α k j n, ∀ z ∈ offRect b a₀ (Y₀ k - 1),
      ContinuousOn (K α k j n z) (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)))
    (hKb : ∀ α k j n, ∀ z ∈ offRect b a₀ (Y₀ k - 1),
      ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      ‖K α k j n z v‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (((2 : ℝ) ^ j)⁻¹ * Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      ∑' j : ℤ, blockFn (B α) (edge (Dm α k j) (Wm α k j)) (edge (Dp α k j) (Wp α k j))
        (K α k j) ((2 : ℝ) ^ j) x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hμ0 : 0 < μ := by linarith
  have hS : 0 ≤ C₀ ^ 2 + C₁ ^ 2 := by positivity
  have hlog2 : Tendsto (fun k => Real.log (a k ^ 2) / Y₀ k) atTop (𝓝 0) := by
    have h := hlog.const_mul 2
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rw [Real.log_pow]; push_cast; ring
  refine eq_two_of_blocksW_offCentre (K := C ^ 2 * (C₀ ^ 2 + C₁ ^ 2)) (a := fun k => a k ^ 2)
    (w := fw) (C₄ := C₄) (l := l) hμ hba hcs hc (by positivity) hC₄ fw_nonneg summable_fw
    (by rw [fw_zero]; norm_num) hl hY₀2 hY₀ (fun k => pow_pos (ha k) 2) hlog2 (fun α _ _ => B α)
    (fun α k j => edge (Dm α k j) (Wm α k j)) (fun α k j => edge (Dp α k j) (Wp α k j)) K
    (fun α k j => costM C cs μ (Y₀ k) (a k) j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2))
    (fun α k j => costM C cs μ (Y₀ k) (a k) j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2))
    (fun α k j => blockHyp_of_cost_on (hB α) (offRect_subset_rect hb)
      (costM_pos hC hcs (ha k) j) hμ0
      (by linarith [hY₀2 k]) ha₀' (hNK k) hK (hWm α k j) (hWp α k j) (hcm α k j) (hcp α k j)
      (zpow_pos two_pos j) hc.le hC₄.le hl (hKz α k j) (hKv α k j) (hKb α k j))
    (fun α k j => le_of_eq ?_) hreal
  have hsq : Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) = C₀ ^ 2 + C₁ ^ 2 :=
    Real.mul_self_sqrt hS
  unfold costM
  calc C * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 2 * a k * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) *
        (C * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 2 * a k * Real.sqrt (C₀ ^ 2 + C₁ ^ 2))
      = C ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 * a k ^ 2 *
        (Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) := by ring
    _ = _ := by rw [hsq]; ring

/-- **Qiu's numbers** (`a₀ = π/3`, `b = π/32`): `-a₀ ≤ b` and `a₀ - b = 29π/96 > π/4`. -/
theorem qiu_chart_numbers : -(π / 3) ≤ π / 32 ∧ π / 4 < π / 3 - π / 32 := by
  constructor <;> linarith [Real.pi_pos]

end Cost

end StatMech.Ising.Scaling.OffCentreCharts
