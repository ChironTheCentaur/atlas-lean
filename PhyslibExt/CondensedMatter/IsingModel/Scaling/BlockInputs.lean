/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BlockCost
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrderVectors

/-!
# The Edge Bounds of `sec:two` from `lem:cost` (Qiu, piece 2d-6g)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:two`: "Take the decay orders in `(cost)` and `(kbound)` greater than two
and four, respectively. On `|Im z| < Y₀ - 1`, summing absolute values and integrating over `v`
costs at most `C h^{-4} J^{o(1)} e^{-c(log R - Y)²}` per block."

The block of `BlockCost` pairs the edge vectors `a_{ip} = D(B_{-,i+p})^T W⁻_i` and
`b_{jq} = D(B_{+,j+q}) W⁺_j`. Lemma `lem:cost`, eq. `(cost)`, bounds each of them by
`C w_i h^{-2} J^{o(1)}`, uniformly in the block index `n = i + p` (so `s = 0`). This file proves
the hypotheses `norm_a`, `norm_b` of `BlockCost.BlockHypW` and the product bound
`A B ≤ K a_k h^{-4}` of `BlockCost.eq_two_of_blocksW` from the inputs already used for eq. `(one)`:
* `CoeffDecay` (= `OddOrder.OffsetFourierDecay`, input (ii), proved in 2d-5D): the offset Fourier
  coefficients are holomorphic on `|Re z| < π/(2μ)`, `|Im z| < Y₀`, continuous on the closure, and
  `‖W_i(z)‖ ≤ C₀ fourierWeight i` there;
* `CostRealInputW` (the real-axis input of `lem:cost`, eq. `(polar)` through `lem:slab`, with the
  same weight) at cost `M = C h^{-2} a_k`; `costRealInputW_of_costRealInput` gets it from the
  `(1+|q|₁)^{-4}` form `OddOrder.CostRealInput`.

The weight `fourierWeight i = ((1+|i₁|)(1+|i₂|))^{-2}` does not decay like `(1+|i|₁)^{-r}` for any
`r > 2`, so the `(r, s)` form `BlockHyp` does not apply; with `s = 0` only summability of the outer
weight is used (`KernelSum.fourSum_le_of_weights`).

Main results:
* `norm_slab_coeff_le`: `‖D_n W_q(z)‖ ≤ M √(C₀² + C₁²) fourierWeight q` on `|Re z| < a₀`,
  `|Im z| < Y₀ - 1` (`SlabCost.norm_apply_le_cost`, uniform in `n`).
* `edge`, `edge_holo`, `norm_edge_le`: the edge vectors in the index form of `BlockCost`, with
  outer weight `fw = fourierWeight ∘ toPair` (`summable_fw`).
* `blockHyp_of_cost`: `BlockHypW` from the two edge inputs and eq. `(kbound)`, with
  `A = B = M √(C₀² + C₁²)`, so `A B = M² (C₀² + C₁²)`.
* `eq_two_of_cost` (headline): eq. `(two)` with the cost field and the product bound discharged:
  `M = C h^{-2} a_k` with `h` from eq. `(heven)` and `log a_k = o(Y₀)` gives
  `A B = C² (C₀² + C₁²) a_k² h^{-4}`, and `log a_k² = o(Y₀)` too. What stays a hypothesis is
  eq. `(kbound)` for the kernel (proved for Qiu's kernel by `KernelDerivative.kbound_qiu`), the
  two edge inputs, and the real-axis identity `hreal`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.BlockInputs

open Complex Set Filter Topology
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.EvenOrder
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.DyadicGaussianSum
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.AngleCharts
open scoped Real

/-! ### `ℤ²` in the two index forms -/

/-- `ℤ²` as `Fin 2 → ℤ` (the form of `KernelSum`) to `ℤ × ℤ` (the form of `OddOrder`). -/
def toPair (m : Fin 2 → ℤ) : ℤ × ℤ := (m 0, m 1)

theorem toPair_add (m n : Fin 2 → ℤ) : toPair (m + n) = toPair m + toPair n := rfl

theorem wN_eq (m : Fin 2 → ℤ) :
    wN m = 1 + (|((toPair m).1 : ℝ)| + |((toPair m).2 : ℝ)|) := by
  simp [wN, toPair, Fin.sum_univ_two]

theorem inv_pow_four_eq (m : Fin 2 → ℤ) :
    ((1 + (|((toPair m).1 : ℝ)| + |((toPair m).2 : ℝ)|)) ^ 4)⁻¹ = wN m ^ (-(4 : ℝ)) := by
  rw [← wN_eq, Real.rpow_neg (wN_pos m).le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-! ### One edge vector -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Decay of the offset coefficients** (the shape of `OddOrder.OffsetFourierDecay`): every
coefficient is holomorphic on `|Re z| < a`, `|Im z| < Y`, continuous on the closure, and
`‖W_i(z)‖ ≤ C fourierWeight i = C ((1 + |i₁|)(1 + |i₂|))^{-2}` there. (Until R6b11 this asked for
`C (1 + |i|₁)^{-4}`, which 2d-5D does not give; with `s = 0` the four-index sum needs only a
summable weight, `BlockCost.BlockHypW`.) -/
def CoeffDecay (Wc : ℤ × ℤ → ℂ → H) (a Y C : ℝ) : Prop :=
  ∀ i : ℤ × ℤ, DiffContOnCl ℂ (Wc i) (rect a Y) ∧
    ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ Y → ‖Wc i z‖ ≤ C * fourierWeight i

omit [CompleteSpace H] in
/-- Input (ii) of eq. `(one)` (2d-5D) is `CoeffDecay` of the offset coefficients. -/
theorem coeffDecay_of_offsetFourierDecay {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → H} {a Y C : ℝ}
    (h : OffsetFourierDecay χ W a Y C) : CoeffDecay (offsetCoeff χ W) a Y C := h

/-- **The real-axis input of `lem:cost` with the offset Fourier weight**:
`‖|D_n|^N W_q(x)‖ ≤ C₁ fourierWeight q M^N` for every block `n` and `|x| ≤ a`
(`TruncatedLawCost.WeightedCost` with `w = fourierWeight`). -/
def CostRealInputW (D : ℤ × ℤ → H →L[ℂ] H) (Wc : ℤ × ℤ → ℂ → H) (a : ℝ) (N : ℕ) (M C₁ : ℝ) :
    Prop :=
  ∀ n q, ∀ x : ℝ, |x| ≤ a →
    ‖((slabAbs (D n)) ^ N : H →L[ℂ] H) (Wc q x)‖ ≤ C₁ * fourierWeight q * M ^ N

/-- The `(1 + |q|₁)^{-4}` real-axis input implies the `fourierWeight` one. -/
theorem costRealInputW_of_costRealInput {D : ℤ × ℤ → H →L[ℂ] H} {Wc : ℤ × ℤ → ℂ → H} {a : ℝ}
    {N : ℕ} {M C₁ : ℝ} (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (h : CostRealInput D Wc a N M C₁) :
    CostRealInputW D Wc a N M C₁ := fun n q x hx =>
  (h n q x hx).trans (by gcongr; exact inv_pow_four_le_fourierWeight q)

/-- The outer weight of eq. `(two)`: `fourierWeight` in the index form of `KernelSum`. -/
noncomputable def fw (m : Fin 2 → ℤ) : ℝ := fourierWeight (toPair m)

theorem fw_nonneg (m : Fin 2 → ℤ) : 0 ≤ fw m := fourierWeight_nonneg _

theorem fw_zero : fw 0 = 1 := by simp [fw, toPair, fourierWeight]

theorem summable_fw : Summable fw := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := toPair, invFun := fun p => ![p.1, p.2]
      left_inv := fun m => by funext k; fin_cases k <;> rfl
      right_inv := fun p => rfl }
  exact (e.summable_iff (f := fourierWeight)).mpr summable_fourierWeight

/-- **`lem:cost` on one coefficient** (eq. `(cost)`): `‖D_n W_q(z)‖ ≤ M √(C₀² + C₁²) w_q`,
`w_q = fourierWeight q`,
on `|Re z| < a₀`, `|Im z| < Y - 1`, uniformly in the block index `n`. -/
theorem norm_slab_coeff_le {D : ℤ × ℤ → H →L[ℂ] H} {Wc : ℤ × ℤ → ℂ → H}
    {μ Y a₀ K₀ M C₀ C₁ : ℝ} {N : ℕ} (hM : 0 < M) (hμ : 0 < μ) (hY : 0 < Y)
    (ha₀ : a₀ ≤ π / (2 * μ)) (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    (hW : CoeffDecay Wc (π / (2 * μ)) Y C₀) (hcost : CostRealInputW D Wc (π / (2 * μ)) N M C₁)
    (n q : ℤ × ℤ) {z : ℂ} (hz : z ∈ rect a₀ (Y - 1)) :
    ‖D n (Wc q z)‖ ≤ M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * fourierWeight q := by
  set w : ℝ := fourierWeight q with hw_def
  have hw : 0 ≤ w := fourierWeight_nonneg q
  obtain ⟨hre, him⟩ := ChartPairing.abs_le_of_mem_rect hz
  rw [← norm_sqrt_apply]
  have h := norm_apply_le_cost (isSelfAdjoint_sqrt (D n)) hM hμ hY ha₀ hNK hK (hW q).1
    (C₀ := C₀ * w) (C₁ := C₁ * w) (fun z h1 h2 => ((hW q).2 z h1 h2).trans_eq (by ring))
    (fun x hx => (hcost n q x hx).trans_eq (by ring)) hre him
  refine h.trans_eq ?_
  rw [show (C₀ * w) ^ 2 + (C₁ * w) ^ 2 = w ^ 2 * (C₀ ^ 2 + C₁ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw]
  ring

/-- **The edge vector** `a_{ip}(z) = D_{i+p} W_i(z)` (eq. `(contraction)`: `D(B_{-,i+p})^T W⁻_i`
on the left, `D(B_{+,j+q}) W⁺_j` on the right), in the index form of `BlockCost`. -/
noncomputable def edge (D : ℤ × ℤ → H →L[ℂ] H) (Wc : ℤ × ℤ → ℂ → H) (i p : Fin 2 → ℤ)
    (z : ℂ) : H :=
  D (toPair (i + p)) (Wc (toPair i) z)

omit [CompleteSpace H] in
theorem edge_holo {D : ℤ × ℤ → H →L[ℂ] H} {Wc : ℤ × ℤ → ℂ → H} {μ Y a₀ C₀ : ℝ}
    (ha₀ : a₀ ≤ π / (2 * μ)) (hW : CoeffDecay Wc (π / (2 * μ)) Y C₀) (i p : Fin 2 → ℤ) :
    DifferentiableOn ℂ (edge D Wc i p) (rect a₀ (Y - 1)) :=
  (D _).differentiable.comp_differentiableOn
    ((hW (toPair i)).1.differentiableOn.mono (ChartPairing.rect_subset ha₀))

/-- **The edge bound** in the shape of `BlockHypW.norm_a` with `w = fw`. -/
theorem norm_edge_le {D : ℤ × ℤ → H →L[ℂ] H} {Wc : ℤ × ℤ → ℂ → H}
    {μ Y a₀ K₀ M C₀ C₁ : ℝ} {N : ℕ} (hM : 0 < M) (hμ : 0 < μ) (hY : 0 < Y)
    (ha₀ : a₀ ≤ π / (2 * μ)) (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    (hW : CoeffDecay Wc (π / (2 * μ)) Y C₀) (hcost : CostRealInputW D Wc (π / (2 * μ)) N M C₁)
    (i p : Fin 2 → ℤ) {z : ℂ} (hz : z ∈ rect a₀ (Y - 1)) :
    ‖edge D Wc i p z‖ ≤ M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) * fw i :=
  norm_slab_coeff_le hM hμ hY ha₀ hNK hK hW hcost _ _ hz

/-! ### `BlockHyp` from `lem:cost` -/

/-- **The block hypotheses from `lem:cost`** (Qiu `sec:two`): edge vectors built from offset
coefficients with `CoeffDecay` and the real-axis input of `lem:cost` (both sides at cost `M`),
together with eq. `(kbound)` for the kernel, satisfy `BlockHyp` on `|Re z| < a₀`, `|Im z| < Y - 1`
with `A = B = M √(C₀² + C₁²)` and outer weight `fw` (`BlockHypW`). -/
theorem blockHyp_of_cost {B : H →L[ℂ] H →L[ℂ] ℂ} (hB : ‖B‖ ≤ 1)
    {Dm Dp : ℤ × ℤ → H →L[ℂ] H} {Wm Wp : ℤ × ℤ → ℂ → H}
    {K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H} {μ Y a₀ K₀ M C₀ C₁ R c C₄ : ℝ} {N l : ℕ}
    (hM : 0 < M) (hμ : 0 < μ) (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ))
    (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    (hWm : CoeffDecay Wm (π / (2 * μ)) Y C₀) (hWp : CoeffDecay Wp (π / (2 * μ)) Y C₀)
    (hcm : CostRealInputW Dm Wm (π / (2 * μ)) N M C₁)
    (hcp : CostRealInputW Dp Wp (π / (2 * μ)) N M C₁)
    (hR : 0 < R) (hc : 0 ≤ c) (hC₄ : 0 ≤ C₄) (hl : 4 < l)
    (hKz : ∀ n, ∀ v ∈ Icc (R / 4) (3 * R), DifferentiableOn ℂ (fun z => K n z v) (rect a₀ (Y - 1)))
    (hKv : ∀ n, ∀ z ∈ rect a₀ (Y - 1), ContinuousOn (K n z) (Icc (R / 4) (3 * R)))
    (hKb : ∀ n, ∀ z ∈ rect a₀ (Y - 1), ∀ v ∈ Icc (R / 4) (3 * R), ‖K n z v‖ ≤
      C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) :
    BlockHypW (rect a₀ (Y - 1)) B (edge Dm Wm) (edge Dp Wp) K R c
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
  ha i p := edge_holo ha₀ hWm i p
  hb j q := edge_holo ha₀ hWp j q
  hKz := hKz
  hKv n z hz _ := (hKv n z hz).clm_apply continuousOn_const
  norm_a i p _ hz := norm_edge_le hM hμ hY ha₀ hNK hK hWm hcm i p hz
  norm_b j q _ hz := norm_edge_le hM hμ hY ha₀ hNK hK hWp hcp j q hz
  norm_K := hKb

/-! ### Eq. `(two)` from `lem:cost` -/

/-- The cost `M = C h^{-2} a` of `lem:cost` at height `Y₀` and dyadic scale `R = 2^j`, with `h`
from eq. `(heven)`. -/
noncomputable def costM (C cs μ Y₀ a : ℝ) (j : ℤ) : ℝ :=
  C * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 2 * a

theorem costM_pos {C cs μ Y₀ a : ℝ} (hC : 0 < C) (hcs : 0 < cs) (ha : 0 < a) (j : ℤ) :
    0 < costM C cs μ Y₀ a j := by
  have := hEven_pos (μ := μ) (Y := Y₀ - 2) hcs (zpow_pos (two_pos (α := ℝ)) j)
  unfold costM
  positivity

/-- **Eq. `(two)` from `lem:cost`** (Qiu `sec:two`): heights `Y₀(k) → ∞`, `μ ≥ 1`,
`π/8 < a₀ ≤ π/(2μ)`, moment exponents `N_k ≥ K₀ e^{μ Y₀(k)}` (eq. `(heights)`). For every frame
`α`, height `k` and dyadic scale `R = 2^j`: offset coefficients `W^∓` with `CoeffDecay`
(constant `C₀` uniform), slab actions `D^∓` with the real-axis input of `lem:cost` at cost
`M = C h^{-2} a_k` (`h` from eq. `(heven)`, `log a_k = o(Y₀(k))`), and a kernel with
eq. `(kbound)` (constants `C₄, c, l > 4` uniform). If the dyadic sum of the blocks equals
`Q_g(α + x)` on the real chart, then `Q_g` is the restriction of an entire `F` with
`|F(θ)| ≤ exp((4μ + o(1))Y)` on `|Im θ| = Y = Y₀ - 2`. -/
theorem eq_two_of_cost {Q : ℝ → ℂ} {μ a₀ cs c C C₀ C₁ K₀ C₄ : ℝ} {l : ℕ} (hμ : 1 ≤ μ)
    (ha₀ : π / 8 < a₀) (ha₀' : a₀ ≤ π / (2 * μ)) (hcs : 0 < cs) (hc : 0 < c) (hC : 0 < C)
    (hC₀ : 0 < C₀) (hC₄ : 0 < C₄) (hl : 4 < l)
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
      DifferentiableOn ℂ (fun z => K α k j n z v) (rect a₀ (Y₀ k - 1)))
    (hKv : ∀ α k j n, ∀ z ∈ rect a₀ (Y₀ k - 1),
      ContinuousOn (K α k j n z) (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)))
    (hKb : ∀ α k j n, ∀ z ∈ rect a₀ (Y₀ k - 1), ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      ‖K α k j n z v‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (((2 : ℝ) ^ j)⁻¹ * Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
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
  refine eq_two_of_blocksW (K := C ^ 2 * (C₀ ^ 2 + C₁ ^ 2)) (a := fun k => a k ^ 2)
    (w := fw) (C₄ := C₄) (l := l) hμ ha₀ hcs hc (by positivity) hC₄ fw_nonneg summable_fw
    (by rw [fw_zero]; norm_num) hl hY₀2 hY₀ (fun k => pow_pos (ha k) 2) hlog2 (fun α _ _ => B α)
    (fun α k j => edge (Dm α k j) (Wm α k j)) (fun α k j => edge (Dp α k j) (Wp α k j)) K
    (fun α k j => costM C cs μ (Y₀ k) (a k) j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2))
    (fun α k j => costM C cs μ (Y₀ k) (a k) j * Real.sqrt (C₀ ^ 2 + C₁ ^ 2))
    (fun α k j => blockHyp_of_cost (hB α) (costM_pos hC hcs (ha k) j) hμ0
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

end StatMech.Ising.Scaling.BlockInputs
