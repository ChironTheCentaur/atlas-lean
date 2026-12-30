/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawReal

/-!
# Eq. `(two)` with an `L⁴` constant that depends on the dyadic scale

`TruncatedEvenLawPolar.eq_two_of_lawPolar_qiu` (#1146) and
`TruncatedEvenLawReal.eq_two_of_lawPolar_sepTwo` (#1192) ask for `‖B_n‖₄ ≤ K₄ α k` uniformly in
the dyadic scale `j`. Qiu's blocks carry `h⁻²` with `h = hEven … 2^j ∝ 2^j → 0` as `j → -∞`, so
that input is probably false for them. This file gives the same chain with `K₄ α k j`.

The truncation gain factors: `tailGain K N L = K^{1/(2N)} · tailGain 1 N L` (`tailGain_eq_mul`),
so the difference cost of the truncations is `costM · ρ_j · γ_L` with `γ_L → 0` independent of `j`
and `ρ_j = K₄,j^{1/(2N)}`. The Cauchy bound of T2 then needs
`∑_j ρ_j h_j⁻⁴ e^{-(c/2)(log 2^j)²} < ∞`
in place of `∑_j h_j⁻⁴ e^{-(c/2)(log 2^j)²}`. It holds as soon as `K₄,j ≤ A h_j^{-p}` for some
`p` (`summable_weight`): both `h⁻⁴` and `h^{-(p+4)}` grow at most exponentially in `|j|` and the
Gaussian in `j` kills them, at `j → -∞` (`h ∝ 2^j`) and at `j → +∞` (`h` constant).

The old theorems are untouched; the new ones end in `J`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TruncatedEvenLawJ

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
open scoped Real

/-! ### The weighted dyadic sum -/

/-- `EvenOrder.summable_hEven_gauss` at any power `n` of `h⁻¹`. -/
theorem summable_hEven_gauss_pow (n : ℕ) {cs μ Y c : ℝ} (hcs : 0 < cs) (hμ : 1 ≤ μ)
    (hY : 0 ≤ Y) (hc : 0 < c) :
    Summable (fun j : ℤ => (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ n *
      Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) := by
  set K : ℝ := (hEvenConst cs μ * Real.exp (μ * Y) * Real.exp Y) ^ n
  have hs := ((dyadicSum_le n hc 0).1).mul_left K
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
    have h4 := pow_le_pow_left₀ (inv_nonneg.mpr (hEven_pos (μ := μ) (Y := Y) hcs hR).le) h3 n
    rw [mul_pow] at h4
    rw [sub_zero]
    calc (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ n * Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)
        ≤ K * (1 + Real.exp (0 - Real.log ((2 : ℝ) ^ j))) ^ n *
            Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = K * ((1 + Real.exp (0 - Real.log ((2 : ℝ) ^ j))) ^ n *
            Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) := by ring

/-- **The weighted dyadic sum converges** for weights `0 ≤ w_j ≤ A (1 + h_j^{-p})`: the weight
costs at most `p` more powers of `h⁻¹`, which the Gaussian in `log 2^j` absorbs at both ends. -/
theorem summable_weight {cs μ Y c A : ℝ} {p : ℕ} {w : ℤ → ℝ} (hcs : 0 < cs) (hμ : 1 ≤ μ)
    (hY : 0 ≤ Y) (hc : 0 < c) (hw0 : ∀ j, 0 ≤ w j)
    (hw : ∀ j, w j ≤ A * (1 + (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ p)) :
    Summable (fun j : ℤ => w j * (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) := by
  have hs := ((summable_hEven_gauss_pow 4 hcs hμ hY hc).add
    (summable_hEven_gauss_pow (p + 4) hcs hμ hY hc)).mul_left A
  refine hs.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
  · exact mul_nonneg (mul_nonneg (hw0 j) (pow_nonneg (inv_nonneg.mpr
      (hEven_pos hcs (zpow_pos two_pos j)).le) _)) (Real.exp_pos _).le
  · have hg : 0 ≤ (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 *
        Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (hEven_pos hcs (zpow_pos two_pos j)).le) _)
        (Real.exp_pos _).le
    calc w j * (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 * Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)
        = w j * ((hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 *
            Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) := by ring
      _ ≤ A * (1 + (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ p) *
            ((hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 *
              Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hw j) hg
      _ = A * ((hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ 4 * Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2) +
            (hEven cs μ Y ((2 : ℝ) ^ j))⁻¹ ^ (p + 4) *
              Real.exp (-c * Real.log ((2 : ℝ) ^ j) ^ 2)) := by rw [pow_add]; ring

/-- The majorant constant of `TruncatedEvenCharts.gaussRectConst` with a weight `w_j` on each
scale. -/
noncomputable def gaussRectConstJ (cs μ c Y₀ : ℝ) (w : ℤ → ℝ) : ℝ :=
  Real.exp (c * (Y₀ - 1) ^ 2) * ∑' j : ℤ, w j * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
    Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)

/-- `TruncatedEvenCharts.summable_and_tsum_le` with a weight `w_j ≥ 0` on each scale. -/
theorem summable_and_tsum_le_J {G : ℤ → ℂ} {w : ℤ → ℝ} {cs μ c Y₀ Kb y : ℝ} (hcs : 0 < cs)
    (hc : 0 < c) (hKb : 0 ≤ Kb) (hy : |y| ≤ Y₀ - 1)
    (hw0 : ∀ j, 0 ≤ w j)
    (hws : Summable (fun j : ℤ => w j * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)))
    (hG : ∀ j, ‖G j‖ ≤ Kb * w j * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - y) ^ 2)) :
    Summable (fun j => ‖G j‖) ∧ ∑' j, ‖G j‖ ≤ Kb * gaussRectConstJ cs μ c Y₀ w := by
  set u : ℤ → ℝ := fun j => Kb * Real.exp (c * (Y₀ - 1) ^ 2) *
    (w j * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2))
  have hu : Summable u := hws.mul_left _
  have hle : ∀ j, ‖G j‖ ≤ u j := fun j => by
    have hg := gauss_shift_le (t := Real.log ((2 : ℝ) ^ j)) hc.le hy
    have hh : 0 ≤ (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 :=
      pow_nonneg (inv_nonneg.mpr (hEven_pos hcs (zpow_pos two_pos j)).le) _
    refine (hG j).trans ?_
    calc Kb * w j * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - y) ^ 2)
        ≤ Kb * w j * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          (Real.exp (c * (Y₀ - 1) ^ 2) * Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg (mul_nonneg hKb (hw0 j)) hh)
      _ = u j := by simp only [u]; ring
  have hs : Summable (fun j => ‖G j‖) := hu.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hs, (Summable.tsum_le_tsum hle hs hu).trans_eq ?_⟩
  simp only [u, gaussRectConstJ]
  rw [tsum_mul_left]
  ring

/-! ### The truncation gain factors in `j` and `L` -/

/-- `tailGain K N L = K^{1/(2N)} · tailGain 1 N L`: the `L`-decay does not depend on `K`. -/
theorem tailGain_eq_mul {K : ℝ} (hK : 0 ≤ K) (N L : ℕ) :
    tailGain K N L = K ^ (1 / (2 * N : ℝ)) * tailGain 1 N L := by
  unfold tailGain
  rw [div_eq_mul_one_div K (lev L), Real.mul_rpow hK (one_div_pos.mpr (lev_pos L)).le]

/-- `K^{1/(2N)} ≤ (1 + A)(1 + x)` once `K ≤ A x` (`N ≥ 1`, `A, x ≥ 0`). -/
theorem rpow_le_of_le_mul {K A x : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (h : K ≤ A * x) : K ^ (1 / (2 * N : ℝ)) ≤ (1 + A) * (1 + x) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he0 : 0 ≤ 1 / (2 * N : ℝ) := by positivity
  have he1 : 1 / (2 * N : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hKe : K ^ (1 / (2 * N : ℝ)) ≤ 1 + K := by
    rcases le_total K 1 with hK1 | hK1
    · exact (Real.rpow_le_one hK hK1 he0).trans (by linarith)
    · calc K ^ (1 / (2 * N : ℝ)) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
        _ = K := Real.rpow_one K
        _ ≤ 1 + K := by linarith
  refine hKe.trans ?_
  nlinarith [mul_nonneg hA hx]

/-! ### The chain with a scale-dependent difference cost -/

section Cost

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Qiu's kernel with the tangential shift** (angle.tex eq. `(kernel)`,
`K(A,B) = η(u/R) b_z(u) P(t-4h) U(v)`): the coefficients `qiuKernel` composed on the right with
`U v`, the translation by `v` along the slab. `qiuKernel` alone has no `U(v)`. -/
noncomputable abbrev qiuKernelU (Φ : ℂ → H →L[ℂ] H) (χ : (Fin 4 → ℝ) → ℂ) (η : ℝ → ℂ) (σ m h R : ℝ)
    (U : ℝ → H →L[ℂ] H) (n : Fin 4 → ℤ) (z : ℂ) (v : ℝ) : H →L[ℂ] H :=
  (qiuKernel Φ χ η σ m h R n z v).comp (U v)

/-- `TruncatedEvenCharts.blockHyp_of_cost₂` with the kernel only strongly continuous in `v`. -/
theorem blockHyp_of_cost₂S {U : Set ℂ} {B : H →L[ℂ] H →L[ℂ] ℂ} (hB : ‖B‖ ≤ 1)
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
    (hKv : ∀ n, ∀ z ∈ U, ∀ w, ContinuousOn (fun v => K n z v w) (Icc (R / 4) (3 * R)))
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


/-- `TruncatedEvenLawReal.tendsto_dyadic_of_edges_qiu` for Qiu's kernel with the tangential shift
`U` (`qiuKernelU`, `‖U v‖ ≤ 1`, `v ↦ U v w` continuous). -/
theorem tendsto_dyadic_of_edges_qiuU {μ b a₀ cs C C₀ C₁ K₀ Y₀ aK : ℝ} {N l : ℕ}
    (hμ : 1 ≤ μ) (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b)
    (ha₀' : a₀ ≤ π / (2 * μ)) (hcs : 0 < cs) (hC : 0 < C) (haK : 0 < aK) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) (hY₀2 : 2 ≤ Y₀)
    (hNK : K₀ * Real.exp (μ * Y₀) ≤ N)
    (B : H →L[ℂ] H →L[ℂ] ℂ) (hB : ‖B‖ ≤ 1)
    (Dm Dp : ℤ → ℕ → ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℤ → ℤ × ℤ → ℂ → H)
    (hWm : ∀ j, CoeffDecay (Wm j) (π / (2 * μ)) Y₀ C₀)
    (hWp : ∀ j, CoeffDecay (Wp j) (π / (2 * μ)) Y₀ C₀)
    (hcm : ∀ j L, CostRealInputW (Dm j L) (Wm j) (π / (2 * μ)) N (costM C cs μ Y₀ aK j) C₁)
    (hcp : ∀ j L, CostRealInputW (Dp j L) (Wp j) (π / (2 * μ)) N (costM C cs μ Y₀ aK j) C₁)
    (Φ : ℤ → ℂ → H →L[ℂ] H) (hΦ : ∀ j, DifferentiableOn ℂ (Φ j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ j, ∀ w : ℂ, 0 < w.re → ‖Φ j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℤ → ℝ) (hh : ∀ j, 0 ≤ h j)
    (hhR : ∀ j, 32 * h j ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ - 1))) * (2 : ℝ) ^ j)
    (U : ℤ → ℝ → H →L[ℂ] H) (hU1 : ∀ j v, ‖U j v‖ ≤ 1)
    (hUc : ∀ j w, Continuous (fun v => U j v w))
    {x : ℝ} (hx : x ∈ Ioo b a₀) (em ep : ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → H)
    (hem : ∀ j i p, Tendsto (fun L => edge (Dm j L) (Wm j) i p (x : ℂ)) atTop (𝓝 (em j i p)))
    (hep : ∀ j i q, Tendsto (fun L => edge (Dp j L) (Wp j) i q (x : ℂ)) atTop (𝓝 (ep j i q))) :
    Tendsto (fun L => ∑' j : ℤ, blockFn B (edge (Dm j L) (Wm j)) (edge (Dp j L) (Wp j))
        (qiuKernelU (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) (U j)) ((2 : ℝ) ^ j) x) atTop
      (𝓝 (∑' j : ℤ, blockFn B (constEdge (em j)) (constEdge (ep j))
        (qiuKernelU (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) (U j)) ((2 : ℝ) ^ j) x)) := by
  have hμ0 : 0 < μ := by linarith
  have hsb : 0 < Real.sin b :=
    Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos, hx.1, hx.2])
  have hM0 : 0 ≤ Mχ * Mη := mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
    ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0))
  have hc1 := chartConst_one_nonneg (l := l) hM0 σ m hsb
  have hNU : 0 ≤ CΦ := (norm_nonneg _).trans (hΦb 0 1 (by simp))
  have hC₄ : 0 < chartConst l Mχ Mη σ m b CΦ + 1 := by
    rw [chartConst_eq_mul]; positivity
  have hR : ∀ j : ℤ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => zpow_pos two_pos j
  have hc : 0 < 1 / (8 * σ ^ 2) := by positivity
  set O := offRect b a₀ (Y₀ - 1)
  have hKz : ∀ j n, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      DifferentiableOn ℂ (fun z => qiuKernelU (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) (U j) n z v) O :=
    fun j n v _ => DifferentiableOn.clm_comp (differentiableOn_qiuKernel (Φ j) (hΦ j) (hΦb j) hχ hη
      hMχ hMη hχbox hηsupp hσ hb0 ha₀π (hR j) (hh j) (hhR j) n) (differentiableOn_const _)
  have hKv : ∀ j n, ∀ z ∈ O, ∀ w,
      ContinuousOn (fun v => qiuKernelU (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) (U j) n z v w)
      (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)) := fun j n z hz w => by
    obtain ⟨h0, h1, h2⟩ := offRect_facts hz
    exact (continuous_qiuKernel (Φ j) (hΦ j) (hΦb j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
      h0 h1 h2 (hR j) (hh j) (hhR j) n).continuousOn.clm_apply (hUc j w).continuousOn
  have hKb : ∀ j n, ∀ z ∈ O, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      ‖qiuKernelU (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) (U j) n z v‖ ≤
        (chartConst l Mχ Mη σ m b CΦ + 1) / (1 + ∑ i, |(n i : ℝ)|) ^ l *
          (((2 : ℝ) ^ j)⁻¹ * Real.exp (-(1 / (8 * σ ^ 2)) *
            (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)) := fun j n z hz v _ => by
    obtain ⟨h0, h1, h2⟩ := offRect_facts hz
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (hU1 j v)).trans ?_
    refine (kbound_qiuKernel (Φ j) (hΦ j) (hΦb j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
      h0 h1 h2 (hR j) (hh j) (hhR j) n).trans ?_
    have hR0 := hR j
    gcongr
    linarith
  set sq : ℝ := Real.sqrt (C₀ ^ 2 + C₁ ^ 2)
  set M : ℤ → ℝ := fun j => costM C cs μ Y₀ aK j
  have HL : ∀ L j, BlockHypW O B (edge (Dm j L) (Wm j)) (edge (Dp j L) (Wp j))
      (qiuKernelU (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) (U j)) ((2 : ℝ) ^ j) (1 / (8 * σ ^ 2))
      (M j * sq) (M j * sq) (chartConst l Mχ Mη σ m b CΦ + 1) fw l := fun L j =>
    blockHyp_of_cost₂S hB (offRect_subset_rect hb) (costM_pos hC hcs haK j)
      (costM_pos hC hcs haK j) hμ0 (by linarith) ha₀' hNK hK (hWm j) (hWp j) (hcm j L)
      (hcp j L) (hR j) hc.le hC₄.le hl (hKz j) (hKv j) (hKb j)
  have hz : (x : ℂ) ∈ O := ofReal_mem_offRect (by linarith) hx
  have hg : Summable fun j : ℤ => M j * sq * (M j * sq) *
      Real.exp (-(1 / (8 * σ ^ 2)) * (Real.log ((2 : ℝ) ^ j) - |(x : ℂ).im|) ^ 2) := by
    have hs := (summable_hEven_gauss hcs hμ (by linarith : 0 ≤ Y₀ - 2) hc).mul_left
      (C ^ 2 * (C₀ ^ 2 + C₁ ^ 2) * aK ^ 2)
    refine hs.congr fun j => ?_
    simp only [M, sq, costM_sq_mul, ofReal_im, abs_zero, sub_zero]
    ring
  exact tendsto_tsum_blockFn HL hz hg hem hep

/-- **`TruncatedEvenCharts.eq_two_of_cost_truncations_offCentre` with a scale-dependent
difference cost** `costM · ρ_j · γ_L`: `γ_L → 0` for each `(α, k)` and
`0 < ρ_j ≤ Aρ (1 + h_j^{-p})`.
The Cauchy bound of T2 sums `ρ_j h_j⁻⁴` against the Gaussian (`summable_weight`). -/
theorem eq_two_of_cost_truncations_offCentreJ {Q : ℝ → ℂ} {μ b a₀ cs c C C₀ C₁ K₀ C₄ : ℝ} {l : ℕ}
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
    {ρ : ℝ → ℕ → ℤ → ℝ} {γ : ℝ → ℕ → ℕ → ℝ} {Aρ : ℝ → ℕ → ℝ} {p : ℕ}
    (hρ0 : ∀ α k j, 0 < ρ α k j)
    (hρ : ∀ α k j, ρ α k j ≤ Aρ α k * (1 + (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p))
    (hγ0 : ∀ α k L, 0 < γ α k L) (hγ : ∀ α k, Tendsto (γ α k) atTop (𝓝 0))
    (hdm : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dm α k j L' n - Dm α k j L n) (Wm α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ α k j * γ α k L)) C₁)
    (hdp : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dp α k j L' n - Dp α k j L n) (Wp α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ α k j * γ α k L)) C₁)
    (hKz : ∀ α k j n, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      DifferentiableOn ℂ (fun z => K α k j n z v) (offRect b a₀ (Y₀ k - 1)))
    (hKv : ∀ α k j n, ∀ z ∈ offRect b a₀ (Y₀ k - 1), ∀ w,
      ContinuousOn (fun v => K α k j n z v w) (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)))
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
  have hρs : ∀ α k, Summable (fun j : ℤ => ρ α k j * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
      Real.exp (-(c / 2) * Real.log ((2 : ℝ) ^ j) ^ 2)) := fun α k =>
    summable_weight hcs hμ (by linarith [hY₀2 k]) (by positivity) (fun j => (hρ0 α k j).le)
      (hρ α k)
  -- the block hypotheses on the chart, with two costs
  have H₂ : ∀ α k j {Dm' Dp' : ℤ × ℤ → H →L[ℂ] H} {Mm Mp : ℝ}, 0 < Mm → 0 < Mp →
      CostRealInputW Dm' (Wm α k j) (π / (2 * μ)) (N k) Mm C₁ →
      CostRealInputW Dp' (Wp α k j) (π / (2 * μ)) (N k) Mp C₁ →
      BlockHypW (offRect b a₀ (Y₀ k - 1)) (B α) (edge Dm' (Wm α k j)) (edge Dp' (Wp α k j))
        (K α k j) ((2 : ℝ) ^ j) c (Mm * sq) (Mp * sq) C₄ fw l :=
    fun α k j _ _ _ _ hMm hMp hm hp => blockHyp_of_cost₂S (hB α) (offRect_subset_rect hb)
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
    refine uniformCauchySeqOn_of_le (T := 2 * Kt * a k ^ 2 * gaussRectConstJ cs μ c (Y₀ k) (ρ α k))
      (hγ α k) fun L L' hLL' z hz => ?_
    have hw : z + (c₀ : ℂ) ∈ offRect b a₀ (Y₀ k - 1) := add_mem_offRect hz
    have hzim : |z.im| ≤ Y₀ k - 1 := (ChartPairing.abs_le_of_mem_rect hz).2
    have hka : 0 ≤ Kt * a k ^ 2 := by positivity
    have hs : ∀ L, Summable (fun j => (DC α k L).G j z) := fun L =>
      ((summable_and_tsum_le hcs hμ hc (hY₀2 k) hka (y := |z.im|) (by rwa [abs_abs])
        (fun j => ((DC α k L).norm_G j z hz).trans_eq (by ring))).1).of_norm
    -- the block of the differences
    set H₁ := fun j => H₂ α k j (mul_pos (hM k j) (mul_pos (hρ0 α k j) (hγ0 α k L))) (hM k j)
      (hdm α k j L L' hLL')
      (hcp α k j L')
    set H₃ := fun j => H₂ α k j (hM k j) (mul_pos (hM k j) (mul_pos (hρ0 α k j) (hγ0 α k L)))
      (hcm α k j L)
      (hdp α k j L L' hLL')
    have hdiff : ∀ j, ‖(DC α k L').G j z - (DC α k L).G j z‖ ≤
        2 * (ρ α k j * γ α k L) * (Kt * a k ^ 2) * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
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
      have he : (M k j * (ρ α k j * γ α k L) * sq) * (M k j * sq) =
          (ρ α k j * γ α k L) * (Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) := by
        rw [← (hAB k j).antisymm (le_of_eq ((costM_sq_mul j).trans (by simp only [Kc])).symm)]
        ring
      have he' : (M k j * sq) * (M k j * (ρ α k j * γ α k L) * sq) =
          (ρ α k j * γ α k L) * (Kc * a k ^ 2 * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) := by
        rw [← he]; ring
      refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans_eq ?_)
      rw [show M k j * (ρ α k j * γ α k L) * sq * (M k j * sq) * C₄ * sumConstW fw l =
          (M k j * (ρ α k j * γ α k L) * sq) * (M k j * sq) * (C₄ * sumConstW fw l) by ring,
        show M k j * sq * (M k j * (ρ α k j * γ α k L) * sq) * C₄ * sumConstW fw l =
          (M k j * sq) * (M k j * (ρ α k j * γ α k L) * sq) * (C₄ * sumConstW fw l) by ring,
        he, he']
      simp only [Kt]
      ring
    have hγk := (hγ0 α k L).le
    obtain ⟨hsd, hled⟩ := summable_and_tsum_le_J hcs hc
      (by positivity : 0 ≤ 2 * γ α k L * (Kt * a k ^ 2)) (y := |z.im|) (by rwa [abs_abs])
      (fun j => (hρ0 α k j).le) (hρs α k) (fun j => (hdiff j).trans_eq (by ring))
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
    rw [← Complex.ofReal_add, show α + x + c₀ = α + (x + c₀) by ring]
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
    rw [← Complex.ofReal_sub, hFQ, sub_add_cancel]
  · filter_upwards [hbd] with k hk θ hθ
    refine hk (θ - c₀) ?_
    simpa using hθ

/-- **`TruncatedEvenCharts.eq_two_of_truncations_qiu` with a scale-dependent difference cost**
`costM · ρ_j · γ_L` (as in `eq_two_of_cost_truncations_offCentreJ`). -/
theorem eq_two_of_truncations_qiuJ {Q : ℝ → ℂ} {μ b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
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
    {ρ : ℝ → ℕ → ℤ → ℝ} {γ : ℝ → ℕ → ℕ → ℝ} {Aρ : ℝ → ℕ → ℝ} {p : ℕ}
    (hρ0 : ∀ α k j, 0 < ρ α k j)
    (hρ : ∀ α k j, ρ α k j ≤ Aρ α k * (1 + (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p))
    (hγ0 : ∀ α k L, 0 < γ α k L) (hγ : ∀ α k, Tendsto (γ α k) atTop (𝓝 0))
    (hdm : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dm α k j L' n - Dm α k j L n) (Wm α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ α k j * γ α k L)) C₁)
    (hdp : ∀ α k j L L', L ≤ L' →
      CostRealInputW (fun n => Dp α k j L' n - Dp α k j L n) (Wp α k j) (π / (2 * μ)) (N k)
        (costM C cs μ (Y₀ k) (a k) j * (ρ α k j * γ α k L)) C₁)
    (Φ : ℝ → ℕ → ℤ → ℂ → H →L[ℂ] H) (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℝ → ℕ → ℤ → ℝ → H →L[ℂ] H) (hU1 : ∀ α k j v, ‖U α k j v‖ ≤ 1)
    (hUc : ∀ α k j w, Continuous (fun v => U α k j v w))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn (B α) (edge (Dm α k j L) (Wm α k j))
        (edge (Dp α k j L) (Wp α k j))
        (qiuKernelU (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j) (U α k j)) ((2 : ℝ) ^ j) x) atTop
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
  refine eq_two_of_cost_truncations_offCentreJ (c := 1 / (8 * σ ^ 2))
    (C₄ := chartConst l Mχ Mη σ m b CΦ + 1) hμ hb hba ha₀' hcs (by positivity) hC hC₀ hC₄ hl hK
    hY₀2 hY₀ hNK ha hlog B hB Dm Dp Wm Wp
    (fun α k j => qiuKernelU (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j) (U α k j))
    hWm hWp hcm hcp hρ0 hρ hγ0 hγ
    hdm hdp
    (fun α k j n v _ => DifferentiableOn.clm_comp (differentiableOn_qiuKernel (Φ α k j) (hΦ α k j)
      (hΦb α k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π (hR j) (hh α k j) (hhR α k j) n)
      (differentiableOn_const _))
    (fun α k j n z hz w => by
      obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact (continuous_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη hχbox hηsupp hσ
        hb0 ha₀π h0 h1 h2 (hR j) (hh α k j) (hhR α k j) n).continuousOn.clm_apply
        (hUc α k j w).continuousOn)
    (fun α k j n z hz v _ => ?_) hreal
  obtain ⟨h0, h1, h2⟩ := offRect_facts hz
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (hU1 α k j v)).trans ?_
  refine (kbound_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
    h0 h1 h2 (hR j) (hh α k j) (hhR α k j) n).trans ?_
  have hR0 := hR j
  gcongr
  linarith

end Cost

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **`TruncatedEvenLaw.eq_two_of_polar_truncations_qiu` with a scale-dependent tail cost**:
eq. `(polar)` for the tails at `costM · ρ_j · γ_L`. -/
theorem eq_two_of_polar_truncations_qiuJ {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ∀ α, ‖B α‖ ≤ 1) (Sm Sp : ℝ → ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ α k j, RealL4 (Wm α k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ α k j, RealL4 (Wp α k j) (π / (2 * μ')) C₁)
    (hpm : ∀ α k j, (Sm α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j))
    (hpp : ∀ α k j, (Sp α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j))
    {ρ : ℝ → ℕ → ℤ → ℝ} {γ : ℝ → ℕ → ℕ → ℝ} {Aρ : ℝ → ℕ → ℝ} {p : ℕ}
    (hρ0 : ∀ α k j, 0 < ρ α k j)
    (hρ : ∀ α k j, ρ α k j ≤ Aρ α k * (1 + (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p))
    (hγ0 : ∀ α k L, 0 < γ α k L) (hγ : ∀ α k, Tendsto (γ α k) atTop (𝓝 0))
    (htm : ∀ α k j L, (Sm α k j).PolarTail (N k) L
      (costM C cs μ' (Y₀ k) (a k) j * (ρ α k j * γ α k L)))
    (htp : ∀ α k j L, (Sp α k j).PolarTail (N k) L
      (costM C cs μ' (Y₀ k) (a k) j * (ρ α k j * γ α k L)))
    (Φ : ℝ → ℕ → ℤ → ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℝ → ℕ → ℤ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V) (hU1 : ∀ α k j v, ‖U α k j v‖ ≤ 1)
    (hUc : ∀ α k j w, Continuous (fun v => U α k j v w))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn (B α) (edge ((Sm α k j).D L) (Wm α k j))
        (edge ((Sp α k j).D L) (Wp α k j))
        (qiuKernelU (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j) (U α k j)) ((2 : ℝ) ^ j) x) atTop
        (𝓝 (Q (α + x)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ' + ε k) * (Y₀ k - 2)) := by
  have hM : ∀ k j, 0 ≤ costM C cs μ' (Y₀ k) (a k) j := fun k j => (costM_pos hC hcs (ha k) j).le
  exact eq_two_of_truncations_qiuJ hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hl hK hY₀2 hY₀ hNK ha hlog
    B hB (fun α k j L => (Sm α k j).D L) (fun α k j L => (Sp α k j).D L) Wm Wp hWm hWp
    (fun α k j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpm α k j) (hWm4 α k j) L)
    (fun α k j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpp α k j) (hWp4 α k j) L)
    hρ0 hρ hγ0 hγ
    (fun α k j L L' hLL => costRealInputW_sub_of_polar _
      (fun L => mul_nonneg (hM k j) (mul_pos (hρ0 α k j) (hγ0 α k L)).le) hC₁ (htm α k j)
      (hWm4 α k j) hLL)
    (fun α k j L L' hLL => costRealInputW_sub_of_polar _
      (fun L => mul_nonneg (hM k j) (mul_pos (hρ0 α k j) (hγ0 α k L)).le) hC₁ (htp α k j)
      (hWp4 α k j) hLL)
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc hreal

end Law

section LawPolarSec

variable {d : ℕ} [MomentScales d] {T : TestFamily d} {hd : 2 < d} {Θ : (ℕ → ℝ) → (ℕ → ℝ)}
  {hΘ : MeasurePreserving Θ (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd : Measure (ℕ → ℝ))}
  {V : Submodule ℂ (Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)))}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **`TruncatedEvenLawPolar.eq_two_of_lawPolar_qiu` with `‖B_n‖₄ ≤ K₄ α k j`**, the constant
allowed to grow with the scale as `K₄ α k j ≤ A₄ α k · h_j^{-p}` (Qiu's blocks: `p = 2`). The tail
cost is `costM · tailGain (K₄ α k j) (N k) L = costM · K₄^{1/(2N)} · tailGain 1 (N k) L`
(`tailGain_eq_mul`), and `K₄^{1/(2N)} ≤ (1 + A₄)(1 + h^{-p})` (`rpow_le_of_le_mul`). -/
theorem eq_two_of_lawPolar_qiuJ {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN1 : ∀ k, 1 ≤ N k) (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ∀ α, ‖B α‖ ≤ 1) (Sm Sp : ℝ → ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ α k j, RealL4 (Wm α k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ α k j, RealL4 (Wp α k j) (π / (2 * μ')) C₁)
    (Am Ap : ℝ → ℕ → ℤ → ℕ) (Bm Bp : ℝ → ℕ → ℤ → ℝ) (hBm : ∀ α k j, 0 ≤ Bm α k j)
    (hBp : ∀ α k j, 0 ≤ Bp α k j)
    (hdm : ∀ α k j, LawPolarData T hd (Sm α k j) (N k) (Am α k j) (Bm α k j))
    (hdp : ∀ α k j, LawPolarData T hd (Sp α k j) (N k) (Ap α k j) (Bp α k j))
    (K₄ : ℝ → ℕ → ℤ → ℝ) (hK₄ : ∀ α k j, 0 < K₄ α k j) {A₄ : ℝ → ℕ → ℝ} {p : ℕ}
    (hA₄ : ∀ α k, 0 ≤ A₄ α k)
    (hK₄h : ∀ α k j, K₄ α k j ≤ A₄ α k * (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p)
    (hm4 : ∀ α k j n, eLpNorm ((Sm α k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (hp4 : ∀ α k j n, eLpNorm ((Sp α k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (hcm : ∀ α k j, polarConst d (Am α k j) 4 (Bm α k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (hcp : ∀ α k j, polarConst d (Ap α k j) 4 (Bp α k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (Φ : ℝ → ℕ → ℤ → ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℝ → ℕ → ℤ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V) (hU1 : ∀ α k j v, ‖U α k j v‖ ≤ 1)
    (hUc : ∀ α k j w, Continuous (fun v => U α k j v w))
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn (B α) (edge ((Sm α k j).D L) (Wm α k j))
        (edge ((Sp α k j).D L) (Wp α k j))
        (qiuKernelU (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j) (U α k j)) ((2 : ℝ) ^ j) x) atTop
        (𝓝 (Q (α + x)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ' + ε k) * (Y₀ k - 2)) :=
  eq_two_of_polar_truncations_qiuJ hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hC₁ hl hK hY₀2 hY₀ hNK ha
    hlog B hB Sm Sp Wm Wp hWm hWp hWm4 hWp4
    (fun α k j => polar_of_lawPolarData _ (hN1 k) (hBm α k j) (hdm α k j)
      ((polarConst_mono_r d _ (hBm α k j) (by norm_num)).trans (hcm α k j)))
    (fun α k j => polar_of_lawPolarData _ (hN1 k) (hBp α k j) (hdp α k j)
      ((polarConst_mono_r d _ (hBp α k j) (by norm_num)).trans (hcp α k j)))
    (ρ := fun α k j => K₄ α k j ^ (1 / (2 * N k : ℝ))) (γ := fun α k L => tailGain 1 (N k) L)
    (Aρ := fun α k => 1 + A₄ α k) (p := p)
    (fun α k j => Real.rpow_pos_of_pos (hK₄ α k j) _)
    (fun α k j => rpow_le_of_le_mul (hN1 k) (hK₄ α k j).le (hA₄ α k)
      (pow_nonneg (inv_nonneg.mpr (hEven_pos hcs (zpow_pos two_pos j)).le) _) (hK₄h α k j))
    (fun α k L => tailGain_pos one_pos _ L) (fun α k => tendsto_tailGain _ (hN1 k))
    (fun α k j L => by
      have h := polarTail_of_lawPolarData _ (hN1 k) (hBm α k j) (hK₄ α k j).le (hdm α k j)
        (hm4 α k j) (hcm α k j) L
      rwa [tailGain_eq_mul (hK₄ α k j).le] at h)
    (fun α k j L => by
      have h := polarTail_of_lawPolarData _ (hN1 k) (hBp α k j) (hK₄ α k j).le (hdp α k j)
        (hp4 α k j) (hcp α k j) L
      rwa [tailGain_eq_mul (hK₄ α k j).le] at h)
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc hreal

/-- **`TruncatedEvenLawReal.eq_two_of_lawPolar_sepTwo` with `‖B_n‖₄ ≤ K₄ α k j`**: as
`eq_two_of_lawPolar_qiuJ`, with the real-axis limit from `TwoSepIdentity`. -/
theorem eq_two_of_lawPolar_sepTwoJ {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN1 : ∀ k, 1 ≤ N k) (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ∀ α, ‖B α‖ ≤ 1) (Sm Sp : ℝ → ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ α k j, RealL4 (Wm α k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ α k j, RealL4 (Wp α k j) (π / (2 * μ')) C₁)
    (Am Ap : ℝ → ℕ → ℤ → ℕ) (Bm Bp : ℝ → ℕ → ℤ → ℝ) (hBm : ∀ α k j, 0 ≤ Bm α k j)
    (hBp : ∀ α k j, 0 ≤ Bp α k j)
    (hdm : ∀ α k j, LawPolarData T hd (Sm α k j) (N k) (Am α k j) (Bm α k j))
    (hdp : ∀ α k j, LawPolarData T hd (Sp α k j) (N k) (Ap α k j) (Bp α k j))
    (K₄ : ℝ → ℕ → ℤ → ℝ) (hK₄ : ∀ α k j, 0 < K₄ α k j) {A₄ : ℝ → ℕ → ℝ} {p : ℕ}
    (hA₄ : ∀ α k, 0 ≤ A₄ α k)
    (hK₄h : ∀ α k j, K₄ α k j ≤ A₄ α k * (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p)
    (hm4 : ∀ α k j n, eLpNorm ((Sm α k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (hp4 : ∀ α k j n, eLpNorm ((Sp α k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (hcm : ∀ α k j, polarConst d (Am α k j) 4 (Bm α k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (hcp : ∀ α k j, polarConst d (Ap α k j) 4 (Bp α k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (Φ : ℝ → ℕ → ℤ → ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℝ → ℕ → ℤ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V) (hU1 : ∀ α k j v, ‖U α k j v‖ ≤ 1)
    (hUc : ∀ α k j w, Continuous (fun v => U α k j v w))
    (hsep : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      TwoSepIdentity Q α x (B α) (Sm α k) (Sp α k) (Wm α k) (Wp α k)
        (fun j => qiuKernelU (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j) (U α k j))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ' + ε k) * (Y₀ k - 2)) := by
  have hM : ∀ k j, 0 ≤ costM C cs μ' (Y₀ k) (a k) j := fun k j => (costM_pos hC hcs (ha k) j).le
  have hpolm : ∀ α k j, (Sm α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j) := fun α k j =>
    polar_of_lawPolarData _ (hN1 k) (hBm α k j) (hdm α k j)
      ((polarConst_mono_r d _ (hBm α k j) (by norm_num)).trans (hcm α k j))
  have hpolp : ∀ α k j, (Sp α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j) := fun α k j =>
    polar_of_lawPolarData _ (hN1 k) (hBp α k j) (hdp α k j)
      ((polarConst_mono_r d _ (hBp α k j) (by norm_num)).trans (hcp α k j))
  have hB4 : ∀ (S : TruncBlocks Θ hΘ V) (K : ℝ),
      (∀ n, eLpNorm (S.B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal K) →
      ∀ n, MemLp (S.B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) := fun S K h4 n =>
    lt_of_le_of_lt (h4 n) ENNReal.ofReal_lt_top
  refine eq_two_of_lawPolar_qiuJ (m := m) hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hC₁ hl hK hY₀2 hY₀
    hN1 hNK ha hlog B hB Sm Sp Wm Wp hWm hWp hWm4 hWp4 Am Ap Bm Bp hBm hBp hdm hdp K₄ hK₄ hA₄ hK₄h
    hm4 hp4
    hcm hcp
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc ?_
  intro α hα k x hx
  have hxa : |x| ≤ π / (2 * μ') := by
    rw [abs_of_pos (hb0.trans hx.1)]; exact hx.2.le.trans ha₀'
  rw [← hsep α hα k x hx]
  exact tendsto_dyadic_of_edges_qiuU hμ hb0 ha₀π hb ha₀' hcs hC (ha k) hl hK (hY₀2 k) (hNK k)
    (B α) (hB α) (fun j L => (Sm α k j).D L) (fun j L => (Sp α k j).D L) (Wm α k) (Wp α k)
    (hWm α k) (hWp α k)
    (fun j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpolm α k j) (hWm4 α k j) L)
    (fun j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpolp α k j) (hWp4 α k j) L)
    (Φ α k) (hΦ α k) (hΦb α k) hχ hη hMχ hMη hχbox hηsupp hσ (h α k) (hh α k) (hhR α k)
    (U α k) (hU1 α k) (hUc α k) hx
    (fun j => edgeLim (Sm α k j) (Wm α k j) x) (fun j => edgeLim (Sp α k j) (Wp α k j) x)
    (fun j i p => tendsto_edgeLim _ (hWm4 α k j) (hB4 _ _ (hm4 α k j)) hxa i p)
    (fun j i q => tendsto_edgeLim _ (hWp4 α k j) (hB4 _ _ (hp4 α k j)) hxa i q)

end LawPolarSec

end StatMech.Ising.Scaling.TruncatedEvenLawJ
