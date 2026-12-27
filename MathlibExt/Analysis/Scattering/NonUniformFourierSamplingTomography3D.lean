/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InverseBornSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Non-uniform Fourier sampling tomography on the Ewald ball (`ℝ³`)

Diffraction tomography with finitely many, irregularly placed, angle/frequency samples. A Born
measurement at wavenumber `k`, incidence `θ` and observation `ω` is a sample of the Fourier
transform of the contrast at the Ewald-ball point `(k / 2π) (ω - θ)`. This file proves that such
non-uniform samples form a **discrete frame** on an explicit finite-dimensional model space, that
the contrast is recovered from them by a **Neumann (Landweber) frame iteration** with explicit
geometric rate and noise bound, and that the frame survives **node perturbation** with an explicit
sample-complexity threshold.

## Main results

1. **Abstract discrete frames (`Section 1`).**
   - `IsSamplingFrame S A B`: `A ‖f‖² ≤ ‖S f‖² ≤ B ‖f‖²`, `0 < A ≤ B`.
   - `norm_landweberStep_le`: `‖e - B⁻¹ S† S e‖ ≤ √(1 - A / B) ‖e‖` (the Neumann factor).
   - `norm_landweberIter_sub_le`: from data `y = S f + ε` the frame iteration
     `fₙ₊₁ = fₙ + B⁻¹ S† (y - S fₙ)`, `f₀ = 0`, satisfies
     `‖fₙ - f‖ ≤ qⁿ ‖f‖ + ‖ε‖ / (√B (1 - q))` with `q = √(1 - A / B) < 1`.
   - `samplingFrame_stability`, `samplingFrame_leastSquares_stability`: uniqueness and the
     Lipschitz bound `‖f - g‖ ≤ ‖S f - S g‖ / √A`.
   - `isSamplingFrame_of_perturbation`: `‖S' f - S f‖ ≤ ε ‖f‖` with `ε < √A` gives frame bounds
     `(√A - ε)²`, `(√B + ε)²`.
   - `not_isSamplingFrame_of_infinite_dimensional`: finitely many samples are never a frame on an
     infinite-dimensional space; this is why the concrete frames below live on a finite-dimensional
     model space.
2. **Cube trigonometric polynomials and their Fourier samples (`Section 2`).**
   - `trigPoly L c`: `∑ₘ cₘ e^{2πi⟨x, m / L⟩}` on the cube `Q_L = (-L/2, L/2]³`, zero outside,
     with `m` in the grid `{-M, …, M}³` (`N = (2M+1)³` coefficients).
   - `integral_normSq_trigPoly`: Parseval `∫ |trigPoly L c|² = L³ ‖c‖²`.
   - `fourierSample_trigPoly_gridNode`: at the lattice nodes `n / L` the Fourier samples are
     exactly `L³ cₙ`, so uniform lattice sampling is a tight frame.
   - `norm_sub_fourierSample_trigPoly_le`: node-Lipschitz bound of the samples.
   - `jittered_isSamplingFrame`: nodes with `‖ξₙ - n / L‖ ≤ δ` and `π √3 L⁴ δ N < L³` give a frame
     with bounds `(L³ - π √3 L⁴ δ N)²` and `(L³ + π √3 L⁴ δ N)²`.
3. **Ewald-ball realisation and Born data (`Section 3`).**
   - `bornFarField_eq_fourierSample`: the first-order Born far field equals
     `(k² / 4π) · 𝓕η((k / 2π)(ω - θ))`; `fourierSample_eq_fourier` identifies `fourierSample` with
     Mathlib's `𝓕`.
   - `exists_ewald_realisation`: every node with `‖ξ‖ ≤ k / π` is `(k / 2π)(ω - θ)` for unit
     `ω, θ`; `norm_gridNode_le` puts the lattice inside the Ewald ball when `√3 M / L ≤ k / π`.
   - `nonUniform_fourier_sampling_tomography_3D` (capstone): irregular per-sample wavenumbers and
     angle pairs whose Ewald nodes are within `δ` of the lattice give a frame on degree-`M`
     contrasts, uniqueness, Lipschitz stability, and convergent noisy frame reconstruction; the
     witness `exists_aligned_ewald_samples` shows the hypotheses are met (`δ = 0`) for every
     `k ≥ π √3 M / L`.

## Honest scope

* The lower frame bound is proved on the finite-dimensional space of degree-`M` cube trigonometric
  polynomials, not on all of `L²(Q_L)` (impossible with finitely many samples, see above).
* The jitter threshold `δ < 1 / (π √3 L N)` grows with the number `N` of samples; it is a crude
  Kadec-type bound, not the sharp Kadec `1/4` theorem.
* The Neumann factor is `√(1 - A / B)` (step `1 / B`), not the optimal `(B - A) / (B + A)`.
* Noise is on the normalised data `(4π / k²) · u^∞`; data are the first-order Born far field.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Real
open scoped InnerProductSpace ComplexConjugate

namespace MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D

/-! ### Section 1: abstract discrete frames and the Neumann frame iteration -/

section AbstractFrames

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `S` is a sampling frame with bounds `0 < A ≤ B`: `A ‖f‖² ≤ ‖S f‖² ≤ B ‖f‖²`. -/
def IsSamplingFrame (S : H →L[ℂ] F) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f, A * ‖f‖ ^ 2 ≤ ‖S f‖ ^ 2 ∧ ‖S f‖ ^ 2 ≤ B * ‖f‖ ^ 2

theorem IsSamplingFrame.sqrt_mul_norm_le {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B)
    (f : H) : √A * ‖f‖ ≤ ‖S f‖ := by
  have h1 := (h.2.2 f).1
  rw [← Real.sqrt_sq (norm_nonneg (S f)), ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul h.1.le]
  exact Real.sqrt_le_sqrt h1

theorem IsSamplingFrame.norm_le {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B) :
    ‖S‖ ≤ √B := by
  have hB : 0 ≤ B := h.1.le.trans h.2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  have h2 := (h.2.2 f).2
  rw [← Real.sqrt_sq (norm_nonneg (S f)), ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul hB]
  exact Real.sqrt_le_sqrt h2

/-- **Uniqueness and Lipschitz stability**: `‖f - g‖ ≤ ‖S f - S g‖ / √A`. -/
theorem samplingFrame_stability {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B)
    (f g : H) : ‖f - g‖ ≤ ‖S f - S g‖ / √A := by
  have hsA : 0 < √A := Real.sqrt_pos.mpr h.1
  rw [le_div_iff₀ hsA, mul_comm, ← map_sub]
  exact h.sqrt_mul_norm_le _

theorem samplingFrame_injective {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B) :
    Function.Injective S := by
  intro f g hfg
  have := samplingFrame_stability h f g
  rw [hfg, sub_self, norm_zero, zero_div] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- **Least-squares stability**: any `f̂` fitting the data `y` as well as `δ` is within
`2 δ / √A` of every `f` that also fits `y` to within `δ`. -/
theorem samplingFrame_leastSquares_stability {S : H →L[ℂ] F} {A B : ℝ}
    (h : IsSamplingFrame S A B) {f fhat : H} {y : F} {δ : ℝ} (hf : ‖S f - y‖ ≤ δ)
    (hfhat : ‖S fhat - y‖ ≤ δ) : ‖fhat - f‖ ≤ 2 * δ / √A := by
  refine (samplingFrame_stability h fhat f).trans ?_
  have hsA : 0 < √A := Real.sqrt_pos.mpr h.1
  gcongr
  calc ‖S fhat - S f‖ = ‖(S fhat - y) - (S f - y)‖ := by congr 1; abel
    _ ≤ ‖S fhat - y‖ + ‖S f - y‖ := norm_sub_le _ _
    _ ≤ 2 * δ := by linarith

/-- **Frame perturbation**: if `‖S' f - S f‖ ≤ ε ‖f‖` with `0 ≤ ε < √A`, then `S'` is a frame
with bounds `(√A - ε)²` and `(√B + ε)²`. -/
theorem isSamplingFrame_of_perturbation {S S' : H →L[ℂ] F} {A B ε : ℝ}
    (h : IsSamplingFrame S A B) (hε0 : 0 ≤ ε) (hε : ε < √A)
    (hS' : ∀ f, ‖S' f - S f‖ ≤ ε * ‖f‖) :
    IsSamplingFrame S' ((√A - ε) ^ 2) ((√B + ε) ^ 2) := by
  have hB : 0 ≤ B := h.1.le.trans h.2.1
  have hAB : √A ≤ √B := Real.sqrt_le_sqrt h.2.1
  refine ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg A], fun f => ⟨?_, ?_⟩⟩
  · have hlow : (√A - ε) * ‖f‖ ≤ ‖S' f‖ := by
      have h1 := h.sqrt_mul_norm_le f
      have h2 := hS' f
      have h3 : ‖S f‖ - ‖S' f‖ ≤ ‖S' f - S f‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      nlinarith
    have hpos : 0 ≤ (√A - ε) * ‖f‖ := mul_nonneg (by linarith) (norm_nonneg _)
    calc (√A - ε) ^ 2 * ‖f‖ ^ 2 = ((√A - ε) * ‖f‖) ^ 2 := by ring
      _ ≤ ‖S' f‖ ^ 2 := pow_le_pow_left₀ hpos hlow 2
  · have hup : ‖S' f‖ ≤ (√B + ε) * ‖f‖ := by
      have h1 : ‖S f‖ ≤ √B * ‖f‖ :=
        (S.le_opNorm f).trans (mul_le_mul_of_nonneg_right h.norm_le (norm_nonneg _))
      have h2 := hS' f
      have h3 : ‖S' f‖ ≤ ‖S' f - S f‖ + ‖S f‖ := by
        calc ‖S' f‖ = ‖(S' f - S f) + S f‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      nlinarith
    calc ‖S' f‖ ^ 2 ≤ ((√B + ε) * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hup 2
      _ = (√B + ε) ^ 2 * ‖f‖ ^ 2 := by ring

/-- **No frame from finitely many samples on an infinite-dimensional space.** -/
theorem not_isSamplingFrame_of_infinite_dimensional [FiniteDimensional ℂ F]
    (hH : ¬ FiniteDimensional ℂ H) (S : H →L[ℂ] F) (A B : ℝ) : ¬ IsSamplingFrame S A B := by
  intro h
  exact hH (Module.Finite.of_injective (S : H →ₗ[ℂ] F) (samplingFrame_injective h))

variable [CompleteSpace H] [CompleteSpace F]

/-- The frame operator `S† S` has quadratic form `‖S f‖²`. -/
theorem re_inner_frameOp (S : H →L[ℂ] F) (f : H) :
    RCLike.re ⟪f, ContinuousLinearMap.adjoint S (S f)⟫_ℂ = ‖S f‖ ^ 2 := by
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem IsSamplingFrame.norm_adjoint_apply_le {S : H →L[ℂ] F} {A B : ℝ}
    (h : IsSamplingFrame S A B) (y : F) : ‖ContinuousLinearMap.adjoint S y‖ ≤ √B * ‖y‖ := by
  calc ‖ContinuousLinearMap.adjoint S y‖ ≤ ‖ContinuousLinearMap.adjoint S‖ * ‖y‖ :=
        (ContinuousLinearMap.adjoint S).le_opNorm y
    _ = ‖S‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ √B * ‖y‖ := mul_le_mul_of_nonneg_right h.norm_le (norm_nonneg _)

/-- `‖S† S e‖² ≤ B ‖S e‖²`. -/
theorem IsSamplingFrame.norm_frameOp_sq_le {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B)
    (e : H) : ‖ContinuousLinearMap.adjoint S (S e)‖ ^ 2 ≤ B * ‖S e‖ ^ 2 := by
  have hB : 0 ≤ B := h.1.le.trans h.2.1
  have := h.norm_adjoint_apply_le (S e)
  calc ‖ContinuousLinearMap.adjoint S (S e)‖ ^ 2 ≤ (√B * ‖S e‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = B * ‖S e‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]

/-- **Neumann factor of one frame (Landweber) step**: `‖e - B⁻¹ S† S e‖ ≤ √(1 - A/B) ‖e‖`. -/
theorem norm_landweberStep_le {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B) (e : H) :
    ‖e - ((B⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint S (S e)‖ ≤ √(1 - A / B) * ‖e‖ := by
  have hA := h.1
  have hB : 0 < B := hA.trans_le h.2.1
  set g := ContinuousLinearMap.adjoint S (S e)
  have hsq : ‖e - ((B⁻¹ : ℝ) : ℂ) • g‖ ^ 2 ≤ (1 - A / B) * ‖e‖ ^ 2 := by
    have hre : (⟪e, g⟫_ℂ).re = ‖S e‖ ^ 2 := re_inner_frameOp S e
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, RCLike.re_to_complex,
      Complex.re_ofReal_mul, hre]
    have hg := h.norm_frameOp_sq_le e
    have hlow := (h.2.2 e).1
    have hn : ‖((B⁻¹ : ℝ) : ℂ)‖ = B⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    rw [hn, mul_pow]
    have hB2 : B⁻¹ ^ 2 * ‖g‖ ^ 2 ≤ B⁻¹ * ‖S e‖ ^ 2 := by
      calc B⁻¹ ^ 2 * ‖g‖ ^ 2 ≤ B⁻¹ ^ 2 * (B * ‖S e‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = B⁻¹ * ‖S e‖ ^ 2 := by field_simp
    have hAB : A / B * ‖e‖ ^ 2 ≤ B⁻¹ * ‖S e‖ ^ 2 := by
      rw [div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hB.le)
    nlinarith
  have h1 : 0 ≤ 1 - A / B := by
    rw [sub_nonneg, div_le_one hB]; exact h.2.1
  rw [← Real.sqrt_sq (norm_nonneg (e - _)), ← Real.sqrt_sq (norm_nonneg e), ← Real.sqrt_mul h1]
  exact Real.sqrt_le_sqrt hsq

omit [CompleteSpace H] [CompleteSpace F] in
/-- The Neumann factor `q = √(1 - A/B)` is `< 1` and `≥ 0`. -/
theorem neumannFactor_lt_one {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B) :
    0 ≤ √(1 - A / B) ∧ √(1 - A / B) < 1 := by
  have hB : 0 < B := h.1.trans_le h.2.1
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow]
  have : 0 < A / B := div_pos h.1 hB
  linarith

/-- The Neumann (Landweber) frame iteration `f₀ = 0`, `fₙ₊₁ = fₙ + B⁻¹ S† (y - S fₙ)`. -/
def landweberIter (S : H →L[ℂ] F) (B : ℝ) (y : F) : ℕ → H
  | 0 => 0
  | n + 1 => landweberIter S B y n +
      ((B⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint S (y - S (landweberIter S B y n))

/-- **Frame reconstruction with noise**: from `y = S f + ε`,
`‖fₙ - f‖ ≤ qⁿ ‖f‖ + ‖ε‖ / (√B (1 - q))`, `q = √(1 - A/B)`. -/
theorem norm_landweberIter_sub_le {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B)
    (f : H) (ε : F) (n : ℕ) :
    ‖landweberIter S B (S f + ε) n - f‖ ≤
      √(1 - A / B) ^ n * ‖f‖ + ‖ε‖ / (√B * (1 - √(1 - A / B))) := by
  have hB : 0 < B := h.1.trans_le h.2.1
  obtain ⟨hq0, hq1⟩ := neumannFactor_lt_one h
  set q := √(1 - A / B)
  have hsB : 0 < √B := Real.sqrt_pos.mpr hB
  set D := ‖ε‖ / √B
  have hD : 0 ≤ D := div_nonneg (norm_nonneg _) hsB.le
  have hstep : ∀ m, ‖landweberIter S B (S f + ε) (m + 1) - f‖ ≤
      q * ‖landweberIter S B (S f + ε) m - f‖ + D := by
    intro m
    set u := landweberIter S B (S f + ε) m
    have hrw : landweberIter S B (S f + ε) (m + 1) - f =
        ((u - f) - ((B⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint S (S (u - f))) +
          ((B⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint S ε := by
      simp only [landweberIter, u, map_sub, map_add, smul_sub, smul_add]
      abel
    rw [hrw]
    refine (norm_add_le _ _).trans (add_le_add (norm_landweberStep_le h _) ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    calc B⁻¹ * ‖ContinuousLinearMap.adjoint S ε‖ ≤ B⁻¹ * (√B * ‖ε‖) :=
          mul_le_mul_of_nonneg_left (h.norm_adjoint_apply_le ε) (inv_nonneg.mpr hB.le)
      _ = D := by
          simp only [D]
          have hsq : √B * √B = B := Real.mul_self_sqrt hB.le
          conv_lhs => rw [← hsq]
          field_simp
          rw [Real.sqrt_sq hsB.le]
  have h1q : 0 < 1 - q := by linarith
  have hgoal : ‖ε‖ / (√B * (1 - q)) = D / (1 - q) := by simp only [D]; rw [div_div]
  rw [hgoal]
  induction n with
  | zero => simp [landweberIter, div_nonneg hD h1q.le]
  | succ m ih =>
    refine (hstep m).trans ?_
    calc q * ‖landweberIter S B (S f + ε) m - f‖ + D ≤
          q * (q ^ m * ‖f‖ + D / (1 - q)) + D := by gcongr
      _ = q ^ (m + 1) * ‖f‖ + D / (1 - q) := by field_simp; ring

/-- Exact data: the frame iteration converges geometrically, `‖fₙ - f‖ ≤ qⁿ ‖f‖`. -/
theorem norm_landweberIter_exact_le {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B)
    (f : H) (n : ℕ) :
    ‖landweberIter S B (S f) n - f‖ ≤ √(1 - A / B) ^ n * ‖f‖ := by
  simpa using norm_landweberIter_sub_le h f 0 n

/-- Exact-data frame iteration converges to `f`. -/
theorem tendsto_landweberIter {S : H →L[ℂ] F} {A B : ℝ} (h : IsSamplingFrame S A B) (f : H) :
    Filter.Tendsto (landweberIter S B (S f)) Filter.atTop (nhds f) := by
  obtain ⟨hq0, hq1⟩ := neumannFactor_lt_one h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (norm_landweberIter_exact_le h f) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖f‖

end AbstractFrames

/-! ### Section 2: cube trigonometric polynomials and their Fourier samples -/

section CubeFourier

/-- Physical space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The frequency grid `{-M, …, M}³`, indexed by `Fin 3 → Fin (2M+1)`. -/
abbrev Grid (M : ℕ) := Fin 3 → Fin (2 * M + 1)

/-- Integer frequency `m - M ∈ {-M, …, M}³` of a grid index. -/
def gridFreq {M : ℕ} (m : Grid M) (i : Fin 3) : ℤ := ((m i : ℕ) : ℤ) - M

/-- Lattice node `(m - M) / L ∈ ℝ³`. -/
def gridNode (L : ℝ) {M : ℕ} (m : Grid M) : R3 :=
  WithLp.toLp 2 fun i => (gridFreq m i : ℝ) / L

/-- The cube `Q_L = (-L/2, L/2]³`. -/
def cube (L : ℝ) : Set R3 := {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)}

/-- Fourier sample `∫ e^{-2πi⟨x, ξ⟩} f(x) dx` (Mathlib's convention, see
`fourierSample_eq_fourier`). -/
def fourierSample (f : R3 → ℂ) (ξ : R3) : ℂ :=
  ∫ x, cexp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * I) * f x

open FourierTransform in
/-- `fourierSample` is Mathlib's Fourier transform `𝓕`. -/
theorem fourierSample_eq_fourier (f : R3 → ℂ) (ξ : R3) : fourierSample f ξ = 𝓕 f ξ := by
  rw [Real.fourier_eq']; rfl

/-- Degree-`M` trigonometric polynomial on the cube, zero outside:
`∑ₘ cₘ e^{2πi⟨x, m / L⟩}` on `Q_L`. -/
def trigPoly (L : ℝ) {M : ℕ} (c : EuclideanSpace ℂ (Grid M)) (x : R3) : ℂ :=
  (cube L).indicator (fun x => ∑ m, c m * cexp (↑(2 * π * ⟪x, gridNode L m⟫_ℝ) * I)) x

/-- `∫_{Q_L} e^{2πi⟨x, w⟩} dx`. -/
def cubeChar (L : ℝ) (w : R3) : ℂ := ∫ x in cube L, cexp (↑(2 * π * ⟪x, w⟫_ℝ) * I)

theorem measurableSet_cube (L : ℝ) : MeasurableSet (cube L) := by
  have : cube L = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2)) := by
    ext x; simp [cube]
  rw [this]
  exact (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem norm_le_of_mem_cube {L : ℝ} {x : R3} (hx : x ∈ cube L) : ‖x‖ ≤ √3 * (L / 2) := by
  have hL : 0 ≤ L := by
    have := hx 0; simp only [Set.mem_Ioc] at this; linarith
  rw [EuclideanSpace.norm_eq, show √3 * (L / 2) = √(3 * (L / 2) ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]]
  refine Real.sqrt_le_sqrt ?_
  have hi : ∀ i, ‖x i‖ ^ 2 ≤ (L / 2) ^ 2 := by
    intro i
    have := hx i; simp only [Set.mem_Ioc] at this
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  calc ∑ i, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = 3 * (L / 2) ^ 2 := by simp

theorem volume_cube {L : ℝ} (hL : 0 ≤ L) : volume (cube L) = ENNReal.ofReal (L ^ 3) := by
  have : cube L = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2)) := by
    ext x; simp [cube]
  rw [this, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show L / 2 - -L / 2 = L by ring, ENNReal.ofReal_pow hL]

theorem volume_cube_lt_top (L : ℝ) : volume (cube L) < ⊤ := by
  rcases le_or_gt 0 L with hL | hL
  · rw [volume_cube hL]; exact ENNReal.ofReal_lt_top
  · have : cube L = ∅ := by
      ext x; simp only [cube, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; have := h 0; simp only [Set.mem_Ioc] at this; linarith
    simp [this]

theorem integrableOn_phase_cube (L : ℝ) (w : R3) (c : ℝ) :
    IntegrableOn (fun x : R3 => cexp (↑(c * ⟪x, w⟫_ℝ) * I)) (cube L) := by
  refine Measure.integrableOn_of_bounded (M := 1) (volume_cube_lt_top L).ne ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · exact Filter.Eventually.of_forall fun x => by rw [norm_exp_ofReal_mul_I]

/-- One-dimensional orthogonality: `∫_{-L/2}^{L/2} e^{2πi t v / L} dt = L·[v = 0]`. -/
theorem integral_phase_Ioc {L : ℝ} (hL : 0 < L) (v : ℤ) :
    ∫ t in Set.Ioc (-L / 2) (L / 2), cexp (↑(2 * π * (t * ((v : ℝ) / L))) * I) =
      if v = 0 then (L : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hv
  · subst hv; simp; ring
  · set c : ℂ := 2 * π * ((v : ℂ) / L) * I
    have hc : c ≠ 0 := by
      simp only [c]
      have : (v : ℂ) ≠ 0 := by exact_mod_cast hv
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp_all
    have hfun : (fun t : ℝ => cexp (↑(2 * π * (t * ((v : ℝ) / L))) * I)) =
        fun t : ℝ => cexp (c * t) := by
      funext t; congr 1; simp only [c]; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero]
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have h2 : c * ↑(L / 2) = c * ↑(-L / 2) + v * (2 * π * I) := by
      simp only [c]; push_cast; field_simp; ring
    rw [h2, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- `∫_{Q_L} e^{2πi⟨x, w⟩} dx` factors over the three coordinates. -/
theorem cubeChar_eq_prod (L : ℝ) (w : R3) :
    cubeChar L w = ∏ i, ∫ t in Set.Ioc (-L / 2) (L / 2), cexp (↑(2 * π * (t * w i)) * I) := by
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹' cube L =
      Set.univ.pi fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2) := by
    ext x; simp [cube]
  have hint : ∀ x : Fin 3 → ℝ, cexp (↑(2 * π * ⟪WithLp.toLp 2 x, w⟫_ℝ) * I) =
      ∏ i, cexp (↑(2 * π * (x i * w i)) * I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold cubeChar
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding _ _, hpre, volume_pi,
    Measure.restrict_pi_pi]
  simp_rw [hint]
  exact integral_fintype_prod_eq_prod (μ := fun _ => volume.restrict (Set.Ioc (-L / 2) (L / 2)))
    (fun i t => cexp (↑(2 * π * (t * w i)) * I))

theorem gridNode_sub_apply (L : ℝ) {M : ℕ} (m n : Grid M) (i : Fin 3) :
    (gridNode L m - gridNode L n) i = ((gridFreq m i - gridFreq n i : ℤ) : ℝ) / L := by
  simp [gridNode]; ring

theorem gridFreq_eq_iff {M : ℕ} (m n : Grid M) : (∀ i, gridFreq m i = gridFreq n i) ↔ m = n := by
  constructor
  · intro h; funext i; have := h i; simp only [gridFreq, sub_left_inj, Nat.cast_inj] at this
    exact Fin.ext this
  · rintro rfl i; rfl

/-- **Lattice orthogonality**: `∫_{Q_L} e^{2πi⟨x, (m - n)/L⟩} dx = L³ · [m = n]`. -/
theorem cubeChar_gridNode_sub {L : ℝ} (hL : 0 < L) {M : ℕ} (m n : Grid M) :
    cubeChar L (gridNode L m - gridNode L n) = if m = n then (L : ℂ) ^ 3 else 0 := by
  rw [cubeChar_eq_prod]
  simp_rw [gridNode_sub_apply, integral_phase_Ioc hL, Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sub_eq_zero]
  rw [if_congr (gridFreq_eq_iff m n) rfl rfl]

theorem phase_mul_phase (a b : ℝ) :
    cexp (↑a * I) * cexp (↑b * I) = cexp (↑(a + b) * I) := by
  rw [← Complex.exp_add]; push_cast; ring_nf

/-- **Fourier samples of a cube trigonometric polynomial**:
`𝓕(trigPoly c)(ξ) = ∑ₘ cₘ ∫_{Q_L} e^{2πi⟨x, m/L - ξ⟩} dx`. -/
theorem fourierSample_trigPoly (L : ℝ) {M : ℕ} (c : EuclideanSpace ℂ (Grid M)) (ξ : R3) :
    fourierSample (trigPoly L c) ξ = ∑ m, c m * cubeChar L (gridNode L m - ξ) := by
  have hpt : ∀ x, cexp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * I) * trigPoly L c x = (cube L).indicator
      (fun x => ∑ m, c m * cexp (↑(2 * π * ⟪x, gridNode L m - ξ⟫_ℝ) * I)) x := by
    intro x
    by_cases hx : x ∈ cube L
    · simp only [trigPoly, Set.indicator_of_mem hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_left_comm, phase_mul_phase, inner_sub_right]; ring_nf
    · simp [trigPoly, Set.indicator_of_notMem hx]
  unfold fourierSample
  simp_rw [hpt]
  rw [integral_indicator (measurableSet_cube L), integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]; rfl
  · intro m _
    exact (integrableOn_phase_cube L _ (2 * π)).const_mul _

/-- **Uniform lattice sampling is exact**: `𝓕(trigPoly c)(n / L) = L³ cₙ`. -/
theorem fourierSample_trigPoly_gridNode {L : ℝ} (hL : 0 < L) {M : ℕ}
    (c : EuclideanSpace ℂ (Grid M)) (n : Grid M) :
    fourierSample (trigPoly L c) (gridNode L n) = (L : ℂ) ^ 3 * c n := by
  rw [fourierSample_trigPoly]
  simp_rw [cubeChar_gridNode_sub hL, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem norm_phase_sub_phase_le (a b : ℝ) : ‖cexp (↑a * I) - cexp (↑b * I)‖ ≤ |a - b| := by
  have : cexp (↑a * I) - cexp (↑b * I) = cexp (↑b * I) * (cexp (I * ↑(a - b)) - 1) := by
    rw [mul_sub, mul_one, mul_comm I, phase_mul_phase]; ring_nf
  rw [this, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem measureReal_cube {L : ℝ} (hL : 0 ≤ L) : volume.real (cube L) = L ^ 3 := by
  rw [measureReal_def, volume_cube hL, ENNReal.toReal_ofReal (by positivity)]

/-- Node-Lipschitz bound of the cube character: `≤ π √3 L⁴ ‖w - w'‖`. -/
theorem norm_cubeChar_sub_le {L : ℝ} (hL : 0 ≤ L) (w w' : R3) :
    ‖cubeChar L w - cubeChar L w'‖ ≤ π * √3 * L ^ 4 * ‖w - w'‖ := by
  unfold cubeChar
  rw [← integral_sub (integrableOn_phase_cube L w (2 * π)) (integrableOn_phase_cube L w' (2 * π))]
  have hb : ∀ x ∈ cube L, ‖cexp (↑(2 * π * ⟪x, w⟫_ℝ) * I) - cexp (↑(2 * π * ⟪x, w'⟫_ℝ) * I)‖ ≤
      π * √3 * L * ‖w - w'‖ := by
    intro x hx
    refine (norm_phase_sub_phase_le _ _).trans ?_
    rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos (by positivity)]
    have h1 := abs_real_inner_le_norm x (w - w')
    have h2 := norm_le_of_mem_cube hx
    have h3 : ‖x‖ * ‖w - w'‖ ≤ √3 * (L / 2) * ‖w - w'‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    nlinarith [Real.pi_pos]
  refine (norm_setIntegral_le_of_norm_le_const (volume_cube_lt_top L) hb).trans ?_
  rw [measureReal_cube hL]
  ring_nf; rfl

/-- `∑ₘ ‖cₘ‖ ≤ √N ‖c‖`. -/
theorem sum_norm_le_sqrt_card_mul {ι : Type*} [Fintype ι] (c : EuclideanSpace ℂ ι) :
    ∑ m, ‖c m‖ ≤ √(Fintype.card ι) * ‖c‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) fun m => ‖c m‖
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le h

/-- **Node perturbation of the Fourier samples**:
`|𝓕f(ξ) - 𝓕f(ξ')| ≤ π √3 L⁴ ‖ξ - ξ'‖ ∑ₘ ‖cₘ‖` for `f = trigPoly c`. -/
theorem norm_sub_fourierSample_trigPoly_le {L : ℝ} (hL : 0 ≤ L) {M : ℕ}
    (c : EuclideanSpace ℂ (Grid M)) (ξ ξ' : R3) :
    ‖fourierSample (trigPoly L c) ξ - fourierSample (trigPoly L c) ξ'‖ ≤
      π * √3 * L ^ 4 * ‖ξ - ξ'‖ * ∑ m, ‖c m‖ := by
  rw [fourierSample_trigPoly, fourierSample_trigPoly, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← mul_sub, norm_mul]
  have := norm_cubeChar_sub_le hL (gridNode L m - ξ) (gridNode L m - ξ')
  rw [sub_sub_sub_cancel_left, norm_sub_rev ξ' ξ] at this
  nlinarith [norm_nonneg (c m)]

/-- **Parseval on the cube**: `∫ |trigPoly L c|² = L³ ‖c‖²`. -/
theorem integral_normSq_trigPoly {L : ℝ} (hL : 0 < L) {M : ℕ} (c : EuclideanSpace ℂ (Grid M)) :
    ∫ x, ‖trigPoly L c x‖ ^ 2 = L ^ 3 * ‖c‖ ^ 2 := by
  have hpt : ∀ x, ((‖trigPoly L c x‖ ^ 2 : ℝ) : ℂ) = (cube L).indicator (fun x => ∑ n, ∑ m,
      conj (c n) * c m * cexp (↑(2 * π * ⟪x, gridNode L m - gridNode L n⟫_ℝ) * I)) x := by
    intro x
    push_cast
    rw [← Complex.conj_mul']
    by_cases hx : x ∈ cube L
    · simp only [trigPoly, Set.indicator_of_mem hx, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      have hc : conj (cexp (↑(2 * π * ⟪x, gridNode L n⟫_ℝ) * I)) =
          cexp (↑(-(2 * π * ⟪x, gridNode L n⟫_ℝ)) * I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
      rw [map_mul, hc, inner_sub_right]
      calc conj (c n) * cexp (↑(-(2 * π * ⟪x, gridNode L n⟫_ℝ)) * I) *
            (c m * cexp (↑(2 * π * ⟪x, gridNode L m⟫_ℝ) * I)) =
            conj (c n) * c m * (cexp (↑(-(2 * π * ⟪x, gridNode L n⟫_ℝ)) * I) *
              cexp (↑(2 * π * ⟪x, gridNode L m⟫_ℝ) * I)) := by ring
        _ = _ := by
          rw [phase_mul_phase, show -(2 * π * ⟪x, gridNode L n⟫_ℝ) + 2 * π * ⟪x, gridNode L m⟫_ℝ =
            2 * π * (⟪x, gridNode L m⟫_ℝ - ⟪x, gridNode L n⟫_ℝ) by ring]
          push_cast; ring
    · simp [trigPoly, Set.indicator_of_notMem hx]
  have hC : ((∫ x, ‖trigPoly L c x‖ ^ 2 : ℝ) : ℂ) = ((L ^ 3 * ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_indicator (measurableSet_cube L), integral_finsetSum]
    · simp_rw [fun n => integral_finsetSum (s := Finset.univ) (μ := volume.restrict (cube L))
        (f := fun m x => conj (c n) * c m *
          cexp (↑(2 * π * ⟪x, gridNode L m - gridNode L n⟫_ℝ) * I))
        (fun m _ => (integrableOn_phase_cube L _ (2 * π)).const_mul _)]
      rw [Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
        integral_const_mul (μ := volume.restrict (cube L)) _ _]
      change ∑ n, ∑ m, conj (c n) * c m * cubeChar L (gridNode L m - gridNode L n) = _
      simp_rw [cubeChar_gridNode_sub hL, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.conj_mul']
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    · intro n _
      exact integrable_finsetSum _ fun m _ => (integrableOn_phase_cube L _ (2 * π)).const_mul _
  exact_mod_cast hC

/-- The sampling operator `c ↦ (𝓕(trigPoly L c)(ξₙ))ₙ` at nodes `ξ : Grid M → ℝ³` (one sample
per grid index), written through its matrix `cubeChar L (m / L - ξₙ)`. -/
def sampleOp (L : ℝ) {M : ℕ} (ξ : Grid M → R3) :
    EuclideanSpace ℂ (Grid M) →L[ℂ] EuclideanSpace ℂ (Grid M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => WithLp.toLp 2 fun n => ∑ m, cubeChar L (gridNode L m - ξ n) * c m
      map_add' := fun a b => by
        ext n; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        ext n; simp [Finset.mul_sum, mul_left_comm] }

/-- `sampleOp` returns the Fourier samples of the cube trigonometric polynomial. -/
theorem sampleOp_apply (L : ℝ) {M : ℕ} (ξ : Grid M → R3) (c : EuclideanSpace ℂ (Grid M))
    (n : Grid M) : sampleOp L ξ c n = fourierSample (trigPoly L c) (ξ n) := by
  rw [fourierSample_trigPoly]
  change ∑ m, cubeChar L (gridNode L m - ξ n) * c m = _
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem card_grid (M : ℕ) : (Fintype.card (Grid M) : ℝ) = (2 * M + 1 : ℝ) ^ 3 := by
  simp

/-- **Uniform lattice sampling is a tight frame**: `‖S c‖² = L⁶ ‖c‖²`. -/
theorem isSamplingFrame_gridNode {L : ℝ} (hL : 0 < L) (M : ℕ) :
    IsSamplingFrame (sampleOp L (gridNode L (M := M))) (L ^ 6) (L ^ 6) := by
  have hS : ∀ c, sampleOp L (gridNode L (M := M)) c = ((L : ℂ) ^ 3) • c := by
    intro c; ext n
    rw [sampleOp_apply, fourierSample_trigPoly_gridNode hL]; simp
  refine ⟨by positivity, le_rfl, fun c => ?_⟩
  rw [hS, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le]
  constructor <;> nlinarith [sq_nonneg (‖c‖)]

/-- Operator-level jitter bound: `‖S_ξ c - S_{grid} c‖ ≤ π √3 L⁴ δ N ‖c‖`. -/
theorem norm_sampleOp_sub_le {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) {M : ℕ} {ξ : Grid M → R3}
    (hξ : ∀ n, ‖ξ n - gridNode L n‖ ≤ δ) (c : EuclideanSpace ℂ (Grid M)) :
    ‖sampleOp L ξ c - sampleOp L (gridNode L) c‖ ≤
      π * √3 * L ^ 4 * δ * Fintype.card (Grid M) * ‖c‖ := by
  set N : ℝ := ((Fintype.card (Grid M) : ℕ) : ℝ)
  set E := π * √3 * L ^ 4 * δ * (√N * ‖c‖)
  have hE : 0 ≤ E := by positivity
  have hent : ∀ n, ‖(sampleOp L ξ c - sampleOp L (gridNode L) c) n‖ ≤ E := by
    intro n
    rw [PiLp.sub_apply, sampleOp_apply, sampleOp_apply]
    refine (norm_sub_fourierSample_trigPoly_le hL c _ _).trans ?_
    have h1 := sum_norm_le_sqrt_card_mul c
    have h2 := hξ n
    have hK : 0 ≤ π * √3 * L ^ 4 := by positivity
    simp only [E]
    gcongr
  rw [EuclideanSpace.norm_eq]
  calc √(∑ n, ‖(sampleOp L ξ c - sampleOp L (gridNode L) c) n‖ ^ 2) ≤ √(∑ _n : Grid M, E ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hent n) 2)
    _ = √N * E := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq hE]
    _ = π * √3 * L ^ 4 * δ * N * ‖c‖ := by
        simp only [E]
        have : √N * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
        linear_combination (π * √3 * L ^ 4 * δ * ‖c‖) * this

/-- **Jittered non-uniform Fourier sampling is a frame**: if every node is within `δ` of its
lattice node `n / L` and `ε = π √3 L⁴ δ N < L³` (`N = (2M+1)³`), the Fourier samples
`(𝓕(trigPoly c)(ξₙ))ₙ` form a frame with bounds `(L³ - ε)²` and `(L³ + ε)²`. -/
theorem jittered_isSamplingFrame {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) {M : ℕ} {ξ : Grid M → R3}
    (hξ : ∀ n, ‖ξ n - gridNode L n‖ ≤ δ)
    (hsmall : π * √3 * L ^ 4 * δ * (2 * M + 1 : ℝ) ^ 3 < L ^ 3) :
    IsSamplingFrame (sampleOp L ξ) ((L ^ 3 - π * √3 * L ^ 4 * δ * (2 * M + 1 : ℝ) ^ 3) ^ 2)
      ((L ^ 3 + π * √3 * L ^ 4 * δ * (2 * M + 1 : ℝ) ^ 3) ^ 2) := by
  have hsq : √(L ^ 6) = L ^ 3 := by
    rw [show L ^ 6 = (L ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h := isSamplingFrame_of_perturbation (isSamplingFrame_gridNode hL M)
    (ε := π * √3 * L ^ 4 * δ * (2 * M + 1 : ℝ) ^ 3) (by positivity) (by rw [hsq]; exact hsmall)
    (fun c => by rw [← card_grid]; exact norm_sampleOp_sub_le hL.le hδ hξ c)
  rwa [hsq] at h

end CubeFourier

/-! ### Section 3: Ewald-ball realisation, Born data and the capstone -/

section EwaldBorn

/-- First-order Born far field at wavenumber `k`, observation `ω`, incidence `θ`:
`(k² / 4π) ∫ e^{-ik⟨y, ω - θ⟩} η(y) dy`. -/
def bornFarField (k : ℝ) (η : R3 → ℂ) (ω θ : R3) : ℂ :=
  ((k ^ 2 / (4 * π) : ℝ) : ℂ) * ∫ y, cexp (↑(-k * ⟪y, ω - θ⟫_ℝ) * I) * η y

/-- The Ewald node of a Born measurement: `(k / 2π)(ω - θ)`. -/
def ewaldNode (k : ℝ) (ω θ : R3) : R3 := (k / (2 * π)) • (ω - θ)

/-- **Fourier diffraction identity**: the Born far field is the Fourier sample at the Ewald node,
`u^∞_B(ω, θ) = (k² / 4π) · 𝓕η((k / 2π)(ω - θ))`. -/
theorem bornFarField_eq_fourierSample (k : ℝ) (η : R3 → ℂ) (ω θ : R3) :
    bornFarField k η ω θ = ((k ^ 2 / (4 * π) : ℝ) : ℂ) * fourierSample η (ewaldNode k ω θ) := by
  unfold bornFarField fourierSample ewaldNode
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [real_inner_smul_right]
  congr 3
  field_simp [Real.pi_ne_zero]

/-- **Ewald-ball realisation**: every `ξ` with `‖ξ‖ ≤ k / π` is the Ewald node `(k / 2π)(ω - θ)`
of some pair of unit directions. -/
theorem exists_ewald_realisation {k : ℝ} (hk : 0 < k) {ξ : R3} (hξ : ‖ξ‖ ≤ k / π) :
    ∃ ω θ : R3, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧ ewaldNode k ω θ = ξ := by
  have h2 : ‖(2 * π) • ξ‖ ≤ 2 * k := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := (le_div_iff₀ Real.pi_pos).mp hξ
    nlinarith
  obtain ⟨ω, θ, hω, hθ, he⟩ :=
    MathlibExt.Analysis.Scattering.InverseBornSeries.ewald_ball_coverage (d := 3) (by norm_num)
      hk h2
  refine ⟨ω, θ, hω, hθ, ?_⟩
  unfold ewaldNode
  rw [div_eq_mul_inv, mul_comm, ← smul_smul, he, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

/-- The lattice `{-M, …, M}³ / L` lies in the closed ball of radius `√3 M / L`. -/
theorem norm_gridNode_le {L : ℝ} (hL : 0 < L) {M : ℕ} (m : Grid M) :
    ‖gridNode L m‖ ≤ √3 * M / L := by
  have hi : ∀ i, ‖(gridNode L m) i‖ ^ 2 ≤ (M / L) ^ 2 := by
    intro i
    have hm := (m i).isLt
    simp only [gridNode, PiLp.toLp_apply, gridFreq, Real.norm_eq_abs, sq_abs, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    have : ((m i : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast Nat.lt_succ_iff.mp hm
    nlinarith [mul_nonneg (Nat.cast_nonneg (m i : ℕ) : (0 : ℝ) ≤ ((m i : ℕ) : ℝ))
      (sub_nonneg.mpr this)]
  rw [EuclideanSpace.norm_eq, show √3 * M / L = √(3 * (M / L) ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(gridNode L m).ofLp i‖ ^ 2 ≤ ∑ _i : Fin 3, (M / L) ^ 2 :=
        Finset.sum_le_sum fun i _ => hi i
    _ = 3 * (M / L) ^ 2 := by simp

/-- **Aligned witness**: for every `k ≥ π √3 M / L` each lattice node is realised exactly by a
Born measurement at wavenumber `k` (so the capstone holds with `δ = 0`). -/
theorem exists_aligned_ewald_samples {L k : ℝ} (hL : 0 < L) (hk : 0 < k) {M : ℕ}
    (hEw : √3 * M / L ≤ k / π) :
    ∃ ω θ : Grid M → R3, (∀ n, ‖ω n‖ = 1 ∧ ‖θ n‖ = 1) ∧
      ∀ n, ewaldNode k (ω n) (θ n) = gridNode L n := by
  choose ω θ hω hθ he using fun n : Grid M =>
    exists_ewald_realisation hk ((norm_gridNode_le hL n).trans hEw)
  exact ⟨ω, θ, fun n => ⟨hω n, hθ n⟩, he⟩

/-- Normalised Born data `(4π / kₙ²) u^∞_B(ωₙ, θₙ)` of a degree-`M` cube contrast, one
measurement per grid index, each with its own wavenumber and angle pair. -/
def bornSampleData (L : ℝ) {M : ℕ} (k : Grid M → ℝ) (ω θ : Grid M → R3)
    (c : EuclideanSpace ℂ (Grid M)) : EuclideanSpace ℂ (Grid M) :=
  WithLp.toLp 2 fun n => ((4 * π / k n ^ 2 : ℝ) : ℂ) * bornFarField (k n) (trigPoly L c) (ω n) (θ n)

theorem bornSampleData_eq_sampleOp (L : ℝ) {M : ℕ} {k : Grid M → ℝ} (hk : ∀ n, 0 < k n)
    (ω θ : Grid M → R3) (c : EuclideanSpace ℂ (Grid M)) :
    bornSampleData L k ω θ c = sampleOp L (fun n => ewaldNode (k n) (ω n) (θ n)) c := by
  ext n
  rw [sampleOp_apply]
  simp only [bornSampleData, PiLp.toLp_apply, bornFarField_eq_fourierSample, ← mul_assoc]
  have hkn := (hk n).ne'
  have : ((4 * π / k n ^ 2 : ℝ) : ℂ) * ((k n ^ 2 / (4 * π) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_comm (4 * π), div_self (by positivity),
      Complex.ofReal_one]
  rw [this, one_mul]

/-- **Non-uniform Fourier sampling tomography in `ℝ³` (capstone).** Irregular Born measurements
`(kₙ, ωₙ, θₙ)` (per-sample wavenumber and angle pair, unit directions) whose Ewald nodes
`(kₙ / 2π)(ωₙ - θₙ)` lie within `δ` of the lattice nodes `n / L`, with
`ε = π √3 L⁴ δ N < L³` (`N = (2M+1)³`), determine every degree-`M` cube contrast
`η = trigPoly L c`:
1. the normalised Born data are the Fourier samples, `S c`, and `S` is a frame with bounds
   `A = (L³ - ε)²`, `B = (L³ + ε)²`;
2. function-level frame bounds `(A / L³) ∫ |η|² ≤ ∑ₙ |dataₙ|² ≤ (B / L³) ∫ |η|²`;
3. Lipschitz stability `‖c - c'‖ ≤ ‖S c - S c'‖ / (L³ - ε)`;
4. the Neumann frame iteration from noisy data `S c + e` satisfies
   `‖fₙ - c‖ ≤ qⁿ ‖c‖ + ‖e‖ / (√B (1 - q))`, `q = √(1 - A / B) < 1`. -/
theorem nonUniform_fourier_sampling_tomography_3D {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) {M : ℕ}
    {k : Grid M → ℝ} (hk : ∀ n, 0 < k n) {ω θ : Grid M → R3}
    (hnode : ∀ n, ‖ewaldNode (k n) (ω n) (θ n) - gridNode L n‖ ≤ δ)
    (hsmall : π * √3 * L ^ 4 * δ * (2 * M + 1 : ℝ) ^ 3 < L ^ 3) :
    let ε := π * √3 * L ^ 4 * δ * (2 * M + 1 : ℝ) ^ 3
    let S := sampleOp L (fun n => ewaldNode (k n) (ω n) (θ n))
    (∀ c, bornSampleData L k ω θ c = S c) ∧
    IsSamplingFrame S ((L ^ 3 - ε) ^ 2) ((L ^ 3 + ε) ^ 2) ∧
    (∀ c, (L ^ 3 - ε) ^ 2 / L ^ 3 * ∫ x, ‖trigPoly L c x‖ ^ 2 ≤ ‖bornSampleData L k ω θ c‖ ^ 2 ∧
      ‖bornSampleData L k ω θ c‖ ^ 2 ≤ (L ^ 3 + ε) ^ 2 / L ^ 3 * ∫ x, ‖trigPoly L c x‖ ^ 2) ∧
    (∀ c c', ‖c - c'‖ ≤ ‖S c - S c'‖ / (L ^ 3 - ε)) ∧
    (∀ c e (j : ℕ), ‖landweberIter S ((L ^ 3 + ε) ^ 2) (S c + e) j - c‖ ≤
      √(1 - (L ^ 3 - ε) ^ 2 / (L ^ 3 + ε) ^ 2) ^ j * ‖c‖ +
        ‖e‖ / (√((L ^ 3 + ε) ^ 2) * (1 - √(1 - (L ^ 3 - ε) ^ 2 / (L ^ 3 + ε) ^ 2)))) := by
  intro ε S
  have hfr : IsSamplingFrame S ((L ^ 3 - ε) ^ 2) ((L ^ 3 + ε) ^ 2) :=
    jittered_isSamplingFrame hL hδ hnode hsmall
  have hdata : ∀ c, bornSampleData L k ω θ c = S c := bornSampleData_eq_sampleOp L hk ω θ
  have hε : L ^ 3 - ε > 0 := by simp only [ε]; linarith
  refine ⟨hdata, hfr, fun c => ?_, fun c c' => ?_, fun c e j => norm_landweberIter_sub_le hfr c e j⟩
  · rw [integral_normSq_trigPoly hL, hdata]
    have hL3 : (0 : ℝ) < L ^ 3 := by positivity
    obtain ⟨h1, h2⟩ := hfr.2.2 c
    constructor
    · calc (L ^ 3 - ε) ^ 2 / L ^ 3 * (L ^ 3 * ‖c‖ ^ 2) = (L ^ 3 - ε) ^ 2 * ‖c‖ ^ 2 := by
            field_simp
        _ ≤ ‖S c‖ ^ 2 := h1
    · calc ‖S c‖ ^ 2 ≤ (L ^ 3 + ε) ^ 2 * ‖c‖ ^ 2 := h2
        _ = (L ^ 3 + ε) ^ 2 / L ^ 3 * (L ^ 3 * ‖c‖ ^ 2) := by field_simp
  · have := samplingFrame_stability hfr c c'
    rwa [Real.sqrt_sq hε.le] at this

end EwaldBorn

end MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D
