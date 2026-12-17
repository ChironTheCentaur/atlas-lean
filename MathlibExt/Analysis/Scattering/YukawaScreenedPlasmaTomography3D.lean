/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Yukawa Screened-Plasma Tomography in `ℝ³`

Static (Debye–Hückel) screening in a plasma or electrolyte: the electrostatic potential of a test
charge solves the **screened Poisson equation** `(-Δ + μ²) u = δ`, where `μ = 1 / λ_D` is the
inverse Debye length. The fundamental solution is the Yukawa kernel
`G_μ(z) = e^{-μ ‖z‖} / (4 π ‖z‖)` (`yukawaGreen3D`, from `HelmholtzPDERadiation`).

## Which operator (fidelity)

* For the **elliptic** operator `-Δ + μ²` the Yukawa kernel is a fundamental solution and nothing
  propagates: there is no far field and no scattering amplitude (`tendsto_mul_norm_yukawaGreen3D`).
* For the **Klein–Gordon** operator at frequency `k`, `Δ + (k² - μ²)`, the mass shell is
  `|p|² = k² - μ²` (`kleinGordon_planeWave_iff`). Above or at threshold (`μ² ≤ k²`) the outgoing
  kernel is the Helmholtz kernel `e^{i k_eff ‖z‖} / (4 π ‖z‖)` with `k_eff = √(k² - μ²)` (at
  threshold the Coulomb kernel); below threshold it is the Yukawa kernel with
  `κ = √(μ² - k²)` and no plane wave exists (`kleinGordonGreen3D`,
  `kleinGordon_fundamental_solution`). The tomography below is about the elliptic, static model.

## Main results

* `yukawa_fundamental_solution`: `∫ G_μ (-Δ φ + μ² φ) = φ(0)` for every Schwartz `φ`.
* `fourier_yukawa`, `integral_yukawaGreen3D`: `𝓕 G_μ (ξ) = (4 π² ‖ξ‖² + μ²)⁻¹`, so the total
  screening charge is `∫ G_μ = μ⁻²`.
* Debye-length recovery: `mu_eq_sqrt_fourier` (closed form from one Fourier sample),
  `mu_eq_of_fourier_eq` (uniqueness), `mu_eq_neg_log_sample` (from one spatial sample),
  `abs_inv_re_sub_sq_le` (Lipschitz stability `|1/Re d - μ²| ≤ 2 μ⁴ δ` of noisy data at `ξ = 0`),
  `debyeLength_eq_sqrt` and `density_eq_of_debye` (Debye–Hückel `μ² = Σ nₛ qₛ² / (ε k_B T)`,
  density from `μ`), `density_noisy_bound`.
* Density-contrast tomography (Born / linearized screened Poisson): with local density
  `n₀ (1 + η)` the local `μ²` is `μ₀² (1 + η)` (`debyeHuckelSq_contrast`). For a point charge at
  `s`, the Born field `u₁ = -μ₀² G_{μ₀} * (η u₀)`, `u₀ = G_{μ₀}(· - s)`, satisfies
  `(-Δ + μ₀²) u₁ = -μ₀² η u₀` in `𝓢'` (`bornScreenedField_distributional`), and the Born data on
  `ℝ³` determine `η` almost everywhere (`born_contrast_ae_eq`).

## Not attacked

Fourier-side closed-form deconvolution of the Born data (needs an `L¹` convolution theorem), Born
remainder bounds and the nonlinear Poisson–Boltzmann inverse problem, partial or boundary data,
dynamic (Vlasov / dielectric) plasma response, and Klein–Gordon scattering amplitudes beyond the
kernel and mass shell.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology Laplacian
open scoped RealInnerProductSpace SchwartzMap ContDiff

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-! ### Section 1: the Yukawa kernel as a fundamental solution of `-Δ + μ²` -/

section Kernel

theorem yukawaGreen3D_eq_dampedGreen3D (μ : ℝ) (z : R3) :
    yukawaGreen3D μ z = dampedGreen3D (μ : ℂ) z := by
  unfold yukawaGreen3D dampedGreen3D
  push_cast
  ring_nf

theorem helmholtzGreen3D_eq_dampedGreen3D (k : ℝ) (z : R3) :
    helmholtzGreen3D k z = dampedGreen3D (-(Complex.I * (k : ℂ))) z := by
  unfold helmholtzGreen3D dampedGreen3D
  ring_nf

/-- **Distributional fundamental solution of the screened Poisson operator:**
`∫ G_μ (Δ φ - μ² φ) = -φ(0)` for every `φ ∈ 𝓢(ℝ³, ℂ)` and `μ > 0`. -/
theorem yukawa_fundamental_solution {μ : ℝ} (hμ : 0 < μ) (φ : 𝓢(R3, ℂ)) :
    ∫ z : R3, yukawaGreen3D μ z * (Δ φ z - (μ : ℂ) ^ 2 * φ z) = -φ 0 := by
  have h := dampedGreenPairing_eq_neg_eval_zero φ (α := (μ : ℂ)) (by simpa using hμ)
  unfold dampedGreenPairing at h
  simp_rw [yukawaGreen3D_eq_dampedGreen3D]
  exact h

/-- The same identity written as `(-Δ + μ²) G_μ = δ₀`. -/
theorem yukawa_screenedPoisson_delta {μ : ℝ} (hμ : 0 < μ) (φ : 𝓢(R3, ℂ)) :
    ∫ z : R3, yukawaGreen3D μ z * (-Δ φ z + (μ : ℂ) ^ 2 * φ z) = φ 0 := by
  have h := yukawa_fundamental_solution hμ φ
  have hneg : (fun z : R3 => yukawaGreen3D μ z * (-Δ φ z + (μ : ℂ) ^ 2 * φ z)) =
      fun z => -(yukawaGreen3D μ z * (Δ φ z - (μ : ℂ) ^ 2 * φ z)) := by
    funext z; ring
  rw [hneg, integral_neg, h, neg_neg]

theorem integrable_yukawaGreen3D {μ : ℝ} (hμ : 0 < μ) :
    Integrable (yukawaGreen3D μ) (volume : Measure R3) :=
  (fourier_yukawaGreen3D hμ 0).1

/-- **Fourier symbol:** `𝓕 G_μ (ξ) = (4 π² ‖ξ‖² + μ²)⁻¹`. -/
theorem fourier_yukawa {μ : ℝ} (hμ : 0 < μ) (ξ : R3) :
    𝓕 (yukawaGreen3D μ) ξ = (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ ^ 2 : ℝ) : ℂ))⁻¹ :=
  (fourier_yukawaGreen3D hμ ξ).2

/-- **Total screening charge:** `∫ G_μ = μ⁻²`. -/
theorem integral_yukawaGreen3D {μ : ℝ} (hμ : 0 < μ) :
    ∫ z : R3, yukawaGreen3D μ z = (((μ ^ 2 : ℝ) : ℂ))⁻¹ := by
  have h := fourier_yukawa hμ 0
  rw [Real.fourier_eq] at h
  simpa using h

theorem yukawaGreen3D_re (μ : ℝ) (z : R3) :
    (yukawaGreen3D μ z).re = Real.exp (-μ * ‖z‖) / (4 * Real.pi * ‖z‖) := by
  unfold yukawaGreen3D
  rw [Complex.ofReal_re]

theorem yukawaGreen3D_im (μ : ℝ) (z : R3) : (yukawaGreen3D μ z).im = 0 := by
  unfold yukawaGreen3D
  rw [Complex.ofReal_im]

theorem norm_yukawaGreen3D (μ : ℝ) (z : R3) :
    ‖yukawaGreen3D μ z‖ = Real.exp (-μ * ‖z‖) / (4 * Real.pi * ‖z‖) := by
  unfold yukawaGreen3D
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem yukawaGreen3D_re_pos (μ : ℝ) {z : R3} (hz : z ≠ 0) : 0 < (yukawaGreen3D μ z).re := by
  rw [yukawaGreen3D_re]
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz
  positivity

theorem yukawaGreen3D_ne_zero (μ : ℝ) {z : R3} (hz : z ≠ 0) : yukawaGreen3D μ z ≠ 0 := by
  intro h
  have := yukawaGreen3D_re_pos μ hz
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

/-- **No far field for screening:** `r ‖G_μ(r e)‖ → 0` as `r → ∞` (`μ > 0`, `‖e‖ = 1`). -/
theorem tendsto_mul_norm_yukawaGreen3D {μ : ℝ} (hμ : 0 < μ) {e : R3} (he : ‖e‖ = 1) :
    Tendsto (fun r : ℝ => r * ‖yukawaGreen3D μ (r • e)‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ => Real.exp (-μ * r) / (4 * Real.pi)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => -μ * r) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
    simpa using (Real.tendsto_exp_atBot.comp h1).div_const (4 * Real.pi)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [norm_yukawaGreen3D, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  field_simp

/-- **Propagating kernel above threshold:** `r ‖G_k(r e)‖ = 1 / (4 π)` for every `r > 0`. -/
theorem mul_norm_helmholtzGreen3D (k : ℝ) {e : R3} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * ‖helmholtzGreen3D k (r • e)‖ = (4 * Real.pi)⁻¹ := by
  rw [norm_helmholtzGreen3D, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  field_simp

end Kernel

/-! ### Section 2: Klein–Gordon mass shell and the threshold dichotomy -/

section KleinGordon

/-- Damping parameter of the outgoing Klein–Gordon kernel at frequency `k` and mass `μ`:
`-i √(k² - μ²)` at or above threshold, `√(μ² - k²)` below threshold. -/
def kgDamping (k μ : ℝ) : ℂ :=
  if μ ^ 2 ≤ k ^ 2 then -(Complex.I * (Real.sqrt (k ^ 2 - μ ^ 2) : ℂ))
  else (Real.sqrt (μ ^ 2 - k ^ 2) : ℂ)

/-- Outgoing Klein–Gordon kernel `e^{-α ‖z‖} / (4 π ‖z‖)` with `α = kgDamping k μ`. -/
def kleinGordonGreen3D (k μ : ℝ) (z : R3) : ℂ :=
  dampedGreen3D (kgDamping k μ) z

theorem kleinGordonGreen3D_of_le {k μ : ℝ} (h : μ ^ 2 ≤ k ^ 2) :
    kleinGordonGreen3D k μ = helmholtzGreen3D (Real.sqrt (k ^ 2 - μ ^ 2)) := by
  funext z
  rw [kleinGordonGreen3D, kgDamping]
  simp only [h, ↓reduceIte]
  rw [helmholtzGreen3D_eq_dampedGreen3D]

theorem kleinGordonGreen3D_of_lt {k μ : ℝ} (h : k ^ 2 < μ ^ 2) :
    kleinGordonGreen3D k μ = yukawaGreen3D (Real.sqrt (μ ^ 2 - k ^ 2)) := by
  funext z
  rw [kleinGordonGreen3D, kgDamping]
  simp only [not_le.mpr h, ↓reduceIte]
  rw [yukawaGreen3D_eq_dampedGreen3D]

/-- At threshold the Klein–Gordon kernel is the Coulomb kernel `(4 π ‖z‖)⁻¹`. -/
theorem kleinGordonGreen3D_threshold (k : ℝ) (z : R3) :
    kleinGordonGreen3D k k z = (((4 * Real.pi * ‖z‖)⁻¹ : ℝ) : ℂ) := by
  rw [kleinGordonGreen3D_of_le le_rfl, sub_self, Real.sqrt_zero]
  unfold helmholtzGreen3D
  push_cast
  simp [div_eq_mul_inv]

/-- **Klein–Gordon fundamental solution for every `k, μ`:**
`∫ G^{KG}_{k,μ} (Δ φ + (k² - μ²) φ) = -φ(0)`. -/
theorem kleinGordon_fundamental_solution (k μ : ℝ) (φ : 𝓢(R3, ℂ)) :
    ∫ z : R3, kleinGordonGreen3D k μ z * (Δ φ z + ((k ^ 2 - μ ^ 2 : ℝ) : ℂ) * φ z) = -φ 0 := by
  by_cases h : μ ^ 2 ≤ k ^ 2
  · rw [kleinGordonGreen3D_of_le h]
    have hk : ((k ^ 2 - μ ^ 2 : ℝ) : ℂ) = ((Real.sqrt (k ^ 2 - μ ^ 2) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h)]
    rw [hk]
    exact helmholtzGreen3D_distributional_fundamental_solution _ φ
  · have h' : k ^ 2 < μ ^ 2 := lt_of_not_ge h
    rw [kleinGordonGreen3D_of_lt h']
    have hκ : 0 < Real.sqrt (μ ^ 2 - k ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr h')
    have hk : ((k ^ 2 - μ ^ 2 : ℝ) : ℂ) = -((Real.sqrt (μ ^ 2 - k ^ 2) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h'.le)]
      push_cast; ring
    have := yukawa_fundamental_solution hκ φ
    rw [hk]
    simpa only [neg_mul, ← sub_eq_add_neg] using this

/-- **Mass shell:** for a unit direction `θ` the plane wave `e^{i s ⟨x, θ⟩}` solves the
Klein–Gordon equation `Δ u + (k² - μ²) u = 0` iff `s² = k² - μ²`. -/
theorem kleinGordon_planeWave_iff (k μ s : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    Δ (planeWaveFun s θ) x + ((k ^ 2 - μ ^ 2 : ℝ) : ℂ) * planeWaveFun s θ x = 0 ↔
      s ^ 2 = k ^ 2 - μ ^ 2 := by
  have hH := helmholtz_planeWaveFun s hθ x
  have hpw : planeWaveFun s θ x ≠ 0 := by
    intro h0
    have := norm_planeWaveFun s θ x
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hrew : Δ (planeWaveFun s θ) x + ((k ^ 2 - μ ^ 2 : ℝ) : ℂ) * planeWaveFun s θ x =
      ((k ^ 2 - μ ^ 2 - s ^ 2 : ℝ) : ℂ) * planeWaveFun s θ x := by
    push_cast
    linear_combination hH
  rw [hrew, mul_eq_zero, or_iff_left hpw, Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]

/-- **Below threshold nothing propagates:** if `k² < μ²` no plane wave solves Klein–Gordon. -/
theorem kleinGordon_no_planeWave {k μ : ℝ} (h : k ^ 2 < μ ^ 2) (s : ℝ) {θ : R3}
    (hθ : ‖θ‖ = 1) (x : R3) :
    Δ (planeWaveFun s θ) x + ((k ^ 2 - μ ^ 2 : ℝ) : ℂ) * planeWaveFun s θ x ≠ 0 := by
  rw [Ne, kleinGordon_planeWave_iff k μ s hθ x]
  intro hs
  nlinarith [sq_nonneg s]

end KleinGordon

/-! ### Section 3: Debye length, Debye–Hückel density, and recovery of `μ` -/

section Debye

/-- Debye length `λ_D = μ⁻¹`. -/
def debyeLength (μ : ℝ) : ℝ := μ⁻¹

/-- Debye–Hückel squared inverse screening length `Σₛ nₛ qₛ² / (ε k_B T)` (`kT = k_B T`). -/
def debyeHuckelSq {m : ℕ} (ε kT : ℝ) (n q : Fin m → ℝ) : ℝ :=
  (∑ s, n s * q s ^ 2) / (ε * kT)

theorem debyeLength_eq_sqrt {m : ℕ} {ε kT μ : ℝ} {n q : Fin m → ℝ} (hμ : 0 < μ)
    (hD : μ ^ 2 = debyeHuckelSq ε kT n q) :
    debyeLength μ = Real.sqrt ((debyeHuckelSq ε kT n q)⁻¹) := by
  rw [← hD, debyeLength, Real.sqrt_inv, Real.sqrt_sq hμ.le]

/-- **Density contrast changes `μ²` proportionally:** density `n₀ (1 + η)` with fixed
composition `c` gives `μ² (1 + η)`. -/
theorem debyeHuckelSq_contrast {m : ℕ} (ε kT n₀ η : ℝ) (c q : Fin m → ℝ) :
    debyeHuckelSq ε kT (fun s => n₀ * (1 + η) * c s) q =
      debyeHuckelSq ε kT (fun s => n₀ * c s) q * (1 + η) := by
  unfold debyeHuckelSq
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Density from the Debye length:** with known composition `c`, charges `q`, permittivity
`ε` and temperature, `n₀ = ε k_B T μ² / Σ cₛ qₛ²`. -/
theorem density_eq_of_debye {m : ℕ} {ε kT μ n₀ : ℝ} {c q : Fin m → ℝ} (hε : ε * kT ≠ 0)
    (hC : (∑ s, c s * q s ^ 2) ≠ 0)
    (hD : μ ^ 2 = debyeHuckelSq ε kT (fun s => n₀ * c s) q) :
    n₀ = ε * kT * μ ^ 2 / ∑ s, c s * q s ^ 2 := by
  rw [hD, debyeHuckelSq]
  have hsum : (∑ s, n₀ * c s * q s ^ 2) = n₀ * ∑ s, c s * q s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hsum]
  have hε1 : ε ≠ 0 := left_ne_zero_of_mul hε
  have hk1 : kT ≠ 0 := right_ne_zero_of_mul hε
  field_simp

/-- **Closed-form `μ` from one Fourier sample:** `μ = √((Re 𝓕 G_μ(ξ))⁻¹ - 4 π² ‖ξ‖²)`. -/
theorem mu_eq_sqrt_fourier {μ : ℝ} (hμ : 0 < μ) (ξ : R3) :
    μ = Real.sqrt (((𝓕 (yukawaGreen3D μ) ξ).re)⁻¹ - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
  rw [fourier_yukawa hμ ξ, ← Complex.ofReal_inv, Complex.ofReal_re, inv_inv,
    add_sub_cancel_left, Real.sqrt_sq hμ.le]

/-- **Uniqueness:** one Fourier sample determines the Debye length. -/
theorem mu_eq_of_fourier_eq {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (ξ : R3)
    (h : 𝓕 (yukawaGreen3D μ) ξ = 𝓕 (yukawaGreen3D ν) ξ) : μ = ν := by
  rw [mu_eq_sqrt_fourier hμ ξ, mu_eq_sqrt_fourier hν ξ, h]

/-- **`μ` from one spatial sample:** `μ = -log(4 π ‖z‖ G_μ(z)) / ‖z‖` for `z ≠ 0`. -/
theorem mu_eq_neg_log_sample (μ : ℝ) {z : R3} (hz : z ≠ 0) :
    μ = -Real.log (4 * Real.pi * ‖z‖ * (yukawaGreen3D μ z).re) / ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [yukawaGreen3D_re, mul_div_cancel₀ _ (by positivity), Real.log_exp]
  field_simp

/-- **Lipschitz stability of noisy Debye-length recovery** from the zero-frequency datum
(total screening charge): if `‖d - 𝓕 G_μ(0)‖ ≤ δ ≤ μ⁻² / 2` then `|(Re d)⁻¹ - μ²| ≤ 2 μ⁴ δ`. -/
theorem abs_inv_re_sub_sq_le {μ δ : ℝ} (hμ : 0 < μ) {d : ℂ}
    (hd : ‖d - 𝓕 (yukawaGreen3D μ) 0‖ ≤ δ) (hδ : δ ≤ (μ ^ 2)⁻¹ / 2) :
    |(d.re)⁻¹ - μ ^ 2| ≤ 2 * μ ^ 4 * δ := by
  set a : ℝ := (μ ^ 2)⁻¹ with ha_def
  have ha : 0 < a := by positivity
  have h0 : 𝓕 (yukawaGreen3D μ) 0 = ((a : ℝ) : ℂ) := by
    rw [fourier_yukawa hμ 0, norm_zero, ha_def]
    push_cast
    ring
  rw [h0] at hd
  have hre : |d.re - a| ≤ δ := by
    have := Complex.abs_re_le_norm (d - (a : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have hdre : a / 2 ≤ d.re := by
    have := (abs_le.mp hre).1
    linarith
  have hdpos : 0 < d.re := by linarith
  have hμa : μ ^ 2 = a⁻¹ := by rw [ha_def, inv_inv]
  rw [hμa, inv_sub_inv hdpos.ne' ha.ne', abs_div, abs_mul, abs_of_pos hdpos, abs_of_pos ha,
    abs_sub_comm, div_le_iff₀ (by positivity)]
  have hμ4 : μ ^ 4 = (a⁻¹) ^ 2 := by rw [← hμa]; ring
  rw [hμ4]
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hre
  have key : |d.re - a| ≤ 2 * a⁻¹ ^ 2 * δ * (d.re * a) := by
    have h1 : 2 * a⁻¹ ^ 2 * δ * (d.re * a) = 2 * δ * d.re * a⁻¹ := by
      field_simp
    rw [h1]
    have h2 : δ ≤ 2 * δ * d.re * a⁻¹ := by
      have h3 : 1 ≤ 2 * d.re * a⁻¹ := by
        rw [le_mul_inv_iff₀ ha]
        linarith
      nlinarith
    linarith
  exact key

/-- **Noisy plasma density:** the density estimate `ε k_B T (Re d)⁻¹ / Σ cₛ qₛ²` is within
`ε k_B T · 2 μ⁴ δ / Σ cₛ qₛ²` of the true `n₀`. -/
theorem density_noisy_bound {m : ℕ} {ε kT μ n₀ δ : ℝ} {c q : Fin m → ℝ} (hμ : 0 < μ)
    (hεT : 0 < ε * kT) (hC : 0 < ∑ s, c s * q s ^ 2)
    (hD : μ ^ 2 = debyeHuckelSq ε kT (fun s => n₀ * c s) q) {d : ℂ}
    (hd : ‖d - 𝓕 (yukawaGreen3D μ) 0‖ ≤ δ) (hδ : δ ≤ (μ ^ 2)⁻¹ / 2) :
    |ε * kT * (d.re)⁻¹ / (∑ s, c s * q s ^ 2) - n₀| ≤
      ε * kT * (2 * μ ^ 4 * δ) / ∑ s, c s * q s ^ 2 := by
  rw [density_eq_of_debye hεT.ne' hC.ne' hD, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos hεT, abs_of_pos hC]
  gcongr
  exact abs_inv_re_sub_sq_le hμ hd hδ

end Debye

/-! ### Section 4: screened volume potential and Born density-contrast tomography -/

section Born

/-- Translation `z ↦ φ(y + z)` of a Schwartz function on `ℝ³`. -/
def translateSchwartz (y : R3) (φ : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun z : R3 => y + z)
    ((Function.HasTemperateGrowth.const y).add Function.HasTemperateGrowth.id)
    (isometry_add_left y).antilipschitzWith φ

theorem translateSchwartz_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    translateSchwartz y φ z = φ (y + z) := rfl

theorem translateSchwartz_laplacian_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    Δ (translateSchwartz y φ) z = Δ φ (y + z) := by
  rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (translateSchwartz y φ : R3 → ℂ) = fun w => φ (y + w) := rfl
  rw [hfun, iteratedFDeriv_comp_add_left 2 y z]

/-- Shifted fundamental solution: `∫ G_μ(x - y) (-Δ φ(x) + μ² φ(x)) dx = φ(y)`. -/
theorem yukawa_shifted_delta {μ : ℝ} (hμ : 0 < μ) (φ : 𝓢(R3, ℂ)) (y : R3) :
    ∫ x : R3, yukawaGreen3D μ (x - y) * (-Δ φ x + (μ : ℂ) ^ 2 * φ x) = φ y := by
  have h := yukawa_screenedPoisson_delta hμ (translateSchwartz y φ)
  rw [translateSchwartz_apply, add_zero] at h
  rw [← h, ← integral_add_left_eq_self (fun z : R3 => yukawaGreen3D μ z *
    (-Δ (translateSchwartz y φ) z + (μ : ℂ) ^ 2 * translateSchwartz y φ z)) (-y)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [translateSchwartz_laplacian_apply, translateSchwartz_apply,
    show -y + x = x - y by abel, show y + (x - y) = x by abel]

/-- Screened (Yukawa) volume potential `V_μ h (x) = ∫ G_μ(x - y) h(y) dy`. -/
def screenedPotential (μ : ℝ) (h : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y : R3, yukawaGreen3D μ (x - y) * h y

/-- Fubini integrability of `(x, y) ↦ G_μ(x - y) h(y) ψ(x)` for integrable `h`, Schwartz `ψ`. -/
theorem integrable_screened_kernel_prod {μ : ℝ} (hμ : 0 < μ) {h : R3 → ℂ}
    (hh : Integrable h) (ψ : 𝓢(R3, ℂ)) :
    Integrable (fun p : R3 × R3 => yukawaGreen3D μ (p.1 - p.2) * h p.2 * ψ p.1)
      ((volume : Measure R3).prod (volume : Measure R3)) := by
  have hc := hh.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
    (integrable_yukawaGreen3D hμ) (μ := (volume : Measure R3))
  have hψ_meas : AEStronglyMeasurable (fun p : R3 × R3 => ψ p.1)
      ((volume : Measure R3).prod (volume : Measure R3)) :=
    (ψ.continuous.comp continuous_fst).aestronglyMeasurable
  have hb := hc.mul_bdd hψ_meas (c := SchwartzMap.seminorm ℝ 0 0 ψ)
    (Eventually.of_forall fun p => SchwartzMap.norm_le_seminorm ℝ ψ p.1)
  refine hb.congr (Eventually.of_forall fun p => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  ring

/-- **Distributional screened Poisson equation for the volume potential:**
`∫ V_μ h (-Δ φ + μ² φ) = ∫ h φ`, i.e. `(-Δ + μ²) V_μ h = h` in `𝓢'(ℝ³)`. -/
theorem screenedPotential_distributional {μ : ℝ} (hμ : 0 < μ) {h : R3 → ℂ}
    (hh : Integrable h) (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, screenedPotential μ h x * (-Δ φ x + (μ : ℂ) ^ 2 * φ x) = ∫ y : R3, h y * φ y := by
  let ψ : 𝓢(R3, ℂ) := -Δ φ + ((μ : ℂ) ^ 2) • φ
  have hψ : ∀ x : R3, ψ x = -Δ φ x + (μ : ℂ) ^ 2 * φ x := fun x => by
    simp [ψ, smul_eq_mul]
  have hK := integrable_screened_kernel_prod hμ hh ψ
  have hlhs : ∫ x : R3, screenedPotential μ h x * (-Δ φ x + (μ : ℂ) ^ 2 * φ x) =
      ∫ x : R3, ∫ y : R3, yukawaGreen3D μ (x - y) * h y * ψ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [screenedPotential, ← hψ x, ← integral_mul_const]
  rw [hlhs, integral_integral_swap hK]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hpull : ∫ x : R3, yukawaGreen3D μ (x - y) * h y * ψ x =
      h y * ∫ x : R3, yukawaGreen3D μ (x - y) * (-Δ φ x + (μ : ℂ) ^ 2 * φ x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hψ x]
    ring
  rw [hpull, yukawa_shifted_delta hμ φ y]

/-- Background potential of a unit point charge at `s` in the uniform plasma. -/
def backgroundField (μ : ℝ) (s : R3) (x : R3) : ℂ := yukawaGreen3D μ (x - s)

/-- **Background PDE:** `(-Δ + μ²) u₀ = δ_s` in `𝓢'(ℝ³)`. -/
theorem backgroundField_distributional {μ : ℝ} (hμ : 0 < μ) (s : R3) (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, backgroundField μ s x * (-Δ φ x + (μ : ℂ) ^ 2 * φ x) = φ s :=
  yukawa_shifted_delta hμ φ s

/-- Born (linearized) scattered potential for density contrast `η`, local `μ² (1 + η)`:
`u₁ = -μ² V_μ (η u₀)`. -/
def bornScreenedField (μ : ℝ) (η : R3 → ℂ) (s : R3) (x : R3) : ℂ :=
  -(μ : ℂ) ^ 2 * screenedPotential μ (fun y => η y * backgroundField μ s y) x

/-- **Born PDE:** `(-Δ + μ²) u₁ = -μ² η u₀` in `𝓢'(ℝ³)`. -/
theorem bornScreenedField_distributional {μ : ℝ} (hμ : 0 < μ) {η : R3 → ℂ} {s : R3}
    (hη : Integrable (fun y => η y * backgroundField μ s y)) (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, bornScreenedField μ η s x * (-Δ φ x + (μ : ℂ) ^ 2 * φ x) =
      -(μ : ℂ) ^ 2 * ∫ y : R3, η y * backgroundField μ s y * φ y := by
  rw [← screenedPotential_distributional hμ hη φ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [bornScreenedField]
  ring

/-- Integrability of `η u₀` when `η` is integrable and vanishes within distance `d > 0` of `s`. -/
theorem integrable_contrast_mul_background {μ d : ℝ} (hμ : 0 ≤ μ) (hd : 0 < d) {η : R3 → ℂ}
    {s : R3} (hη : Integrable η) (hsupp : ∀ y, η y ≠ 0 → d ≤ ‖y - s‖) :
    Integrable (fun y => η y * backgroundField μ s y) := by
  have hmeas : AEStronglyMeasurable (backgroundField μ s) (volume : Measure R3) := by
    have hm : Measurable (fun z : R3 => yukawaGreen3D μ z) := by
      unfold yukawaGreen3D
      fun_prop
    exact (hm.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hb : Integrable (fun y => η y * backgroundField μ s y) := by
    let ηb : R3 → ℂ := fun y => η y * backgroundField μ s y
    have hbound : ∀ y, ‖ηb y‖ ≤ (4 * Real.pi * d)⁻¹ * ‖η y‖ := fun y => by
      dsimp only [ηb]
      by_cases hy : η y = 0
      · simp [hy]
      · have hdy := hsupp y hy
        have hpos : 0 < ‖y - s‖ := lt_of_lt_of_le hd hdy
        rw [norm_mul, mul_comm, backgroundField, norm_yukawaGreen3D]
        gcongr
        calc Real.exp (-μ * ‖y - s‖) / (4 * Real.pi * ‖y - s‖)
            ≤ 1 / (4 * Real.pi * ‖y - s‖) := by
              gcongr
              exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (y - s)])
          _ ≤ (4 * Real.pi * d)⁻¹ := by
              rw [one_div]
              gcongr
    exact (hη.norm.const_mul _).mono' (hη.aestronglyMeasurable.mul hmeas)
      (Eventually.of_forall hbound)
  exact hb

/-- **Test functions separate integrable functions:** if `∫ g φ = 0` for every Schwartz `φ`
then `g = 0` almost everywhere. -/
theorem ae_eq_zero_of_integral_schwartz_mul {g : R3 → ℂ} (hg : Integrable g)
    (h : ∀ φ : 𝓢(R3, ℂ), ∫ y : R3, g y * φ y = 0) : ∀ᵐ y ∂(volume : Measure R3), g y = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable fun χ hχ hχs => ?_
  have hc : ContDiff ℝ ∞ (fun x : R3 => (χ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hcs : HasCompactSupport (fun x : R3 => (χ x : ℂ)) :=
    hχs.comp_left Complex.ofReal_zero
  have := h (hcs.toSchwartzMap hc)
  simp only [HasCompactSupport.toSchwartzMap_toFun] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Complex.real_smul]
  ring

/-- **Born density-contrast uniqueness:** if two integrable contrasts `η₁, η₂` vanishing near
the source produce the same Born potential everywhere, then `η₁ = η₂` almost everywhere. -/
theorem born_contrast_ae_eq {μ : ℝ} (hμ : 0 < μ) {s : R3} {η₁ η₂ : R3 → ℂ}
    (h₁ : Integrable (fun y => η₁ y * backgroundField μ s y))
    (h₂ : Integrable (fun y => η₂ y * backgroundField μ s y))
    (hdata : ∀ x, bornScreenedField μ η₁ s x = bornScreenedField μ η₂ s x) :
    ∀ᵐ y ∂(volume : Measure R3), η₁ y = η₂ y := by
  let g : R3 → ℂ := fun y => η₁ y * backgroundField μ s y - η₂ y * backgroundField μ s y
  have hg : Integrable g := h₁.sub h₂
  have hμ2 : -(μ : ℂ) ^ 2 ≠ 0 := by
    rw [neg_ne_zero]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hμ.ne')
  have hzero : ∀ φ : 𝓢(R3, ℂ), ∫ y : R3, g y * φ y = 0 := fun φ => by
    have e₁ := bornScreenedField_distributional hμ h₁ φ
    have e₂ := bornScreenedField_distributional hμ h₂ φ
    have hsame : (fun x => bornScreenedField μ η₁ s x * (-Δ φ x + (μ : ℂ) ^ 2 * φ x)) =
        fun x => bornScreenedField μ η₂ s x * (-Δ φ x + (μ : ℂ) ^ 2 * φ x) := by
      funext x; rw [hdata x]
    rw [hsame, e₂] at e₁
    have hI : ∫ y : R3, η₁ y * backgroundField μ s y * φ y =
        ∫ y : R3, η₂ y * backgroundField μ s y * φ y :=
      mul_left_cancel₀ hμ2 e₁.symm
    have hi₁ : Integrable (fun y => η₁ y * backgroundField μ s y * φ y) :=
      h₁.mul_bdd φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℝ φ y)
    have hi₂ : Integrable (fun y => η₂ y * backgroundField μ s y * φ y) :=
      h₂.mul_bdd φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℝ φ y)
    have hsplit : (fun y => g y * φ y) =
        fun y => η₁ y * backgroundField μ s y * φ y - η₂ y * backgroundField μ s y * φ y := by
      funext y; dsimp only [g]; ring
    rw [hsplit, integral_sub hi₁ hi₂, hI, sub_self]
  have hae := ae_eq_zero_of_integral_schwartz_mul hg hzero
  have hs : ∀ᵐ y ∂(volume : Measure R3), y ≠ s := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hae, hs] with y hy hys
  have hne : backgroundField μ s y ≠ 0 := yukawaGreen3D_ne_zero μ (sub_ne_zero.mpr hys)
  have : (η₁ y - η₂ y) * backgroundField μ s y = 0 := by
    rw [sub_mul]
    exact hy
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hne

end Born

/-! ### Section 5: capstone -/

/-- **Yukawa screened-plasma tomography capstone (`μ > 0`):** the Yukawa kernel is the
fundamental solution of `-Δ + μ²` with symbol `(4 π² ‖ξ‖² + μ²)⁻¹`; one Fourier sample
recovers `μ` in closed form; the Klein–Gordon kernel is a fundamental solution of
`Δ + (k² - μ²)` for every `k`; and Born screened-potential data determine an integrable
density contrast almost everywhere. -/
theorem yukawa_screened_plasma_tomography_capstone {μ : ℝ} (hμ : 0 < μ) :
    (∀ φ : 𝓢(R3, ℂ), ∫ z : R3, yukawaGreen3D μ z * (-Δ φ z + (μ : ℂ) ^ 2 * φ z) = φ 0) ∧
    (∀ ξ : R3, 𝓕 (yukawaGreen3D μ) ξ = (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ ^ 2 : ℝ) : ℂ))⁻¹) ∧
    (∀ ξ : R3, μ = Real.sqrt (((𝓕 (yukawaGreen3D μ) ξ).re)⁻¹ - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) ∧
    (∀ (k : ℝ) (φ : 𝓢(R3, ℂ)),
      ∫ z : R3, kleinGordonGreen3D k μ z * (Δ φ z + ((k ^ 2 - μ ^ 2 : ℝ) : ℂ) * φ z) = -φ 0) ∧
    (∀ (s : R3) (η₁ η₂ : R3 → ℂ),
      Integrable (fun y => η₁ y * backgroundField μ s y) →
      Integrable (fun y => η₂ y * backgroundField μ s y) →
      (∀ x, bornScreenedField μ η₁ s x = bornScreenedField μ η₂ s x) →
      ∀ᵐ y ∂(volume : Measure R3), η₁ y = η₂ y) :=
  ⟨yukawa_screenedPoisson_delta hμ, fourier_yukawa hμ, mu_eq_sqrt_fourier hμ,
    fun k φ => kleinGordon_fundamental_solution k μ φ,
    fun _ _ _ h₁ h₂ hd => born_contrast_ae_eq hμ h₁ h₂ hd⟩

end MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D
