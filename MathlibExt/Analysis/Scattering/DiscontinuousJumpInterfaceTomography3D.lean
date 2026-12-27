/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Discontinuous jump-interface tomography in `ℝ³`

Piecewise-constant scatterers `η = c · 1_Ω` (a jump interface `∂Ω` of height `c ∈ ℂ`) on a bounded
measurable `Ω ⊆ ℝ³`. Results:

1. **Jump model** (`jumpContrast`, `jumpL2`, `fourier_jumpContrast_zero`,
   `norm_fourier_jumpL2_sq`): `𝓕 η 0 = |Ω| c` and `‖𝓕 η‖₂² = ‖c‖² |Ω|` (Plancherel).
2. **Closed-form jump height and volume from Fourier data** (`jumpHeight_eq_closedForm`,
   `jumpVolume_eq_closedForm`, `norm_jumpHeight_estimate_sub_le`): with no prior on `c` or `Ω`,
   `c = ‖𝓕 η‖₂² / conj (𝓕 η 0)` and `|Ω| = ‖𝓕 η 0‖² / ‖𝓕 η‖₂²`, with an explicit perturbation
   bound for noisy `(𝓕 η 0, ‖𝓕 η‖₂²)`. Born-level: the forward far-field datum
   `A_Born(θ, θ) = k² |Ω| c` gives `c` in closed form once `|Ω|` is known
   (`jumpHeight_of_bornForward`, `norm_jumpHeight_of_bornForward_sub_le`).
3. **Thresholding support recovery with stability** (`thresholdSet`,
   `symmDiff_thresholdSet_subset`, `volume_symmDiff_thresholdSet_le`,
   `volume_symmDiff_threshold_fourierData_le`): for ANY reconstruction `f` and jump estimate `c̃`
   with `τ = ‖c̃‖ / 2 - ‖c - c̃‖ > 0`,
   `|Ω ∆ {Re (f · conj c̃) > ‖c̃‖² / 2}| ≤ ‖f - c 1_Ω‖₂² / τ²`; with `f = 𝓕⁻¹ D` for `L²` Fourier
   data `D`, `‖D - 𝓕 η‖₂ ≤ ε` gives `|Ω ∆ Ω̃| ≤ ε² / τ²`.
4. **Box interfaces: exact Fourier transform and edge bounds** (`jumpBox`, `edgeFactor`,
   `fourier_jumpBox`, `norm_edgeFactor_le_length`, `norm_edgeFactor_le_inv`,
   `norm_fourier_jumpBox_le_axis`, `norm_fourier_jumpBox_le_generic`,
   `norm_fourier_jumpBox_normal`, `not_fourier_jumpBox_decay_sq`): for a box
   `Ω = ∏ [a_j, b_j]`, `𝓕 η ξ = c ∏ⱼ edgeFactor (a j) (b j) (ξ j)`, the bound
   `‖edgeFactor a b t‖ ≤ min (b - a) (1 / (π |t|))`, the face-normal value
   `‖𝓕 η (t e₀)‖ = ‖c‖ ℓ₁ ℓ₂ / (π t)` at `t = (n + 1/2) / ℓ₀`, and hence **no** `O(|ξ|⁻²)` edge
   decay for boxes: the `|ξ|⁻²` rate needs curved (e.g. smooth strictly convex) interfaces.
5. **Nonlinear CGO data** (`jumpLInf`, `fourier_contrastExt_jumpLInf`,
   `jump_cgo_global_uniqueness`, `tendsto_cgo_zero_jumpMass`, `jump_cgo_closedForm_recovery`):
   for arbitrarily strong jumps (no Born smallness), the high-`s` Faddeev CGO transforms
   determine `c` and `Ω` up to a null set; from the CGO limit `Φ` one has the closed forms
   `c = ‖Φ‖₂² / conj (Φ 0)`, `|Ω| = ‖Φ 0‖² / ‖Φ‖₂²`, and `Ω =ᵐ thresholdSet (𝓕⁻¹ Φ) c`.

## Honest scope

* "Support recovery" is recovery of `Ω` up to a Lebesgue-null set, for every bounded measurable
  `Ω` of positive volume (no convexity or Lipschitz class is needed for uniqueness). Uniqueness and
  the closed forms use the full Fourier transform (CGO data, or `L²` Fourier data). Recovery of `Ω`
  from Born data on the Ewald ball alone (which needs analytic continuation) is NOT proved.
* Edge decay: the box results show the rate along a face normal is exactly `|ξ|⁻¹`, so the
  wording "edge decay `|ξ|⁻²`" is false for polyhedral interfaces. The `|ξ|⁻²` rate for smooth
  convex interfaces is NOT proved here.
* Stability is in Lebesgue measure of the symmetric difference, driven by the `L²` error of the
  reconstruction; pointwise-in-`ξ` CGO errors at finite `s` are not converted to `L²` errors here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

namespace MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D

/-! ### Section 1: The jump-interface model -/

section JumpModel

/-- Piecewise-constant scatterer `c · 1_Ω` with jump height `c` across the interface `∂Ω`. -/
def jumpContrast (c : ℂ) (Ω : Set R3) : R3 → ℂ :=
  Ω.indicator fun _ => c

/-- The jump scatterer as an element of `L²(ℝ³)` (needs `|Ω| < ∞`). -/
def jumpL2 (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) : L2R 3 :=
  indicatorConstLp 2 hΩ hfin c

theorem jumpL2_coeFn (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    (jumpL2 c hΩ hfin : R3 → ℂ) =ᵐ[volume] jumpContrast c Ω :=
  indicatorConstLp_coeFn

theorem integrable_jumpContrast (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) : Integrable (jumpContrast c Ω) volume :=
  (integrable_indicator_iff hΩ).mpr (integrableOn_const hfin)

theorem memLp_two_jumpContrast (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) : MemLp (jumpContrast c Ω) 2 volume :=
  memLp_indicator_const 2 hΩ.nullMeasurableSet c (Or.inr hfin)

/-- Zero frequency: `𝓕 (c 1_Ω) 0 = |Ω| c`. -/
theorem fourier_jumpContrast_zero (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) :
    𝓕 (jumpContrast c Ω) 0 = (volume.real Ω : ℂ) * c := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rw [jumpContrast, integral_indicator_const _ hΩ, Complex.real_smul]

/-- Trivial uniform bound `‖𝓕 (c 1_Ω) ξ‖ ≤ ‖c‖ |Ω|`. -/
theorem norm_fourier_jumpContrast_le (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) (ξ : R3) :
    ‖𝓕 (jumpContrast c Ω) ξ‖ ≤ ‖c‖ * volume.real Ω := by
  rw [Real.fourier_eq]
  calc ‖∫ v, 𝐞 (-⟪v, ξ⟫) • jumpContrast c Ω v‖
      ≤ ∫ v, ‖𝐞 (-⟪v, ξ⟫) • jumpContrast c Ω v‖ := norm_integral_le_integral_norm _
    _ = ∫ v, ‖jumpContrast c Ω v‖ := by
        congr 1; ext v; rw [Circle.norm_smul]
    _ = ‖c‖ * volume.real Ω := by
        have : (fun v => ‖jumpContrast c Ω v‖) = Ω.indicator fun _ => ‖c‖ := by
          ext v; by_cases hv : v ∈ Ω <;> simp [jumpContrast, hv]
        rw [this, integral_indicator_const _ hΩ, smul_eq_mul, mul_comm]

/-- `‖c 1_Ω‖₂² = ‖c‖² |Ω|`. -/
theorem norm_jumpL2_sq (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    ‖jumpL2 c hΩ hfin‖ ^ 2 = ‖c‖ ^ 2 * volume.real Ω := by
  rw [jumpL2, norm_indicatorConstLp (by norm_num) (by norm_num)]
  have h2 : (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [h2, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

/-- Plancherel for the jump scatterer: `‖𝓕 (c 1_Ω)‖₂² = ‖c‖² |Ω|`. -/
theorem norm_fourier_jumpL2_sq (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) :
    ‖𝓕 (jumpL2 c hΩ hfin)‖ ^ 2 = ‖c‖ ^ 2 * volume.real Ω := by
  rw [Lp.norm_fourier_eq, norm_jumpL2_sq]

end JumpModel

/-! ### Section 2: Closed-form jump height and volume -/

section ClosedForm

/-- **Closed-form jump height** with no prior on `c` or `Ω`:
`c = ‖𝓕 η‖₂² / conj (𝓕 η 0)` for `η = c 1_Ω`, `c ≠ 0`, `0 < |Ω| < ∞`. -/
theorem jumpHeight_eq_closedForm {c : ℂ} (hc : c ≠ 0) {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) (hpos : 0 < volume.real Ω) :
    c = ((‖𝓕 (jumpL2 c hΩ hfin)‖ ^ 2 : ℝ) : ℂ) / conj (𝓕 (jumpContrast c Ω) 0) := by
  rw [norm_fourier_jumpL2_sq, fourier_jumpContrast_zero c hΩ, map_mul, Complex.conj_ofReal]
  have hV : (volume.real Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hcc : conj c ≠ 0 := (map_ne_zero _).mpr hc
  rw [eq_div_iff (mul_ne_zero hV hcc)]
  push_cast
  rw [← Complex.mul_conj', mul_comm (c * conj c)]
  ring

/-- **Closed-form interface volume**: `|Ω| = ‖𝓕 η 0‖² / ‖𝓕 η‖₂²`. -/
theorem jumpVolume_eq_closedForm {c : ℂ} (hc : c ≠ 0) {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) (hpos : 0 < volume.real Ω) :
    volume.real Ω = ‖𝓕 (jumpContrast c Ω) 0‖ ^ 2 / ‖𝓕 (jumpL2 c hΩ hfin)‖ ^ 2 := by
  rw [norm_fourier_jumpL2_sq, fourier_jumpContrast_zero c hΩ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hpos.le]
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  field_simp

/-- **Noisy closed-form jump height.** If `A = |Ω| c`, `B = ‖c‖² |Ω|`, and the data satisfy
`‖a - A‖ ≤ δ₀`, `|b - B| ≤ δ₁`, `a ≠ 0`, then `‖b / conj a - c‖ ≤ (δ₁ + ‖c‖ δ₀) / ‖a‖`. -/
theorem norm_jumpHeight_estimate_sub_le {c : ℂ} {V : ℝ} {a : ℂ} {b δ₀ δ₁ : ℝ} (ha : a ≠ 0)
    (h₀ : ‖a - (V : ℂ) * c‖ ≤ δ₀) (h₁ : |b - ‖c‖ ^ 2 * V| ≤ δ₁) :
    ‖(b : ℂ) / conj a - c‖ ≤ (δ₁ + ‖c‖ * δ₀) / ‖a‖ := by
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  have hkey : (b : ℂ) / conj a - c =
      (((b - ‖c‖ ^ 2 * V : ℝ) : ℂ) + c * conj ((V : ℂ) * c - a)) / conj a := by
    rw [eq_div_iff hca, sub_mul, div_mul_cancel₀ _ hca, map_sub, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.mul_conj']
    ring
  rw [hkey, norm_div, Complex.norm_conj]
  gcongr
  calc ‖((b - ‖c‖ ^ 2 * V : ℝ) : ℂ) + c * conj ((V : ℂ) * c - a)‖
      ≤ ‖((b - ‖c‖ ^ 2 * V : ℝ) : ℂ)‖ + ‖c * conj ((V : ℂ) * c - a)‖ := norm_add_le _ _
    _ ≤ δ₁ + ‖c‖ * δ₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj, norm_sub_rev]
        gcongr

/-- Born far-field amplitude `A_Born(k, f; ω, θ) = k² 𝓕 f ((k / 2π) (ω - θ))` (same
convention as `bornFarFieldND`). -/
def bornFarField3D (k : ℝ) (f : R3 → ℂ) (ω θ : R3) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * 𝓕 f ((k / (2 * Real.pi)) • (ω - θ))

/-- Born forward datum of a jump: `A_Born(θ, θ) = k² |Ω| c`. -/
theorem bornFarField3D_forward_jump (k : ℝ) (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (θ : R3) :
    bornFarField3D k (jumpContrast c Ω) θ θ = ((k ^ 2 * volume.real Ω : ℝ) : ℂ) * c := by
  rw [bornFarField3D, sub_self, smul_zero, fourier_jumpContrast_zero c hΩ]
  push_cast; ring

/-- **Jump height from the Born forward datum** (known volume): `c = A_Born(θ, θ) / (k² |Ω|)`. -/
theorem jumpHeight_of_bornForward {k : ℝ} (hk : k ≠ 0) (c : ℂ) {Ω : Set R3}
    (hΩ : MeasurableSet Ω) (hpos : 0 < volume.real Ω) (θ : R3) :
    c = bornFarField3D k (jumpContrast c Ω) θ θ / ((k ^ 2 * volume.real Ω : ℝ) : ℂ) := by
  rw [bornFarField3D_forward_jump k c hΩ θ]
  have : ((k ^ 2 * volume.real Ω : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (pow_pos (abs_pos.mpr hk) 2 |>.trans_eq
      (by rw [sq_abs])) hpos).ne'
  field_simp

/-- **Stability of the Born forward jump height**: `‖A - A_Born(θ, θ)‖ ≤ δ` gives
`‖A / (k² |Ω|) - c‖ ≤ δ / (k² |Ω|)`. -/
theorem norm_jumpHeight_of_bornForward_sub_le {k : ℝ} (hk : k ≠ 0) (c : ℂ) {Ω : Set R3}
    (hΩ : MeasurableSet Ω) (hpos : 0 < volume.real Ω) (θ : R3) {A : ℂ} {δ : ℝ}
    (hA : ‖A - bornFarField3D k (jumpContrast c Ω) θ θ‖ ≤ δ) :
    ‖A / ((k ^ 2 * volume.real Ω : ℝ) : ℂ) - c‖ ≤ δ / (k ^ 2 * volume.real Ω) := by
  have hkV : 0 < k ^ 2 * volume.real Ω := mul_pos (by positivity) hpos
  have hne : ((k ^ 2 * volume.real Ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkV.ne'
  conv_lhs => rw [jumpHeight_of_bornForward hk c hΩ hpos θ, ← sub_div]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hkV.le]
  exact div_le_div_of_nonneg_right hA hkV.le

end ClosedForm

/-! ### Section 3: Thresholding support recovery -/

section Threshold

/-- Threshold reconstruction `Ω̃ = {x | ‖c̃‖² / 2 < Re (f x · conj c̃)}`. -/
def thresholdSet (f : R3 → ℂ) (c' : ℂ) : Set R3 :=
  {x | ‖c'‖ ^ 2 / 2 < (f x * conj c').re}

theorem re_mul_conj_self (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem re_mul_conj_le (z w : ℂ) : (z * conj w).re ≤ ‖z‖ * ‖w‖ := by
  calc (z * conj w).re ≤ ‖z * conj w‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]

/-- Pointwise: on `Ω ∆ Ω̃` the reconstruction error is at least `‖c̃‖ / 2 - ‖c - c̃‖`. -/
theorem symmDiff_thresholdSet_subset (f : R3 → ℂ) (c c' : ℂ) (Ω : Set R3) :
    symmDiff Ω (thresholdSet f c') ⊆
      {x | ‖c'‖ / 2 - ‖c - c'‖ ≤ ‖f x - jumpContrast c Ω x‖} := by
  intro x hx
  simp only [mem_ofPred_eq]
  rcases hx with ⟨hxΩ, hxT⟩ | ⟨hxT, hxΩ⟩
  · simp only [thresholdSet, mem_ofPred_eq, not_lt] at hxT
    rw [jumpContrast, indicator_of_mem hxΩ, norm_sub_rev (f x) c]
    rcases eq_or_ne c' 0 with h0 | h0
    · subst h0; simp only [norm_zero, zero_div, zero_sub, sub_zero]
      linarith [norm_nonneg c, norm_nonneg (c - f x)]
    have hpos : 0 < ‖c'‖ := norm_pos_iff.mpr h0
    have h1 := re_mul_conj_le (c - f x) c'
    have h2 := re_mul_conj_le (c' - c) c'
    have h3 := re_mul_conj_self c'
    have hsplit : ((c - f x) * conj c').re =
        (c' * conj c').re - ((c' - c) * conj c').re - (f x * conj c').re := by
      simp only [sub_mul, Complex.sub_re]; ring
    rw [norm_sub_rev] at h2
    have : ‖c'‖ * (‖c'‖ / 2 - ‖c - c'‖) ≤ ‖c'‖ * ‖c - f x‖ := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · simp only [thresholdSet, mem_ofPred_eq] at hxT
    rw [jumpContrast, indicator_of_notMem hxΩ, sub_zero]
    have h1 := re_mul_conj_le (f x) c'
    rcases eq_or_ne c' 0 with h0 | h0
    · subst h0; simp at hxT
    have hpos : 0 < ‖c'‖ := norm_pos_iff.mpr h0
    have : ‖c'‖ * (‖c'‖ / 2) ≤ ‖c'‖ * ‖f x‖ := by nlinarith
    have := le_of_mul_le_mul_left this hpos
    linarith [norm_nonneg (c - c')]

/-- **Thresholding stability (Chebyshev).** For ANY `f` with `‖f - c 1_Ω‖₂ ≤ ε` and any jump
estimate `c̃` with `τ = ‖c̃‖ / 2 - ‖c - c̃‖ > 0`: `|Ω ∆ Ω̃| ≤ ε² / τ²`. -/
theorem volume_symmDiff_thresholdSet_le (f : R3 → ℂ) (c c' : ℂ) (Ω : Set R3) {ε : ℝ}
    (hτ : 0 < ‖c'‖ / 2 - ‖c - c'‖)
    (hf : eLpNorm (fun x => f x - jumpContrast c Ω x) 2 volume ≤ ENNReal.ofReal ε) :
    volume (symmDiff Ω (thresholdSet f c')) ≤
      ENNReal.ofReal (ε ^ 2 / (‖c'‖ / 2 - ‖c - c'‖) ^ 2) := by
  set τ := ‖c'‖ / 2 - ‖c - c'‖
  have hsub : symmDiff Ω (thresholdSet f c') ⊆
      {x | ENNReal.ofReal τ ≤ ‖f x - jumpContrast c Ω x‖ₑ} := by
    intro x hx
    have := symmDiff_thresholdSet_subset f c c' Ω hx
    simp only [mem_ofPred_eq] at this ⊢
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal this
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm (μ := volume)
    (f := fun x => f x - jumpContrast c Ω x) (p := 2) (by norm_num) (by norm_num)
    (ε := ENNReal.ofReal τ) (by simpa using hτ) (fun h => absurd h ENNReal.ofReal_ne_top)
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  rw [h2] at hcheb
  simp only [ENNReal.rpow_natCast] at hcheb
  calc volume (symmDiff Ω (thresholdSet f c'))
      ≤ volume {x | ENNReal.ofReal τ ≤ ‖f x - jumpContrast c Ω x‖ₑ} := measure_mono hsub
    _ ≤ (ENNReal.ofReal τ)⁻¹ ^ 2 * eLpNorm (fun x => f x - jumpContrast c Ω x) 2 volume ^ 2 :=
        hcheb
    _ ≤ (ENNReal.ofReal τ)⁻¹ ^ 2 * ENNReal.ofReal ε ^ 2 := by gcongr
    _ ≤ ENNReal.ofReal (ε ^ 2 / τ ^ 2) := by
        rcases le_or_gt ε 0 with hε | hε
        · rw [ENNReal.ofReal_eq_zero.mpr hε]; simp
        · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hε.le,
            ENNReal.ofReal_pow hτ.le, div_eq_mul_inv, mul_comm, ENNReal.inv_pow]

/-- **Closed-form support recovery from noisy `L²` Fourier data.** If `D ∈ L²(ℝ³)` satisfies
`‖D - 𝓕 (c 1_Ω)‖₂ ≤ ε`, then thresholding `𝓕⁻¹ D` at the estimate `c̃` recovers `Ω` with
`|Ω ∆ Ω̃| ≤ ε² / τ²`, `τ = ‖c̃‖ / 2 - ‖c - c̃‖ > 0`. -/
theorem volume_symmDiff_threshold_fourierData_le (c c' : ℂ) {Ω : Set R3}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) (D : L2R 3) {ε : ℝ}
    (hD : ‖D - 𝓕 (jumpL2 c hΩ hfin)‖ ≤ ε) (hτ : 0 < ‖c'‖ / 2 - ‖c - c'‖) :
    volume (symmDiff Ω (thresholdSet (𝓕⁻ D : L2R 3) c')) ≤
      ENNReal.ofReal (ε ^ 2 / (‖c'‖ / 2 - ‖c - c'‖) ^ 2) := by
  apply volume_symmDiff_thresholdSet_le _ c c' Ω hτ
  have hnorm : ‖(𝓕⁻ D : L2R 3) - jumpL2 c hΩ hfin‖ = ‖D - 𝓕 (jumpL2 c hΩ hfin)‖ := by
    rw [← Lp.norm_fourier_eq]
    change ‖(Lp.fourierTransformₗᵢ R3 ℂ) ((Lp.fourierTransformₗᵢ R3 ℂ).symm D -
      jumpL2 c hΩ hfin)‖ = _
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hae : (fun x => (𝓕⁻ D : L2R 3) x - jumpContrast c Ω x) =ᵐ[volume]
      ((𝓕⁻ D : L2R 3) - jumpL2 c hΩ hfin : L2R 3) := by
    filter_upwards [Lp.coeFn_sub (𝓕⁻ D : L2R 3) (jumpL2 c hΩ hfin),
      jumpL2_coeFn c hΩ hfin] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm, hnorm]
  exact ENNReal.ofReal_le_ofReal hD

end Threshold

/-! ### Section 4: Box interfaces — exact Fourier transform and edge bounds -/

section BoxInterface

/-- Closed coordinate box `∏ⱼ [a j, b j] ⊆ ℝ³` (a polyhedral jump interface). -/
def jumpBox (a b : Fin 3 → ℝ) : Set R3 :=
  {x | ∀ j, x j ∈ Icc (a j) (b j)}

theorem jumpBox_eq_preimage (a b : Fin 3 → ℝ) :
    jumpBox a b = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Icc a b := by
  ext x
  simp [jumpBox, Pi.le_def, forall_and]

theorem measurableSet_jumpBox (a b : Fin 3 → ℝ) : MeasurableSet (jumpBox a b) := by
  rw [jumpBox_eq_preimage]
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable measurableSet_Icc

theorem volume_jumpBox (a b : Fin 3 → ℝ) :
    volume (jumpBox a b) = ∏ j, ENNReal.ofReal (b j - a j) := by
  rw [jumpBox_eq_preimage, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

/-- One-dimensional edge factor `∫_a^b e^{-2πi y t} dy` in closed form. -/
def edgeFactor (a b t : ℝ) : ℂ :=
  if t = 0 then ((b - a : ℝ) : ℂ) else
    (Complex.exp (((-2 * π * t * b : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-2 * π * t * a : ℝ) : ℂ) * Complex.I)) / (-2 * π * t * Complex.I)

theorem fourierChar_neg_mul (y t : ℝ) :
    ((𝐞 (-(y * t)) : Circle) : ℂ) = Complex.exp ((-2 * π * t * Complex.I) * y) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

theorem setIntegral_Icc_fourierChar {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ∫ y in Icc a b, ((𝐞 (-(y * t)) : Circle) : ℂ) = edgeFactor a b t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simp_rw [fourierChar_neg_mul]
  by_cases ht : t = 0
  · simp [edgeFactor, ht]
  · have hc : (-2 * π * t * Complex.I : ℂ) ≠ 0 := by
      have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc, edgeFactor]
    simp only [ht, ↓reduceIte]
    congr 2 <;> congr 1 <;> push_cast <;> ring

/-- **Exact Fourier transform of a box jump**: `𝓕 (c 1_Q) ξ = c ∏ⱼ edgeFactor (a j) (b j) (ξ j)`. -/
theorem fourier_jumpBox (c : ℂ) {a b : Fin 3 → ℝ} (hab : ∀ j, a j ≤ b j) (ξ : R3) :
    𝓕 (jumpContrast c (jumpBox a b)) ξ = c * ∏ j, edgeFactor (a j) (b j) (ξ j) := by
  have hpt : ∀ v : R3, 𝐞 (-⟪v, ξ⟫) • jumpContrast c (jumpBox a b) v =
      c * ∏ j, (Icc (a j) (b j)).indicator (fun y => ((𝐞 (-(y * ξ j)) : Circle) : ℂ)) (v j) := by
    intro v
    by_cases hv : v ∈ jumpBox a b
    · rw [jumpContrast, indicator_of_mem hv, Circle.smul_def, smul_eq_mul, mul_comm]
      congr 1
      rw [Finset.prod_congr rfl (fun j _ => indicator_of_mem (hv j) _)]
      simp_rw [fourierChar_neg_mul, ← Complex.exp_sum, Real.fourierChar_apply]
      congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · obtain ⟨j, hj⟩ : ∃ j, v j ∉ Icc (a j) (b j) := by
        by_contra h
        push Not at h
        exact hv h
      rw [jumpContrast, indicator_of_notMem hv, smul_zero,
        Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _), mul_zero]
  rw [Real.fourier_eq]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm _
  rw [← hmp.integral_comp']
  simp only [MeasurableEquiv.coe_toLp, PiLp.toLp_apply]
  rw [volume_pi, integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_Icc_fourierChar (hab j)]

/-- Edge bound by the side length: `‖edgeFactor a b t‖ ≤ b - a`. -/
theorem norm_edgeFactor_le_length {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ‖edgeFactor a b t‖ ≤ b - a := by
  rw [← setIntegral_Icc_fourierChar hab]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b) (C := 1)
    (f := fun y => ((𝐞 (-(y * t)) : Circle) : ℂ)) measure_Icc_lt_top
    (fun y _ => by simp)
  rwa [one_mul, Real.volume_real_Icc_of_le hab] at h

/-- High-frequency edge bound: `‖edgeFactor a b t‖ ≤ 1 / (π |t|)` for `t ≠ 0`. -/
theorem norm_edgeFactor_le_inv (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖edgeFactor a b t‖ ≤ 1 / (π * |t|) := by
  simp only [edgeFactor, ht, ↓reduceIte]
  rw [norm_div]
  have hden : ‖(-2 * π * t * Complex.I : ℂ)‖ = 2 * π * |t| := by
    simp [abs_of_pos Real.pi_pos]
  have hnum : ‖Complex.exp (((-2 * π * t * b : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-2 * π * t * a : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (((-2 * π * t * b : ℝ) : ℂ) * Complex.I)‖ +
          ‖Complex.exp (((-2 * π * t * a : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [hden]
  have hpos : 0 < 2 * π * |t| := by positivity
  calc _ ≤ 2 / (2 * π * |t|) := div_le_div_of_nonneg_right hnum hpos.le
    _ = 1 / (π * |t|) := by field_simp

/-- Combined edge bound `min (b - a) (1 / (π |t|))` (`b - a` at `t = 0`). -/
def edgeBound (a b t : ℝ) : ℝ :=
  if t = 0 then b - a else min (b - a) (1 / (π * |t|))

theorem norm_edgeFactor_le_edgeBound {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ‖edgeFactor a b t‖ ≤ edgeBound a b t := by
  rw [edgeBound]
  split_ifs with ht
  · exact norm_edgeFactor_le_length hab t
  · exact le_min (norm_edgeFactor_le_length hab t) (norm_edgeFactor_le_inv a b ht)

/-- **High-frequency Fourier bound for box jumps**: `‖𝓕 (c 1_Q) ξ‖ ≤ ‖c‖ ∏ⱼ edgeBound`. -/
theorem norm_fourier_jumpBox_le (c : ℂ) {a b : Fin 3 → ℝ} (hab : ∀ j, a j ≤ b j) (ξ : R3) :
    ‖𝓕 (jumpContrast c (jumpBox a b)) ξ‖ ≤ ‖c‖ * ∏ j, edgeBound (a j) (b j) (ξ j) := by
  rw [fourier_jumpBox c hab, norm_mul, norm_prod]
  gcongr with j
  exact norm_edgeFactor_le_edgeBound (hab j) _

/-- Face-normal (axis `0`) decay: `‖𝓕 (c 1_Q) ξ‖ ≤ ‖c‖ ℓ₁ ℓ₂ / (π |ξ₀|)` for `ξ₀ ≠ 0`. -/
theorem norm_fourier_jumpBox_le_axis (c : ℂ) {a b : Fin 3 → ℝ} (hab : ∀ j, a j ≤ b j)
    (ξ : R3) (h0 : ξ 0 ≠ 0) :
    ‖𝓕 (jumpContrast c (jumpBox a b)) ξ‖ ≤
      ‖c‖ * ((b 1 - a 1) * (b 2 - a 2)) / (π * |ξ 0|) := by
  rw [fourier_jumpBox c hab, norm_mul, norm_prod, Fin.prod_univ_three]
  have e0 := norm_edgeFactor_le_inv (a 0) (b 0) h0
  have e1 := norm_edgeFactor_le_length (hab 1) (ξ 1)
  have e2 := norm_edgeFactor_le_length (hab 2) (ξ 2)
  have hpos : 0 < π * |ξ 0| := by positivity
  rw [mul_div_assoc]
  gcongr
  calc ‖edgeFactor (a 0) (b 0) (ξ 0)‖ * ‖edgeFactor (a 1) (b 1) (ξ 1)‖ *
        ‖edgeFactor (a 2) (b 2) (ξ 2)‖
      ≤ 1 / (π * |ξ 0|) * (b 1 - a 1) * (b 2 - a 2) := by
        gcongr; exact mul_nonneg (by positivity) (sub_nonneg.mpr (hab 1))
    _ = (b 1 - a 1) * (b 2 - a 2) / (π * |ξ 0|) := by ring

/-- Generic-direction decay: `‖𝓕 (c 1_Q) ξ‖ ≤ ‖c‖ / (π³ |ξ₀ ξ₁ ξ₂|)` when every `ξⱼ ≠ 0`. -/
theorem norm_fourier_jumpBox_le_generic (c : ℂ) {a b : Fin 3 → ℝ} (hab : ∀ j, a j ≤ b j)
    (ξ : R3) (hξ : ∀ j, ξ j ≠ 0) :
    ‖𝓕 (jumpContrast c (jumpBox a b)) ξ‖ ≤ ‖c‖ * ∏ j, 1 / (π * |ξ j|) := by
  rw [fourier_jumpBox c hab, norm_mul, norm_prod]
  gcongr with j
  exact norm_edgeFactor_le_inv _ _ (hξ j)

/-- Face-normal probe frequency `t e₀`. -/
def normalProbe (t : ℝ) : R3 :=
  WithLp.toLp 2 ![t, 0, 0]

theorem norm_normalProbe (t : ℝ) : ‖normalProbe t‖ = |t| := by
  rw [normalProbe, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs]

/-- Exact edge value at the half-integer frequencies `t = (n + 1/2) / ℓ`. -/
theorem norm_edgeFactor_halfInteger {a b : ℝ} (hab : a < b) (n : ℕ) :
    ‖edgeFactor a b ((n + 1 / 2) / (b - a))‖ = 1 / (π * ((n + 1 / 2) / (b - a))) := by
  set t := ((n : ℝ) + 1 / 2) / (b - a)
  have hℓ : 0 < b - a := sub_pos.mpr hab
  have ht : 0 < t := by positivity
  have htl : t * (b - a) = n + 1 / 2 := by
    simp only [t]; field_simp
  simp only [edgeFactor, ht.ne', ↓reduceIte]
  have hsplit : (((-2 * π * t * b : ℝ) : ℂ) * Complex.I) =
      ((-2 * π * t * a : ℝ) : ℂ) * Complex.I + (-(n : ℂ) * (2 * π * Complex.I) +
        -(π * Complex.I)) := by
    have : (-2 * π * t * b : ℝ) = -2 * π * t * a - 2 * π * (t * (b - a)) := by ring
    rw [this, htl]
    push_cast
    ring
  have hexp : Complex.exp (((-2 * π * t * b : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((-2 * π * t * a : ℝ) : ℂ) * Complex.I) := by
    rw [hsplit, Complex.exp_add, Complex.exp_add, neg_mul (n : ℂ), Complex.exp_neg, Complex.exp_neg,
      Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp, norm_div]
  have hnum : ‖-Complex.exp (((-2 * π * t * a : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-2 * π * t * a : ℝ) : ℂ) * Complex.I)‖ = 2 := by
    rw [← neg_add', norm_neg, ← two_mul, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hden : ‖(-2 * π * t * Complex.I : ℂ)‖ = 2 * π * t := by
    simp [abs_of_pos Real.pi_pos, abs_of_pos ht]
  rw [hnum, hden]
  field_simp

/-- **Exact face-normal Fourier value of a box jump**: at `ξ = t e₀`, `t = (n + 1/2) / ℓ₀`,
`‖𝓕 (c 1_Q) ξ‖ = ‖c‖ ℓ₁ ℓ₂ / (π t)` — the decay along a face normal is exactly `|ξ|⁻¹`. -/
theorem norm_fourier_jumpBox_normal (c : ℂ) {a b : Fin 3 → ℝ} (hab : ∀ j, a j ≤ b j)
    (h0 : a 0 < b 0) (n : ℕ) :
    ‖𝓕 (jumpContrast c (jumpBox a b)) (normalProbe ((n + 1 / 2) / (b 0 - a 0)))‖ =
      ‖c‖ * ((b 1 - a 1) * (b 2 - a 2)) / (π * ((n + 1 / 2) / (b 0 - a 0))) := by
  rw [fourier_jumpBox c hab, norm_mul, norm_prod, Fin.prod_univ_three]
  simp only [normalProbe, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [norm_edgeFactor_halfInteger h0 n]
  simp only [edgeFactor, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (sub_nonneg.mpr (hab 1)), abs_of_nonneg (sub_nonneg.mpr (hab 2))]
  ring

/-- **No `O(|ξ|⁻²)` edge decay for box interfaces.** For a nondegenerate box and `c ≠ 0` there is
no `C` with `‖𝓕 (c 1_Q) ξ‖ ≤ C / ‖ξ‖²` for all `‖ξ‖ ≥ 1`. -/
theorem not_fourier_jumpBox_decay_sq {c : ℂ} (hc : c ≠ 0) {a b : Fin 3 → ℝ}
    (hab : ∀ j, a j < b j) :
    ¬ ∃ C : ℝ, ∀ ξ : R3, 1 ≤ ‖ξ‖ →
      ‖𝓕 (jumpContrast c (jumpBox a b)) ξ‖ ≤ C / ‖ξ‖ ^ 2 := by
  rintro ⟨C, hC⟩
  set K := ‖c‖ * ((b 1 - a 1) * (b 2 - a 2))
  have hK : 0 < K := by
    have := sub_pos.mpr (hab 1); have := sub_pos.mpr (hab 2)
    have := norm_pos_iff.mpr hc
    positivity
  have hℓ : 0 < b 0 - a 0 := sub_pos.mpr (hab 0)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (π * |C| / K) * (b 0 - a 0))
  set t := ((n : ℝ) + 1 / 2) / (b 0 - a 0)
  have htM : max 1 (π * |C| / K) < t := by
    rw [lt_div_iff₀ hℓ]; linarith
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) htM
  have htC : π * |C| / K < t := lt_of_le_of_lt (le_max_right _ _) htM
  have ht : 0 < t := by linarith
  have hnorm : ‖normalProbe t‖ = t := by rw [norm_normalProbe, abs_of_pos ht]
  have h := hC (normalProbe t) (by rw [hnorm]; exact ht1.le)
  rw [norm_fourier_jumpBox_normal c (fun j => (hab j).le) (hab 0) n, hnorm] at h
  -- `K / (π t) ≤ C / t²` gives `K t ≤ π C`, contradicting `t > π |C| / K`.
  have h1 : K * t ≤ π * C := by
    have hpt : 0 < π * t := by positivity
    rw [div_le_div_iff₀ hpt (by positivity)] at h
    nlinarith [Real.pi_pos]
  have h2 : π * |C| < K * t := by
    rw [div_lt_iff₀ hK] at htC; linarith
  linarith [le_abs_self C, Real.pi_pos, mul_le_mul_of_nonneg_left (le_abs_self C) Real.pi_pos.le]

end BoxInterface

/-! ### Section 5: Nonlinear CGO data — uniqueness and closed-form recovery of `(c, Ω)` -/

section CGOData

theorem memLp_top_jumpContrast (X : Set R3) (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) :
    MemLp (jumpContrast c Ω) ∞ ((volume : Measure R3).restrict X) :=
  (memLp_top_const c).indicator hΩ.nullMeasurableSet

/-- The jump `c 1_Ω` as a bounded contrast `η ∈ L^∞(X)`. -/
def jumpLInf (X : Set R3) (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) : LInfR3 X :=
  (memLp_top_jumpContrast X c hΩ).toLp _

theorem contrastExt_jumpLInf_ae {X : Set R3} (hX : MeasurableSet X) (c : ℂ) {Ω : Set R3}
    (hΩ : MeasurableSet Ω) (hΩX : Ω ⊆ X) :
    contrastExt X (jumpLInf X c hΩ) =ᵐ[volume] jumpContrast c Ω := by
  have h := (memLp_top_jumpContrast X c hΩ).coeFn_toLp
  rw [EventuallyEq, ae_restrict_iff' hX] at h
  filter_upwards [h] with x hx
  by_cases hxX : x ∈ X
  · rw [contrastExt, indicator_of_mem hxX]
    exact hx hxX
  · rw [contrastExt, indicator_of_notMem hxX, jumpContrast,
      indicator_of_notMem (fun h => hxX (hΩX h))]

theorem fourier_contrastExt_jumpLInf {X : Set R3} (hX : MeasurableSet X) (c : ℂ) {Ω : Set R3}
    (hΩ : MeasurableSet Ω) (hΩX : Ω ⊆ X) :
    𝓕 (contrastExt X (jumpLInf X c hΩ)) = 𝓕 (jumpContrast c Ω) := by
  ext ξ
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [contrastExt_jumpLInf_ae hX c hΩ hΩX] with x hx
  rw [hx]

/-- Two jumps that agree a.e. have the same height and the same interface up to a null set. -/
theorem jump_eq_of_ae_eq {c c' : ℂ} (hc : c ≠ 0) {Ω Ω' : Set R3} (hΩ : MeasurableSet Ω)
    (hpos : volume Ω ≠ 0) (h : jumpContrast c Ω =ᵐ[volume] jumpContrast c' Ω') :
    c = c' ∧ Ω =ᵐ[volume] Ω' := by
  have hne : (ae ((volume : Measure R3).restrict Ω)).NeBot :=
    ae_neBot.mpr (by rwa [Ne, Measure.restrict_eq_zero])
  obtain ⟨x, hxΩ, hx⟩ := ((ae_restrict_mem hΩ).and (ae_restrict_of_ae h)).exists
  rw [jumpContrast, indicator_of_mem hxΩ] at hx
  have hcc : c = c' := by
    by_cases hx' : x ∈ Ω'
    · rwa [jumpContrast, indicator_of_mem hx'] at hx
    · rw [jumpContrast, indicator_of_notMem hx'] at hx
      exact absurd hx hc
  refine ⟨hcc, ?_⟩
  subst hcc
  filter_upwards [h] with y hy
  simp only [jumpContrast] at hy
  by_cases h1 : y ∈ Ω <;> by_cases h2 : y ∈ Ω'
  · exact iff_of_true h1 h2
  · rw [indicator_of_mem h1, indicator_of_notMem h2] at hy
    exact absurd hy hc
  · rw [indicator_of_notMem h1, indicator_of_mem h2] at hy
    exact absurd hy.symm hc
  · exact iff_of_false h1 h2

/-- **Global CGO uniqueness for jump interfaces** (arbitrary strength, no Born smallness):
if the high-`s` Faddeev CGO transforms of `c 1_Ω` and `c' 1_Ω'` eventually agree at every
frequency, then `c = c'` and `Ω = Ω'` up to a Lebesgue-null set. -/
theorem jump_cgo_global_uniqueness {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {c c' : ℂ} (hc : c ≠ 0) {Ω Ω' : Set R3} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω')
    (hΩX : Ω ⊆ X) (hΩ'X : Ω' ⊆ X) (hpos : volume Ω ≠ 0)
    (hdata : ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoScatteringTransform hX hR hXsub k (jumpLInf X c hΩ) ξ s hRL =
        cgoScatteringTransform hX hR hXsub k (jumpLInf X c' hΩ') ξ s hRL) :
    c = c' ∧ Ω =ᵐ[volume] Ω' := by
  have heq := sylvester_uhlmann_global_uniqueness_3D hX hR hXsub hk hRL hdata
  refine jump_eq_of_ae_eq hc hΩ hpos ?_
  have h1 := contrastExt_jumpLInf_ae hX c hΩ hΩX
  have h2 := contrastExt_jumpLInf_ae hX c' hΩ' hΩ'X
  rw [heq] at h1
  exact h1.symm.trans h2

/-- **Jump mass from CGO data**: `lim_{s → ∞} (k²)⁻¹ t(0, k, s) = |Ω| c`. -/
theorem tendsto_cgo_zero_jumpMass {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) (hΩX : Ω ⊆ X) :
    Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransform hX hR hXsub k (jumpLInf X c hΩ) 0 s hRL)
      atTop (𝓝 ((volume.real Ω : ℂ) * c)) := by
  have h := tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk (jumpLInf X c hΩ) 0 hRL
  rwa [smul_zero, fourier_contrastExt_jumpLInf hX c hΩ hΩX,
    fourier_jumpContrast_zero c hΩ] at h

/-- **Quantitative `O(s⁻¹)` jump mass from CGO data** (explicit rate, any jump strength). -/
theorem norm_cgo_zero_sub_jumpMass_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {s L : ℝ} (hs : 0 < s)
    (hRL : 2 * R < L) (c : ℂ) {Ω : Set R3} (hΩ : MeasurableSet Ω) (hΩX : Ω ⊆ X)
    (hs_big : L * k ^ 2 * ‖jumpLInf X c hΩ‖ / (2 * Real.pi) < s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k (jumpLInf X c hΩ) 0 s hRL -
        (volume.real Ω : ℂ) * c‖ ≤
      L ^ 4 * k ^ 2 * ‖jumpLInf X c hΩ‖ ^ 2 /
        (2 * Real.pi * s - L * k ^ 2 * ‖jumpLInf X c hΩ‖) := by
  have h := norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk (jumpLInf X c hΩ) 0 hs
    hRL hs_big
  rwa [smul_zero, fourier_contrastExt_jumpLInf hX c hΩ hΩX,
    fourier_jumpContrast_zero c hΩ] at h

theorem volume_ne_top_of_subset {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {Ω : Set R3} (hΩX : Ω ⊆ X) : volume Ω ≠ ∞ := by
  refine (lt_of_le_of_lt (measure_mono (hΩX.trans hXsub)) ?_).ne
  rw [volume_closedBall_R3 0 hR.le]
  exact ENNReal.ofReal_lt_top

/-- **Closed-form jump-interface recovery from CGO data** (no prior on `c`, `|Ω|` or the shape
of `Ω`; arbitrary jump strength). Let `Φ` be the CGO limit data,
`Φ ((2π)⁻¹ ξ) = lim_{s → ∞} (k²)⁻¹ t(ξ, k, s)`. Then `Φ ∈ L²`, and
`c = ‖Φ‖₂² / conj (Φ 0)`, `|Ω| = ‖Φ 0‖² / ‖Φ‖₂²`, and `Ω =ᵐ {Re (𝓕⁻¹ Φ · conj c) > ‖c‖² / 2}`. -/
theorem jump_cgo_closedForm_recovery {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {c : ℂ} (hc : c ≠ 0) {Ω : Set R3} (hΩ : MeasurableSet Ω) (hΩX : Ω ⊆ X)
    (hpos : 0 < volume.real Ω) (Φ : R3 → ℂ)
    (hΦ : ∀ ξ : R3, Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransform hX hR hXsub k (jumpLInf X c hΩ) ξ s hRL)
      atTop (𝓝 (Φ ((2 * Real.pi)⁻¹ • ξ)))) :
    ∃ hΦ2 : MemLp Φ 2 volume,
      c = (((eLpNorm Φ 2 volume).toReal ^ 2 : ℝ) : ℂ) / conj (Φ 0) ∧
      volume.real Ω = ‖Φ 0‖ ^ 2 / (eLpNorm Φ 2 volume).toReal ^ 2 ∧
      Ω =ᵐ[volume] thresholdSet (𝓕⁻ (hΦ2.toLp Φ) : L2R 3) c := by
  have hfin := volume_ne_top_of_subset hR hXsub hΩX
  have hΦeq : Φ = 𝓕 (jumpContrast c Ω) := by
    ext ζ
    have h1 := hΦ ((2 * Real.pi) • ζ)
    have h2 := tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk (jumpLInf X c hΩ)
      ((2 * Real.pi) • ζ) hRL
    have hζ : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hζ] at h1 h2
    rw [tendsto_nhds_unique h1 h2, fourier_contrastExt_jumpLInf hX c hΩ hΩX]
  subst hΦeq
  set G : L2R 3 := 𝓕 (jumpL2 c hΩ hfin)
  have hint := integrable_jumpContrast c hΩ hfin
  have hmem := memLp_two_jumpContrast c hΩ hfin
  have hL2 : hmem.toLp (jumpContrast c Ω) = jumpL2 c hΩ hfin := by
    apply Lp.ext
    filter_upwards [hmem.coeFn_toLp, jumpL2_coeFn c hΩ hfin] with x h1 h2
    rw [h1, h2]
  have hae : 𝓕 (jumpContrast c Ω) =ᵐ[volume] (G : R3 → ℂ) := by
    have := fourier_ae_eq_L2_R3 hint hmem
    rwa [hL2] at this
  have hΦ2 : MemLp (𝓕 (jumpContrast c Ω)) 2 volume := (Lp.memLp G).ae_eq hae.symm
  have hG : hΦ2.toLp (𝓕 (jumpContrast c Ω)) = G := by
    apply Lp.ext
    filter_upwards [hΦ2.coeFn_toLp, hae] with x h1 h2
    rw [h1, h2]
  have hnorm : (eLpNorm (𝓕 (jumpContrast c Ω)) 2 volume).toReal = ‖G‖ := by
    rw [← Lp.norm_toLp _ hΦ2, hG]
  refine ⟨hΦ2, ?_, ?_, ?_⟩
  · rw [hnorm]
    exact jumpHeight_eq_closedForm hc hΩ hfin hpos
  · rw [hnorm]
    exact jumpVolume_eq_closedForm hc hΩ hfin hpos
  · rw [hG, ← measure_symmDiff_eq_zero_iff]
    have hτ : 0 < ‖c‖ / 2 - ‖c - c‖ := by
      rw [sub_self, norm_zero, sub_zero]; exact half_pos (norm_pos_iff.mpr hc)
    have h := volume_symmDiff_threshold_fourierData_le c c hΩ hfin G (ε := 0)
      (by rw [sub_self, norm_zero]) hτ
    rw [zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero] at h
    exact le_antisymm h (zero_le)

/-- **Non-vacuity witness**: the unit cube `[0, 1]³` is a measurable jump interface of volume `1`
inside `X = closedBall 0 2`, so every hypothesis of the CGO recovery theorems is satisfiable
(any `c ≠ 0`, `k ≠ 0`, `R = 2`, `L = 5`); its Fourier mass is `𝓕 (c 1_Q) 0 = c`. -/
theorem unitCube_jump_witness (c : ℂ) :
    MeasurableSet (jumpBox 0 1) ∧ volume.real (jumpBox 0 1) = 1 ∧
      jumpBox 0 1 ⊆ closedBall (0 : R3) 2 ∧ 2 * (2 : ℝ) < 5 ∧
      𝓕 (jumpContrast c (jumpBox 0 1)) 0 = c := by
  have hvol : volume.real (jumpBox (0 : Fin 3 → ℝ) 1) = 1 := by
    rw [measureReal_def, volume_jumpBox]
    simp
  refine ⟨measurableSet_jumpBox 0 1, hvol, ?_, by norm_num, ?_⟩
  · intro x hx
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hle : ∀ j, ‖x j‖ ^ 2 ≤ 1 := by
      intro j
      obtain ⟨h0, h1⟩ := hx j
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    calc √(∑ j, ‖x j‖ ^ 2) ≤ √4 := by
          apply Real.sqrt_le_sqrt
          rw [Fin.sum_univ_three]
          linarith [hle 0, hle 1, hle 2]
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [fourier_jumpContrast_zero c (measurableSet_jumpBox 0 1), hvol]
    simp

end CGOData

end MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D
