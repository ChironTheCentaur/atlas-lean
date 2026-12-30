/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalCapDuality3D

/-!
# The half-derivative bound for the flat cap form (BR-11g-7)

For the Euclidean metric, the cap form of `LensCapCarlemanInjectivity3D` controls the
half-derivative norm `N_h = capHalfNorm` of the global cap chart, with no loss of powers of `h`:
`κ N_h(F) ≤ h⁻³ Q_h(F)` for every bounded `F` on the cap, with `κ` independent of `h` and `F`.
This is the norm and the scaling of the box bound `hbox` in `lensCapCoercivity_of_boxes`.

## The proof

`form_eq_integral_freq` writes the form as an integral over `τ` of convolution forms of
`u e^{iτD/h}`, whose symbols are at least `c √h³ / (1 + τ² + h|ξ|²)`. A single slice has order `-2`,
so it does not control `N_h`; the half derivative comes from the integral over `τ`.

1. `slice_pairing`: a slice bounds pairings of `u e^{iτD/h}` with test functions `Φ`, with the norm
   `(1 + τ²) ‖Φ‖² + h ‖∇Φ‖²`.
2. `exists_chart_pull`: for `Φ` the pull-back of a function `G` in the chart, that norm is at most
   `C h²` times the integral of `|𝓕 G|²` with the weight `1 + τ² + 4π²|η|² + 4π² η₂² / h`
   (`chartW`). The normal frequency `η₂` costs `1/h`.
3. `integral_div_le_of_pairing`: so the slice bounds the integral of `|𝓕 u(η - τe₂/2π)|²` with
   the inverse of that weight.
4. `exists_freq_lower`: the integral over `τ` of the inverse weight at `ν + τe₂/2π` is at least
   `κ √h / √(lam + π²|ν|²)`. Only `|ν₂ + τ/2π| ≤ √h √(lam + π²|ν|²)` is used.

## Main results

* `exists_kernel_lower`: the bound for the exact flat kernel form.
* `exists_capForm_lower`: the bound for the cap form of the Euclidean metric.
* `hbox_of_capForm_lower`: the hypothesis `hbox` of `lensCapCoercivity_of_boxes` for the Euclidean
  metric, for every partition.
* `capWeight_admissible`: the weight meets the hypotheses `hWB`, `hWS` of that theorem.
* `exists_capForm_dual_lower`: `κ h (∫ e^{D/h} F φ)² ≤ ‖φ‖²_{H¹} Q_h(F)`. This uses the gain `h²`
  of `exists_cap_duality`, which the hypothesis `hdual` of the patching theorem does not carry, so
  the patching theorem itself returns `h³`.

## What is not proved

* Only the Euclidean metric is treated. The splitting over `τ` uses that lines are straight and that
  the depth is quadratic along them.
* The lens needs `d > 0` and `(1 - d²) r² < ((1 + d) r - η)²`, as in `GlobalCapDuality3D`.
* No upper bound for the form is proved, so optimality of the norm or of the power of `h` is not a
  theorem here.
* The defect bound, the summing bound and the integrability of `lensCapCoercivity_of_boxes` are not
  treated.

## References

No mathematical novelty is claimed: ellipticity of order `-1` of the localised normal operator is
due to G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent.
Math. 205 (2016), 83–120, and in the semiclassical form to A. Vasy, *A semiclassical approach to
geometric X-ray transforms in the presence of convexity*, arXiv:2012.14307.
-/

open MeasureTheory Set Filter Real SchwartzMap
open scoped Topology ENNReal ComplexConjugate FourierTransform SchwartzMap ContDiff LineDeriv
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapSymbol3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D

@[expose] public section

namespace MathlibExt.Analysis.Scattering.FlatCapFormBound3D

noncomputable section

/-! ## A dual norm from its pairings -/

/-- **Weighted duality.** If `|∫ Ḡ v|² ≤ M ∫ w |𝓕 G|²` for all Schwartz `G`, then
`∫ |𝓕 v|² / w ≤ M`. Here `𝓕 v` is smooth and `w ≥ 1` is smooth. -/
theorem integral_div_le_of_pairing {v : E3 → ℂ} (h1 : Integrable v) (h2 : MemLp v 2)
    (hs : ContDiff ℝ ∞ (𝓕 v)) {w : E3 → ℝ} (hw : ContDiff ℝ ∞ w) (hw1 : ∀ ξ, 1 ≤ w ξ) {M : ℝ}
    (hM : 0 ≤ M) (H : ∀ G : 𝓢(E3, ℂ),
      ‖∫ x, conj (G x) * v x‖ ^ 2 ≤ M * ∫ ξ, w ξ * ‖𝓕 G ξ‖ ^ 2) :
    ∫ ξ, ‖𝓕 v ξ‖ ^ 2 / w ξ ≤ M := by
  have hw0 : ∀ ξ, 0 < w ξ := fun ξ => one_pos.trans_le (hw1 ξ)
  have hv2 : Integrable fun ξ => ‖𝓕 v ξ‖ ^ 2 :=
    (memLp_two_fourier h1 h2).integrable_norm_pow two_ne_zero
  have hvw : Integrable fun ξ => ‖𝓕 v ξ‖ ^ 2 / w ξ := by
    refine hv2.mono' ((hs.continuous.norm.pow 2).div hw.continuous
      fun ξ => (hw0 ξ).ne').aestronglyMeasurable (.of_forall fun ξ => ?_)
    have := hw0 ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (hw1 ξ)
  let b : ℕ → ContDiffBump (0 : E3) := fun K => ⟨K + 1, K + 2, by positivity, by linarith⟩
  have hb1 : ∀ K ξ, b K ξ ≤ 1 := fun K ξ => (b K).le_one
  have hb0 : ∀ K ξ, 0 ≤ b K ξ := fun K ξ => (b K).nonneg
  have hA : ∀ K, ∫ ξ, b K ξ * (‖𝓕 v ξ‖ ^ 2 / w ξ) ≤ M := by
    intro K
    set A := ∫ ξ, b K ξ * (‖𝓕 v ξ‖ ^ 2 / w ξ) with hAdef
    have hgd : ContDiff ℝ ∞ fun ξ => ((b K ξ / w ξ : ℝ) : ℂ) * 𝓕 v ξ :=
      (Complex.ofRealCLM.contDiff.comp ((b K).contDiff.div hw fun ξ => (hw0 ξ).ne')).mul hs
    have hgc : HasCompactSupport fun ξ => ((b K ξ / w ξ : ℝ) : ℂ) * 𝓕 v ξ := by
      refine HasCompactSupport.intro (b K).hasCompactSupport.isCompact fun ξ hξ => ?_
      simp [image_eq_zero_of_notMem_tsupport hξ]
    set g : 𝓢(E3, ℂ) := hgc.toSchwartzMap hgd
    have hg : ∀ ξ, g ξ = ((b K ξ / w ξ : ℝ) : ℂ) * 𝓕 v ξ := fun ξ => rfl
    have hG : 𝓕 (𝓕⁻ g : 𝓢(E3, ℂ)) = g := FourierTransform.fourier_fourierInv_eq g
    have h := H (𝓕⁻ g)
    have e1 : ∫ x, conj ((𝓕⁻ g : 𝓢(E3, ℂ)) x) * v x = ((A : ℝ) : ℂ) := by
      rw [← integral_conj_mul_fourier_eq (𝓕⁻ g : 𝓢(E3, ℂ)).integrable
        ((𝓕⁻ g : 𝓢(E3, ℂ)).memLp 2) h1 h2, ← SchwartzMap.fourier_coe, hG, hAdef,
        ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only [hg, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
      push_cast; ring
    have hA0 : 0 ≤ A := integral_nonneg fun ξ => mul_nonneg (hb0 K ξ)
      (div_nonneg (sq_nonneg _) (hw0 ξ).le)
    rw [e1, hG, Complex.norm_real, Real.norm_of_nonneg hA0] at h
    have e2 : ∫ ξ, w ξ * ‖g ξ‖ ^ 2 ≤ A := by
      refine integral_mono_of_nonneg (.of_forall fun ξ => mul_nonneg (hw0 ξ).le (sq_nonneg _))
        (hvw.bdd_mul (c := 1) (b K).continuous.aestronglyMeasurable (.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (hb0 K ξ)]; exact hb1 K ξ)) (.of_forall fun ξ => ?_)
      have hwξ := hw0 ξ
      simp only [hg]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hb0 K ξ) hwξ.le)]
      have e : w ξ * (b K ξ / w ξ * ‖𝓕 v ξ‖) ^ 2 = b K ξ * (b K ξ * (‖𝓕 v ξ‖ ^ 2 / w ξ)) := by
        field_simp
      rw [e]
      exact mul_le_of_le_one_left (mul_nonneg (hb0 K ξ) (by positivity)) (hb1 K ξ)
    have h3 : A ^ 2 ≤ M * A := h.trans (mul_le_mul_of_nonneg_left e2 hM)
    by_contra hc
    nlinarith [not_le.1 hc]
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 v ξ‖ ^ 2 / w ξ)
    (F := fun K ξ => b K ξ * (‖𝓕 v ξ‖ ^ 2 / w ξ))
    (fun K => ((b K).continuous.aestronglyMeasurable.mul hvw.aestronglyMeasurable)) hvw
    (fun K => .of_forall fun ξ => ?_) (.of_forall fun ξ => ?_)) (Eventually.of_forall hA)
  · have := hw0 ξ
    rw [norm_mul, Real.norm_of_nonneg (hb0 K ξ), Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hb1 K ξ)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖ξ‖⌉₊] with K hK
    have : b K ξ = 1 := (b K).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact (Nat.ceil_le.1 hK).trans (by change (K : ℝ) ≤ K + 1; linarith))
    rw [this, one_mul]

/-- The Fourier transform of an integrable function with bounded support is smooth. -/
theorem contDiff_fourier_of_support {v : E3 → ℂ} (h1 : Integrable v) {T : ℝ}
    (hT : ∀ x, T < ‖x‖ → v x = 0) : ContDiff ℝ ∞ (𝓕 v) := by
  refine Real.contDiff_fourier fun n _ => ?_
  refine (h1.norm.const_mul (|T| ^ n)).mono' ((by fun_prop : Continuous fun x : E3 =>
    ‖x‖ ^ n).aestronglyMeasurable.mul h1.aestronglyMeasurable.norm) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hx : T < ‖x‖
  · simp [hT x hx]
  · have := (not_lt.1 hx).trans (le_abs_self T)
    gcongr

/-! ## Gradient energies -/

/-- The unit vectors. -/
abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The energy of one partial derivative, in frequency. -/
theorem integral_partial_sq (G : 𝓢(E3, ℂ)) (i : Fin 3) :
    ∫ x, ‖fderiv ℝ G x (ee i)‖ ^ 2 = ∫ ξ, 4 * π ^ 2 * (ξ i ^ 2 * ‖𝓕 G ξ‖ ^ 2) := by
  have h := SchwartzMap.integral_norm_sq_fourier (∂_{ee i} G : 𝓢(E3, ℂ))
  simp only [lineDerivOp_apply_eq_fderiv] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only
  rw [fourier_lineDeriv_eq, norm_mul, norm_mul, mul_pow, mul_pow]
  have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_right]
  simp; ring

theorem integrable_partial_freq (G : 𝓢(E3, ℂ)) (i : Fin 3) :
    Integrable fun ξ => 4 * π ^ 2 * (ξ i ^ 2 * ‖𝓕 G ξ‖ ^ 2) := by
  refine (((integrable_norm_sq_mul_sq (𝓕 G)).mono' ?_ (.of_forall fun ξ => ?_)).const_mul _)
  · exact ((by fun_prop : Continuous fun ξ : E3 => ξ i ^ 2).mul
      ((𝓕 G).continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have : ξ i ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le ξ i) 2
    gcongr

/-- The weight in the chart: `a + 4π²|η|² + 4π² η₂² / h`. -/
def chartW (a h : ℝ) (η : E3) : ℝ := a + 4 * π ^ 2 * ‖η‖ ^ 2 + 4 * π ^ 2 * η 2 ^ 2 / h

/-- The energy with the weight `chartW`. -/
def chartEnergy (a h : ℝ) (G : E3 → ℂ) : ℝ :=
  a * (∫ ζ, ‖G ζ‖ ^ 2) + (∑ i, ∫ ζ, ‖fderiv ℝ G ζ (ee i)‖ ^ 2) +
    h⁻¹ * ∫ ζ, ‖fderiv ℝ G ζ (ee 2)‖ ^ 2

theorem chartEnergy_eq (a h : ℝ) (G : 𝓢(E3, ℂ)) :
    chartEnergy a h G = ∫ η, chartW a h η * ‖𝓕 G η‖ ^ 2 := by
  have e : ∀ η, chartW a h η * ‖𝓕 G η‖ ^ 2 = a * ‖𝓕 G η‖ ^ 2 +
      (∑ i, 4 * π ^ 2 * (η i ^ 2 * ‖𝓕 G η‖ ^ 2)) + h⁻¹ * (4 * π ^ 2 * (η 2 ^ 2 * ‖𝓕 G η‖ ^ 2)) :=
    fun η => by
      rw [chartW, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      ring
  simp only [e]
  have i1 := (integrable_norm_sq (𝓕 G)).const_mul a
  have i2 := integrable_finsetSum Finset.univ fun i _ => integrable_partial_freq G i
  have i3 := (integrable_partial_freq G 2).const_mul h⁻¹
  have s1 := integral_add (i1.add i2) i3
  have s2 := integral_add i1 i2
  simp only [Pi.add_apply] at s1 s2
  rw [s1, s2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_partial_freq G i, chartEnergy]
  simp only [integral_partial_sq, SchwartzMap.integral_norm_sq_fourier]

/-! ## One frequency slice, with the scale kept -/

/-- **Pairing with a slice.** If `Re ŵ(ξ) ≥ c / (a + h |ξ|²)` then
`c |∫ Φ̄ V|² ≤ (a ‖Φ‖² + h ‖∇Φ‖²) Re ⟨V, w * V⟩` for `V ∈ L²`. -/
theorem slice_pairing {w : E3 → ℝ} (hw : Integrable w) {a c h : ℝ} (ha : 1 ≤ a) (hh : 0 ≤ h)
    (hc : 0 ≤ c) (hsym : ∀ ξ, c / (a + h * ‖ξ‖ ^ 2) ≤ (convSym w ξ).re) {V : E3 → ℂ}
    (hV : MemLp V 2) (Φ : 𝓢(E3, ℂ)) :
    c * ‖∫ x, conj (Φ x) * V x‖ ^ 2 ≤
      (a * (∫ x, ‖Φ x‖ ^ 2) + h * ∫ x, ‖fderiv ℝ Φ x‖ ^ 2) *
        (lineForm volume w (fun v => v) V V).re := by
  have hp1 : ∀ ξ : E3, 1 ≤ a + h * ‖ξ‖ ^ 2 := fun ξ =>
    ha.trans (le_add_of_nonneg_right (by positivity))
  have hp : ∀ ξ : E3, 0 < a + h * ‖ξ‖ ^ 2 := fun ξ => one_pos.trans_le (hp1 ξ)
  refine le_of_forall_schwartz (μ := (volume : Measure E3)) hw measurable_self (Φ.memLp 2)
    (fun f => ?_) hV
  have hIi : Integrable fun ξ => ‖𝓕 f ξ‖ ^ 2 / (a + h * ‖ξ‖ ^ 2) := by
    refine (integrable_norm_sq (𝓕 f)).mono' (((𝓕 f).continuous.norm.pow 2).div (by fun_prop)
      fun ξ => (hp ξ).ne').aestronglyMeasurable (.of_forall fun ξ => ?_)
    have := hp ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (hp1 ξ)
  have hJi : Integrable fun ξ => (a + h * ‖ξ‖ ^ 2) * ‖𝓕 Φ ξ‖ ^ 2 := by
    simp only [add_mul, mul_assoc]
    exact ((integrable_norm_sq (𝓕 Φ)).const_mul a).add
      ((integrable_norm_sq_mul_sq (𝓕 Φ)).const_mul h)
  have hP : ∫ x, conj (Φ x) * f x = ∫ ξ, conj (𝓕 Φ ξ) * 𝓕 f ξ := by
    have := SchwartzMap.integral_inner_fourier_fourier Φ f
    simp only [RCLike.inner_apply'] at this
    exact this.symm
  have hle : ‖∫ x, conj (Φ x) * f x‖ ≤ ∫ ξ, ‖𝓕 Φ ξ‖ * ‖𝓕 f ξ‖ := by
    rw [hP]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp
  have hJ : ∫ ξ, (a + h * ‖ξ‖ ^ 2) * ‖𝓕 Φ ξ‖ ^ 2 ≤
      a * (∫ x, ‖Φ x‖ ^ 2) + h * ∫ x, ‖fderiv ℝ Φ x‖ ^ 2 := by
    simp only [add_mul, mul_assoc]
    rw [integral_add ((integrable_norm_sq _).const_mul a)
      ((integrable_norm_sq_mul_sq _).const_mul h), integral_const_mul, integral_const_mul,
      SchwartzMap.integral_norm_sq_fourier]
    have h4 : 3 / (4 * π ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have h5 : 0 ≤ ∫ x, ‖fderiv ℝ Φ x‖ ^ 2 := integral_nonneg fun x => by positivity
    have := (integral_norm_sq_mul_fourier_le Φ).trans (mul_le_of_le_one_left h5 h4)
    gcongr
  have hS : c * (∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (a + h * ‖ξ‖ ^ 2)) ≤
      (lineForm volume w (fun v => v) f f).re := by
    obtain ⟨hi, he⟩ := lineForm_schwartz hw f
    rw [he, ← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_const_mul]
    refine integral_mono (hIi.const_mul c) hi.re fun ξ => ?_
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    calc c * (‖𝓕 f ξ‖ ^ 2 / (a + h * ‖ξ‖ ^ 2)) = ‖𝓕 f ξ‖ ^ 2 * (c / (a + h * ‖ξ‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsym ξ) (by positivity)
  have hI0 : 0 ≤ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (a + h * ‖ξ‖ ^ 2) :=
    integral_nonneg fun ξ => by have := hp ξ; positivity
  set E := a * (∫ x, ‖Φ x‖ ^ 2) + h * ∫ x, ‖fderiv ℝ Φ x‖ ^ 2
  have hE : 0 ≤ E := (integral_nonneg fun ξ => by have := hp ξ; positivity).trans hJ
  calc c * ‖∫ x, conj (Φ x) * f x‖ ^ 2
      ≤ c * (∫ ξ, ‖𝓕 Φ ξ‖ * ‖𝓕 f ξ‖) ^ 2 := by gcongr
    _ ≤ c * ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (a + h * ‖ξ‖ ^ 2)) *
          ∫ ξ, (a + h * ‖ξ‖ ^ 2) * ‖𝓕 Φ ξ‖ ^ 2) := mul_le_mul_of_nonneg_left
        (weighted_cauchy_schwarz (fun ξ => norm_nonneg _) (fun ξ => norm_nonneg _) hp hIi hJi) hc
    _ ≤ c * ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (a + h * ‖ξ‖ ^ 2)) * E) := by gcongr
    _ = E * (c * ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (a + h * ‖ξ‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hE

/-- The symbol of a slice, with the scale kept. -/
theorem capW_symbol_lower_scale {ψ : ℝ → ℝ} {h c : ℝ}
    (hsym : ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capKer ψ τ) ξ).re)
    (hh : 0 < h) (τ : ℝ) (ξ : E3) :
    √h ^ 3 * c / (1 + τ ^ 2 + h * ‖ξ‖ ^ 2) ≤ (convSym (capW ψ h τ) ξ).re := by
  rw [convSym_capW hh, Complex.re_ofReal_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((hsym τ (√h • ξ)).trans_eq' ?_) (by positivity)
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hh.le]

/-! ## The integral over the slice frequency -/

theorem weight_arith {lam p a b w s q L : ℝ} (hl : 0 < lam) (hp : 1 ≤ p)
    (hL : L = lam + p * (a ^ 2 + b ^ 2 + w ^ 2)) (hs : s ^ 2 ≤ L) (hq : q ≤ L) :
    1 + 4 * p * (s - w) ^ 2 + 4 * p * (a ^ 2 + b ^ 2 + s ^ 2) + 4 * p * q ≤
      (1 / lam + 200 * p) * L := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ p * a ^ 2 := by positivity
  have hb : 0 ≤ p * b ^ 2 := by positivity
  have hw : 0 ≤ p * w ^ 2 := by positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  have t1 : (1 : ℝ) ≤ 1 / lam * L := by
    rw [hL, mul_add, one_div, inv_mul_cancel₀ hl.ne']
    exact le_add_of_nonneg_right (by positivity)
  have t2 : p * (s - w) ^ 2 ≤ 2 * (p * s ^ 2) + 2 * (p * w ^ 2) := by
    nlinarith [mul_nonneg hp0.le (sq_nonneg (s + w))]
  have t3 : p * s ^ 2 ≤ p * L := mul_le_mul_of_nonneg_left hs hp0.le
  have t4 : p * q ≤ p * L := mul_le_mul_of_nonneg_left hq hp0.le
  have t5 : L ≤ p * L := le_mul_of_one_le_left hL0.le hp
  have t6 : p * a ^ 2 + p * b ^ 2 + p * w ^ 2 ≤ L := by rw [hL]; linarith
  linarith

/-- **The gain of half a derivative.** The slices with `|ν₂ + τ/2π| ≤ √h Λ`,
`Λ = √(lam + π²|ν|²)`, have weight at most a constant times `Λ²`, and their number is `√h Λ`. -/
theorem exists_freq_lower {lam : ℝ} (hl : 0 < lam) : ∃ κ : ℝ, 0 < κ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ ν : E3, ENNReal.ofReal (κ * √h / √(lam + π ^ 2 * ‖ν‖ ^ 2)) ≤
      ∫⁻ τ : ℝ, ENNReal.ofReal (chartW (1 + τ ^ 2) h (ν + (τ / (2 * π)) • ee 2))⁻¹ := by
  set C := 1 / lam + 200 * π ^ 2 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨4 * π / C, by positivity, fun h hh h1 ν => ?_⟩
  set Λ := √(lam + π ^ 2 * ‖ν‖ ^ 2) with hΛ
  have hΛ2 : Λ ^ 2 = lam + π ^ 2 * ‖ν‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hΛ0 : 0 < Λ := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 h1
  have hs2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  set I := Icc (2 * π * (-ν 2 - √h * Λ)) (2 * π * (-ν 2 + √h * Λ)) with hI
  have hpt : ∀ τ ∈ I, (C * Λ ^ 2)⁻¹ ≤ (chartW (1 + τ ^ 2) h (ν + (τ / (2 * π)) • ee 2))⁻¹ := by
    intro τ hτ
    set s := ν 2 + τ / (2 * π) with hs
    have hpi := Real.pi_pos
    have hτs : τ = 2 * π * (s - ν 2) := by rw [hs]; field_simp; ring
    have hsb : |s| ≤ √h * Λ := by
      rw [hτs] at hτ
      have h2 := le_of_mul_le_mul_left hτ.1 (by positivity)
      have h3 := le_of_mul_le_mul_left hτ.2 (by positivity)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hs2' : s ^ 2 ≤ h * Λ ^ 2 := by
      rw [← sq_abs, ← hs2, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hsb 2
    have hs3 : s ^ 2 / h ≤ Λ ^ 2 := by rw [div_le_iff₀ hh]; linarith
    have hs4 : s ^ 2 ≤ Λ ^ 2 := hs2'.trans (mul_le_of_le_one_left (sq_nonneg _) h1)
    have hn : ‖ν + (τ / (2 * π)) • ee 2‖ ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 + s ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hs]
    have hn2 : (ν + (τ / (2 * π)) • ee 2) 2 = s := by simp [hs]
    have hpos : 0 < chartW (1 + τ ^ 2) h (ν + (τ / (2 * π)) • ee 2) := by
      unfold chartW; positivity
    refine inv_anti₀ hpos ?_
    have hν : Λ ^ 2 = lam + π ^ 2 * (ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2) := by
      rw [hΛ2]; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    rw [chartW, hn, hn2]
    refine le_trans (le_of_eq ?_) (weight_arith hl (by nlinarith [Real.pi_gt_three]) hν hs4 hs3)
    nth_rewrite 1 [hτs]
    ring
  have hvol : volume I = ENNReal.ofReal (4 * π * (√h * Λ)) := by
    rw [hI, Real.volume_Icc]; congr 1; ring
  calc ENNReal.ofReal (4 * π / C * √h / Λ)
      = ENNReal.ofReal (C * Λ ^ 2)⁻¹ * volume I := by
        rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ = ∫⁻ _τ in I, ENNReal.ofReal (C * Λ ^ 2)⁻¹ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ τ in I, ENNReal.ofReal (chartW (1 + τ ^ 2) h (ν + (τ / (2 * π)) • ee 2))⁻¹ :=
        setLIntegral_mono' measurableSet_Icc fun τ hτ => ENNReal.ofReal_le_ofReal (hpt τ hτ)
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Modulation in the third coordinate translates the Fourier transform. -/
theorem fourier_modulate (τ : ℝ) (v : E3 → ℂ) (η : E3) :
    𝓕 (fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) * v ζ) η =
      𝓕 v (η - (τ / (2 * π)) • ee 2) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right]
  push_cast
  have := Real.pi_ne_zero
  simp
  field_simp
  ring

/-- **From the slices to the half norm.** If `Y τ` bounds the slice of `v` at `τ` with the weight
`chartW` and is integrable, then `√h ∫ |𝓕 v|² / √(lam + π²|ν|²)` is at most a constant times
`∫ Y`. -/
theorem exists_half_le_slices {lam : ℝ} (hl : 0 < lam) : ∃ κ : ℝ, 0 < κ ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ v : E3 → ℂ, Integrable v → MemLp v 2 → ∀ Y : ℝ → ℝ, Integrable Y →
      (∀ τ, ∫ η, ‖𝓕 (fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) * v ζ) η‖ ^ 2 /
        chartW (1 + τ ^ 2) h η ≤ Y τ) →
      κ * √h * ∫ ν, ‖𝓕 v ν‖ ^ 2 / √(lam + π ^ 2 * ‖ν‖ ^ 2) ≤ ∫ τ, Y τ := by
  obtain ⟨κ, hκ, hlow⟩ := exists_freq_lower hl
  refine ⟨κ, hκ, fun h hh h1 v hv1 hv2 Y hY hYb => ?_⟩
  have hcv : Continuous (𝓕 v) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hv1
  have hv : Integrable fun ξ => ‖𝓕 v ξ‖ ^ 2 :=
    (memLp_two_fourier hv1 hv2).integrable_norm_pow two_ne_zero
  have hW1 : ∀ τ η, 1 ≤ chartW (1 + τ ^ 2) h η := fun τ η => by
    have : 0 ≤ τ ^ 2 + 4 * π ^ 2 * ‖η‖ ^ 2 + 4 * π ^ 2 * η 2 ^ 2 / h := by positivity
    unfold chartW; linarith
  have hWc : Continuous fun q : E3 × ℝ => chartW (1 + q.2 ^ 2) h q.1 := by
    unfold chartW; fun_prop
  have hY0 : ∀ τ, 0 ≤ Y τ := fun τ => (integral_nonneg fun η => div_nonneg (sq_nonneg _)
    (zero_le_one.trans (hW1 τ η))).trans (hYb τ)
  -- one slice, translated
  have hslice : ∀ τ, ∫⁻ ν, ENNReal.ofReal (‖𝓕 v ν‖ ^ 2) *
      ENNReal.ofReal (chartW (1 + τ ^ 2) h (ν + (τ / (2 * π)) • ee 2))⁻¹ ≤
        ENNReal.ofReal (Y τ) := by
    intro τ
    have hi : Integrable fun η => ‖𝓕 v (η - (τ / (2 * π)) • ee 2)‖ ^ 2 /
        chartW (1 + τ ^ 2) h η := by
      refine (hv.comp_sub_right ((τ / (2 * π)) • ee 2)).mono' (Continuous.aestronglyMeasurable
        ((hcv.comp (by fun_prop)).norm.pow 2 |>.div (hWc.comp (by fun_prop : Continuous
          fun η : E3 => (η, τ))) fun η => (one_pos.trans_le (hW1 τ η)).ne'))
        (.of_forall fun η => ?_)
      have := hW1 τ η
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      exact div_le_self (sq_nonneg _) this
    have h2 := hYb τ
    simp only [fourier_modulate] at h2
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h2)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun η => div_nonneg (sq_nonneg _)
      (zero_le_one.trans (hW1 τ η))), ← lintegral_add_right_eq_self
        (fun η => ENNReal.ofReal (‖𝓕 v (η - (τ / (2 * π)) • ee 2)‖ ^ 2 / chartW (1 + τ ^ 2) h η))
        ((τ / (2 * π)) • ee 2)]
    refine lintegral_congr fun ν => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), add_sub_cancel_right]
    simp only [div_eq_mul_inv]
  have hhalf : Integrable fun ν => ‖𝓕 v ν‖ ^ 2 / √(lam + π ^ 2 * ‖ν‖ ^ 2) := by
    refine (hv.div_const √lam).mono' (Continuous.aestronglyMeasurable
      ((hcv.norm.pow 2).div (by fun_prop) fun ν => (Real.sqrt_pos.2 (by positivity)).ne'))
      (.of_forall fun ν => ?_)
    have := Real.sqrt_pos.2 hl
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hm2 : Measurable fun q : E3 × ℝ => ENNReal.ofReal (‖𝓕 v q.1‖ ^ 2) *
      ENNReal.ofReal (chartW (1 + q.2 ^ 2) h (q.1 + (q.2 / (2 * π)) • ee 2))⁻¹ := by
    have c1 : Continuous fun q : E3 × ℝ => ‖𝓕 v q.1‖ ^ 2 :=
      (hcv.comp continuous_fst).norm.pow 2
    have c2 : Continuous fun q : E3 × ℝ =>
        chartW (1 + q.2 ^ 2) h (q.1 + (q.2 / (2 * π)) • ee 2) :=
      hWc.comp (by fun_prop : Continuous fun q : E3 × ℝ => (q.1 + (q.2 / (2 * π)) • ee 2, q.2))
    exact c1.measurable.ennreal_ofReal.mul c2.measurable.inv.ennreal_ofReal
  have key : ENNReal.ofReal (κ * √h * ∫ ν, ‖𝓕 v ν‖ ^ 2 / √(lam + π ^ 2 * ‖ν‖ ^ 2)) ≤
      ENNReal.ofReal (∫ τ, Y τ) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hhalf.const_mul _)
      (.of_forall fun ν => by positivity), ofReal_integral_eq_lintegral_ofReal hY
      (.of_forall hY0)]
    calc _ ≤ ∫⁻ ν, ∫⁻ τ, ENNReal.ofReal (‖𝓕 v ν‖ ^ 2) *
          ENNReal.ofReal (chartW (1 + τ ^ 2) h (ν + (τ / (2 * π)) • ee 2))⁻¹ := by
          refine lintegral_mono fun ν => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine le_trans (le_of_eq ?_) (mul_le_mul_right (hlow h hh h1 ν) _)
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
      _ = ∫⁻ τ, ∫⁻ ν, ENNReal.ofReal (‖𝓕 v ν‖ ^ 2) *
          ENNReal.ofReal (chartW (1 + τ ^ 2) h (ν + (τ / (2 * π)) • ee 2))⁻¹ :=
          lintegral_lintegral_swap hm2.aemeasurable
      _ ≤ _ := lintegral_mono hslice
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hY0)).1 key

/-! ## Pulling a test function back by the chart -/

/-- A smooth cutoff to `p₂ ≥ ρ₁`, `|p| ≤ T`, supported in `p₂ ≥ ρ₁ / 2`, `|p| ≤ T + 1`. -/
theorem exists_chart_cutoff {T ρ₁ : ℝ} (hT : 0 < T) (hρ₁ : 0 < ρ₁) : ∃ θ : E3 → ℝ,
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ p, ρ₁ ≤ p 2 → ‖p‖ ≤ T → θ p = 1) ∧
      (∀ p, θ p ≠ 0 → ρ₁ / 2 < p 2 ∧ ‖p‖ < T + 1) ∧ ∀ p, |θ p| ≤ 1 := by
  let B : ContDiffBump (0 : E3) := ⟨T, T + 1, hT, by linarith⟩
  refine ⟨fun p => smoothTransition (2 * p 2 / ρ₁ - 1) * B p,
    ContDiff.mul (smoothTransition.contDiff.comp (by fun_prop)) B.contDiff,
    B.hasCompactSupport.mul_left, fun p h1 h2 => ?_, fun p hp => ⟨?_, ?_⟩, fun p => ?_⟩
  · simp only
    rw [B.one_of_mem_closedBall (by simpa using h2), mul_one]
    refine smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hρ₁]; linarith
  · by_contra hc
    refine hp ?_
    simp only
    rw [smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_iff₀ hρ₁]; linarith [not_lt.1 hc]
  · by_contra hc
    refine hp ?_
    simp only
    rw [B.zero_of_le_dist (by simpa using not_lt.1 hc), mul_zero]
  · simp only
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _), abs_of_nonneg B.nonneg]
    exact (mul_le_of_le_one_left B.nonneg (smoothTransition.le_one _)).trans B.le_one

/-- The density of `chartEnergy`. -/
def chartDens (a h : ℝ) (G : E3 → ℂ) (ζ : E3) : ℝ :=
  a * ‖G ζ‖ ^ 2 + (∑ i, ‖fderiv ℝ G ζ (ee i)‖ ^ 2) + h⁻¹ * ‖fderiv ℝ G ζ (ee 2)‖ ^ 2

theorem chartDens_nonneg {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (G : E3 → ℂ) (ζ : E3) :
    0 ≤ chartDens a h G ζ := by
  unfold chartDens; positivity

theorem integral_chartDens (a h : ℝ) (G : 𝓢(E3, ℂ)) :
    Integrable (chartDens a h G) ∧ ∫ ζ, chartDens a h G ζ = chartEnergy a h G := by
  have ip : ∀ i, Integrable fun ζ => ‖fderiv ℝ G ζ (ee i)‖ ^ 2 := fun i => by
    have := integrable_norm_sq (∂_{ee i} G : 𝓢(E3, ℂ))
    simpa only [lineDerivOp_apply_eq_fderiv] using this
  have i1 := (integrable_norm_sq G).const_mul a
  have i2 := integrable_finsetSum Finset.univ fun i _ => ip i
  have i3 := (ip 2).const_mul h⁻¹
  refine ⟨(i1.add i2).add i3, ?_⟩
  have s1 := integral_add (i1.add i2) i3
  have s2 := integral_add i1 i2
  simp only [Pi.add_apply] at s1 s2
  simp only [chartDens]
  rw [s1, s2, integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => ip i,
    chartEnergy]

theorem sq_three_arith {L A X Y Z T s h : ℝ} (hs : s ^ 2 = h) (hs0 : 0 < s)
    (h1 : h ≤ 1) :
    h * (L * A + (X / s + Y / s + T * (Z / h))) ^ 2 ≤
      4 * (1 + L ^ 2 + T ^ 2) * (A ^ 2 + (X ^ 2 + Y ^ 2 + Z ^ 2) + h⁻¹ * Z ^ 2) := by
  have e : h * (L * A + (X / s + Y / s + T * (Z / h))) ^ 2 =
      (s * (L * A) + X + Y + T * (Z / s)) ^ 2 := by
    rw [← hs]; field_simp; ring
  have e2 : h⁻¹ * Z ^ 2 = (Z / s) ^ 2 := by rw [← hs]; field_simp
  rw [e, e2]
  have h2 : (s * (L * A)) ^ 2 ≤ L ^ 2 * A ^ 2 := by
    rw [mul_pow, hs, mul_pow]; exact mul_le_of_le_one_left (by positivity) h1
  have h3 : (s * (L * A) + X + Y + T * (Z / s)) ^ 2 ≤
      4 * ((s * (L * A)) ^ 2 + X ^ 2 + Y ^ 2 + T ^ 2 * (Z / s) ^ 2) := by
    nlinarith [sq_nonneg (s * (L * A) - X), sq_nonneg (s * (L * A) - Y),
      sq_nonneg (s * (L * A) - T * (Z / s)), sq_nonneg (X - Y), sq_nonneg (X - T * (Z / s)),
      sq_nonneg (Y - T * (Z / s))]
  refine h3.trans ?_
  have p1 : 0 ≤ L ^ 2 * X ^ 2 + L ^ 2 * Y ^ 2 + L ^ 2 * Z ^ 2 + L ^ 2 * (Z / s) ^ 2 := by positivity
  have p2 : 0 ≤ T ^ 2 * A ^ 2 + T ^ 2 * X ^ 2 + T ^ 2 * Y ^ 2 + T ^ 2 * Z ^ 2 := by positivity
  nlinarith [sq_nonneg A, sq_nonneg Z, sq_nonneg (Z / s)]

/-- The pointwise bound for a function pulled back by the chart. -/
theorem pull_pointwise {h c T L a : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hT : 0 ≤ T) (ha : 1 ≤ a)
    {θ : E3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ1 : ∀ p, |θ p| ≤ 1) (hL : ∀ p, ‖fderiv ℝ θ p‖ ≤ L)
    (G : 𝓢(E3, ℂ)) {p : E3} (hp : ‖p‖ ≤ T) :
    a * ‖(θ p : ℂ) * G (chart h c p)‖ ^ 2 +
      h * ‖fderiv ℝ (fun p => (θ p : ℂ) * G (chart h c p)) p‖ ^ 2 ≤
        (1 + 4 * (1 + L ^ 2 + T ^ 2)) * chartDens a h G (chart h c p) := by
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL p)
  set q := chart h c p with hq
  set D := fderiv ℝ G q with hD
  have d1 : HasFDerivAt (fun p => (θ p : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ θ p) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (hθ.differentiable (by simp) p).hasFDerivAt
  have d2 : HasFDerivAt (fun p => G (chart h c p)) (D ∘L chartD h p) p :=
    G.differentiableAt.hasFDerivAt.comp p (hasFDerivAt_chart hh p)
  have hDc : ∀ v, ‖D (chartD h p v)‖ ≤
      (‖D (ee 0)‖ / √h + ‖D (ee 1)‖ / √h + T * (‖D (ee 2)‖ / h)) * ‖v‖ := by
    intro v
    have hvi : ∀ i, |v i| ≤ ‖v‖ := fun i => by simpa using PiLp.norm_apply_le v i
    have e : chartD h p v = (v 0 / √h) • ee 0 + (v 1 / √h) • ee 1 + (inner ℝ p v / h) • ee 2 := by
      rw [chartD_apply]; ext i; fin_cases i <;> simp
    have hi : |inner ℝ p v| ≤ T * ‖v‖ :=
      (abs_real_inner_le_norm p v).trans (by gcongr)
    rw [e, map_add, map_add, map_smul, map_smul, map_smul]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_div, abs_div, abs_of_pos hs0, abs_of_pos hh]
    calc _ ≤ ‖v‖ / √h * ‖D (ee 0)‖ + ‖v‖ / √h * ‖D (ee 1)‖ + T * ‖v‖ / h * ‖D (ee 2)‖ := by
          gcongr <;> exact hvi _
      _ = _ := by ring
  have hF : ‖fderiv ℝ (fun p => (θ p : ℂ) * G (chart h c p)) p‖ ≤
      L * ‖G q‖ + (‖D (ee 0)‖ / √h + ‖D (ee 1)‖ / √h + T * (‖D (ee 2)‖ / h)) := by
    have d3 : HasFDerivAt (fun p => (θ p : ℂ) * G (chart h c p)) _ p := d1.mul d2
    rw [d3.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h3 : ‖(θ p : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hθ1 p
    have h4 : ‖((fderiv ℝ θ p v : ℝ) : ℂ)‖ ≤ L * ‖v‖ := by
      rw [Complex.norm_real]
      exact ((fderiv ℝ θ p).le_opNorm v).trans (by gcongr; exact hL p)
    calc _ = ‖(θ p : ℂ) * D (chartD h p v) + G q * ((fderiv ℝ θ p v : ℝ) : ℂ)‖ := rfl
      _ ≤ ‖(θ p : ℂ)‖ * ‖D (chartD h p v)‖ + ‖G q‖ * ‖((fderiv ℝ θ p v : ℝ) : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * ((‖D (ee 0)‖ / √h + ‖D (ee 1)‖ / √h + T * (‖D (ee 2)‖ / h)) * ‖v‖) +
            ‖G q‖ * (L * ‖v‖) := by gcongr; exact hDc v
      _ = _ := by ring
  have k1 : ‖(θ p : ℂ) * G q‖ ^ 2 ≤ ‖G q‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 p)
  have k2 := sq_three_arith (L := L) (A := ‖G q‖) (X := ‖D (ee 0)‖) (Y := ‖D (ee 1)‖)
    (Z := ‖D (ee 2)‖) (T := T) (Real.sq_sqrt hh.le) hs0 h1
  have k3 : h * ‖fderiv ℝ (fun p => (θ p : ℂ) * G (chart h c p)) p‖ ^ 2 ≤ _ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2) hh.le).trans k2
  have k4 : ‖G q‖ ^ 2 + (‖D (ee 0)‖ ^ 2 + ‖D (ee 1)‖ ^ 2 + ‖D (ee 2)‖ ^ 2) +
      h⁻¹ * ‖D (ee 2)‖ ^ 2 ≤ chartDens a h G q := by
    rw [chartDens, Fin.sum_univ_three]
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg _) ha
  have k5 : a * ‖G q‖ ^ 2 ≤ chartDens a h G q := by
    rw [chartDens, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have k6 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 4 * (1 + L ^ 2 + T ^ 2))
  have k7 := mul_le_mul_of_nonneg_left k1 (zero_le_one.trans ha)
  linarith

/-- The change of variables of the chart, for vector valued functions. -/
theorem integral_chart_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h c : ℝ}
    (hh : 0 < h) {G : E3 → E} (hG : ∀ ζ ∉ chart h c '' upper, G ζ = 0) :
    ∫ ζ, G ζ = (h ^ 2)⁻¹ • ∫ p in upper, p 2 • G (chart h c p) := by
  have hinj : InjOn (chart h c) upper := fun p hp q hq hpq => by
    rw [← unchart_chart (c := c) hh hp, hpq, unchart_chart hh hq]
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upper
    (fun p _ => (hasFDerivAt_chart (c := c) hh p).hasFDerivWithinAt) hinj G
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hG] at h1
  rw [h1, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_upper fun p hp => ?_
  have hp' : 0 < p 2 := hp
  simp only [det_chartD hh]
  rw [abs_of_pos (by positivity), smul_smul]; congr 1; ring

/-- The weighted integral of a nonnegative density over the chart domain. -/
theorem chart_dens_le {h c : ℝ} (hh : 0 < h) {S : E3 → ℝ} (hS : Integrable S) (h0 : ∀ ζ, 0 ≤ S ζ) :
    IntegrableOn (fun p => p 2 * S (chart h c p)) upper ∧
      ∫ p in upper, p 2 * S (chart h c p) ≤ h ^ 2 * ∫ ζ, S ζ := by
  have hinj : InjOn (chart h c) upper := fun p hp q hq hpq => by
    rw [← unchart_chart (c := c) hh hp, hpq, unchart_chart hh hq]
  have hd := fun p (_ : p ∈ upper) =>
    (hasFDerivAt_chart (c := c) hh p).hasFDerivWithinAt (s := upper)
  have e : ∀ p ∈ upper, |(chartD h p).det| • S (chart h c p) =
      (h ^ 2)⁻¹ * (p 2 * S (chart h c p)) := fun p hp => by
    have hp' : 0 < p 2 := hp
    rw [det_chartD hh, abs_of_pos (by positivity), smul_eq_mul]; ring
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upper hd hinj S
  have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_upper
    hd hinj S).1 hS.integrableOn
  rw [setIntegral_congr_fun measurableSet_upper e, integral_const_mul] at h1
  have h3 : IntegrableOn (fun p => h ^ 2 * ((h ^ 2)⁻¹ * (p 2 * S (chart h c p)))) upper :=
    (h2.congr_fun e measurableSet_upper).const_mul (h ^ 2)
  constructor
  · refine h3.congr_fun (fun p _ => ?_) measurableSet_upper
    exact mul_inv_cancel_left₀ (by positivity) _
  · have h4 := setIntegral_le_integral (s := chart h c '' upper) hS (.of_forall h0)
    rw [h1, inv_mul_le_iff₀ (by positivity)] at h4
    exact h4

/-- **The pull-back of a test function.** For Schwartz `G` on the chart side there is a Schwartz
`Φ` that agrees with `G ∘ chart ∘ O` where `(O p)₂ ≥ ρ₁`, `|p| ≤ T`, and
`a ‖Φ‖² + h ‖∇Φ‖² ≤ C h² · (a ‖G‖² + ‖∇G‖² + h⁻¹ ‖∂₂ G‖²)`. -/
theorem exists_chart_pull {T ρ₁ : ℝ} (hT : 0 < T) (hρ₁ : 0 < ρ₁) : ∃ C : ℝ, 0 < C ∧
    ∀ h c : ℝ, 0 < h → h ≤ 1 → ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (G : 𝓢(E3, ℂ)), ∃ Φ : 𝓢(E3, ℂ),
      (∀ p, ρ₁ ≤ O p 2 → ‖p‖ ≤ T → Φ p = G (chart h c (O p))) ∧ ∀ a : ℝ, 1 ≤ a →
        a * (∫ p, ‖Φ p‖ ^ 2) + h * (∫ p, ‖fderiv ℝ Φ p‖ ^ 2) ≤ C * h ^ 2 * chartEnergy a h G := by
  obtain ⟨θ, hθd, hθc, hθ1, hθs, hθb⟩ := exists_chart_cutoff hT hρ₁
  obtain ⟨L, hL⟩ := (hθc.fderiv ℝ).exists_bound_of_continuous (hθd.continuous_fderiv (by simp))
  set C₀ := 1 + 4 * (1 + L ^ 2 + (T + 1) ^ 2) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨2 * C₀ / ρ₁, by positivity, fun h c hh h1 O G => ?_⟩
  set g : E3 → ℂ := fun p => (θ p : ℂ) * G (chart h c p) with hg
  have hcd : ContDiff ℝ ∞ (chart h c) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (by fun_prop : ContDiff ℝ ∞ fun p : E3 => p 0 / √h)
    · exact (by fun_prop : ContDiff ℝ ∞ fun p : E3 => p 1 / √h)
    · exact ((contDiff_norm_sq ℝ).sub contDiff_const).div_const (2 * h)
  have hgd : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp hθd).mul (G.smooth'.comp hcd)
  have hgc : HasCompactSupport g :=
    (hθc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right
  have hOd : ContDiff ℝ ∞ fun p => g (O p) := hgd.comp O.contDiff
  have hOc : HasCompactSupport fun p => g (O p) := hgc.comp_homeomorph O.toHomeomorph
  refine ⟨hOc.toSchwartzMap hOd, fun p h2 h3 => ?_, fun a ha => ?_⟩
  · change (θ (O p) : ℂ) * G (chart h c (O p)) = _
    rw [hθ1 _ h2 (by simpa using h3)]; simp
  have hint : ∀ H : E3 → ℝ, ∫ p, H (O p) = ∫ p, H p := fun H =>
    O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding H
  set gs : 𝓢(E3, ℂ) := hgc.toSchwartzMap hgd
  have n1 : ∫ p, ‖(hOc.toSchwartzMap hOd : 𝓢(E3, ℂ)) p‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 :=
    hint fun p => ‖g p‖ ^ 2
  have n2 : ∫ p, ‖fderiv ℝ (hOc.toSchwartzMap hOd : 𝓢(E3, ℂ)) p‖ ^ 2 ≤
      ∫ p, ‖fderiv ℝ g p‖ ^ 2 := by
    rw [← hint fun p => ‖fderiv ℝ g p‖ ^ 2]
    refine integral_mono (integrable_norm_fderiv_sq _)
      ((O.measurePreserving.integrable_comp_emb O.toHomeomorph.measurableEmbedding).2
        (integrable_norm_fderiv_sq gs)) fun p => ?_
    have d : HasFDerivAt (fun p => g (O p))
        (fderiv ℝ g (O p) ∘L (O.toContinuousLinearEquiv : E3 →L[ℝ] E3)) p :=
      (hgd.differentiable (by simp) (O p)).hasFDerivAt.comp p
        O.toContinuousLinearEquiv.hasFDerivAt
    have e : fderiv ℝ (hOc.toSchwartzMap hOd : 𝓢(E3, ℂ)) p =
        fderiv ℝ g (O p) ∘L (O.toContinuousLinearEquiv : E3 →L[ℝ] E3) := d.fderiv
    simp only [e]
    refine pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_) 2
    refine ((fderiv ℝ g (O p)).le_opNorm _).trans_eq ?_
    congr 1
    exact O.norm_map v
  obtain ⟨hSi, hSe⟩ := integral_chartDens a h G
  have hS0 : ∀ ζ, 0 ≤ chartDens a h G ζ := chartDens_nonneg (by linarith) hh.le G
  obtain ⟨hci, hcl⟩ := chart_dens_le (c := c) hh hSi hS0
  have hi : Integrable fun p => a * ‖g p‖ ^ 2 + h * ‖fderiv ℝ g p‖ ^ 2 :=
    ((integrable_norm_sq gs).const_mul a).add ((integrable_norm_fderiv_sq gs).const_mul h)
  have hoff : ∀ p, ¬ (ρ₁ / 2 ≤ p 2 ∧ ‖p‖ ≤ T + 1) → g =ᶠ[𝓝 p] fun _ => 0 := by
    intro p hp
    have hc2 : Continuous fun p : E3 => p 2 := by fun_prop
    have ho : ∀ᶠ y in 𝓝 p, ¬ (ρ₁ / 2 < y 2 ∧ ‖y‖ < T + 1) := by
      rcases not_and_or.1 hp with h2 | h2
      · filter_upwards [(isOpen_lt hc2 continuous_const).mem_nhds (not_le.1 h2)] with y hy h3
        exact lt_asymm hy h3.1
      · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 h2)]
          with y hy h3
        exact lt_asymm hy h3.2
    filter_upwards [ho] with y hy
    have : θ y = 0 := by_contra fun h => hy (hθs y h)
    simp [hg, this]
  have hpt : ∀ p, a * ‖g p‖ ^ 2 + h * ‖fderiv ℝ g p‖ ^ 2 ≤
      upper.indicator (fun p => 2 * C₀ / ρ₁ * (p 2 * chartDens a h G (chart h c p))) p := by
    intro p
    by_cases hp : ρ₁ / 2 ≤ p 2 ∧ ‖p‖ ≤ T + 1
    · have hp2 : p ∈ upper := lt_of_lt_of_le (by positivity) hp.1
      rw [indicator_of_mem hp2]
      refine (pull_pointwise hh h1 (by positivity) ha hθd hθb hL G hp.2).trans ?_
      have h5 : C₀ * 1 ≤ C₀ * (2 / ρ₁ * p 2) := by
        gcongr
        rw [div_mul_eq_mul_div, one_le_div hρ₁]; linarith [hp.1]
      have := mul_le_mul_of_nonneg_right h5 (hS0 (chart h c p))
      calc _ = C₀ * 1 * chartDens a h G (chart h c p) := by rw [mul_one]
        _ ≤ _ := this
        _ = _ := by ring
    · have h6 := hoff p hp
      have h7 : fderiv ℝ g p = 0 := by rw [h6.fderiv_eq, fderiv_fun_const]; rfl
      rw [h6.self_of_nhds, h7]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      refine indicator_nonneg (fun q hq => ?_) p
      have hq' : 0 < q 2 := hq
      have := hS0 (chart h c q)
      positivity
  calc _ ≤ a * (∫ p, ‖g p‖ ^ 2) + h * ∫ p, ‖fderiv ℝ g p‖ ^ 2 := by rw [n1]; gcongr
    _ = ∫ p, (a * ‖g p‖ ^ 2 + h * ‖fderiv ℝ g p‖ ^ 2) := by
        have := integral_add ((integrable_norm_sq gs).const_mul a)
          ((integrable_norm_fderiv_sq gs).const_mul h)
        rw [integral_const_mul, integral_const_mul] at this
        exact this.symm
    _ ≤ ∫ p, upper.indicator
          (fun p => 2 * C₀ / ρ₁ * (p 2 * chartDens a h G (chart h c p))) p :=
        integral_mono hi ((integrable_indicator_iff measurableSet_upper).2 (hci.const_mul _)) hpt
    _ = 2 * C₀ / ρ₁ * ∫ p in upper, p 2 * chartDens a h G (chart h c p) := by
        rw [integral_indicator measurableSet_upper, integral_const_mul]
    _ ≤ 2 * C₀ / ρ₁ * (h ^ 2 * chartEnergy a h G) := by rw [← hSe]; gcongr
    _ = _ := by ring

/-! ## The lower bound for the kernel form -/

section Main

variable {h d r η ρ₁ lam c : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3} {F : E3 → ℝ}

/-- The function in the chart has bounded support. -/
theorem scaled_cap_support (hF : CapFn x₀ d r η F) (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r)
    (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) (c : ℝ) :
    ∃ B : ℝ, ∀ ζ, B < ‖ζ‖ → scaled h c (framed O x₀ d F) ζ = 0 := by
  obtain ⟨-, ⟨m, hm⟩, hF0⟩ := hF
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hcap : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra hc; exact hz (hF0 z hc)
  have hb : InBox O x₀ d h ((1 + d) * r / √h) ρ₁ F := by
    intro z hz
    refine ⟨?_, hlens z (hcap z hz)⟩
    rw [div_pow, Real.sq_sqrt hh.le, div_mul_cancel₀ _ hh.ne']
    have h1 : ‖O (z + d • x₀)‖ ≤ (1 + d) * r := by
      rw [O.norm_map]
      have h2 := norm_add_le z (d • x₀)
      rw [norm_smul, hx, Real.norm_of_nonneg hd] at h2
      linarith [(hcap z hz).1]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sq_eq_tanSq] at h2
    nlinarith [sq_nonneg (O (z + d • x₀) 2)]
  obtain ⟨-, B, -, h2⟩ := scaled_bound (c := c) hh hρ₁ (by positivity) hb
    (fun z hz => hF0 z fun hc => absurd hc.1 (not_le.2 hz)) hx hd hm
  exact ⟨B, fun ζ hζ => h2 ζ (by simpa using hζ)⟩

/-- **The pairing in the chart is the pairing with the phased function**, up to `h²` and a phase. -/
theorem pairing_chart (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) {T : ℝ}
    (hT : (1 + d) * r ≤ T) (τ : ℝ) {G Φ : E3 → ℂ}
    (hΦ : ∀ p, ρ₁ ≤ O p 2 → ‖p‖ ≤ T → Φ p = G (chart h c (O p))) :
    ∫ ζ, conj (G ζ) * (Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) *
      (scaled h c (framed O x₀ d F) ζ : ℂ)) =
        (((h ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp ((-(τ * (c ^ 2 / (2 * h))) : ℝ) * Complex.I) *
          ∫ p, conj (Φ p) * phased h τ (capU x₀ d c h F) p) := by
  set f := framed O x₀ d F with hf
  have hcap : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra hc; exact hz (hF0 z hc)
  have hfO : ∀ p, f (O p) = F (p - d • x₀) := fun p => by simp [hf, framed]
  have hsup : ∀ p, F (p - d • x₀) ≠ 0 → ρ₁ ≤ O p 2 ∧ ‖p‖ ≤ T := fun p hp => by
    have h1 := hcap _ hp
    have h2 := hlens _ h1
    rw [sub_add_cancel] at h2
    refine ⟨h2, le_trans ?_ hT⟩
    have h3 := norm_add_le (p - d • x₀) (d • x₀)
    rw [sub_add_cancel, norm_smul, hx, Real.norm_of_nonneg hd] at h3
    linarith [h1.1]
  have hfu : ∀ p, f p ≠ 0 → p ∈ upper := fun p hp => by
    have e := hfO (O.symm p)
    rw [O.apply_symm_apply] at e
    have h1 := (hsup (O.symm p) (e ▸ hp)).1
    rw [O.apply_symm_apply] at h1
    exact hρ₁.trans_le h1
  rw [integral_chart_smul (c := c) hh fun ζ hζ => by
    rw [scaled, unchart_two_eq_zero hh hζ, div_zero]; simp]
  rw [← Complex.coe_smul, smul_eq_mul]
  congr 1
  rw [← integral_const_mul]
  set H : E3 → ℂ := fun p => conj (G (chart h c p)) *
    (Complex.exp ((τ * chart h c p 2 : ℝ) * Complex.I) *
      ((Real.exp (chart h c p 2) * f p : ℝ) : ℂ)) with hH
  have e1 : ∫ p in upper, p 2 • (conj (G (chart h c p)) *
      (Complex.exp ((τ * chart h c p 2 : ℝ) * Complex.I) * (scaled h c f (chart h c p) : ℂ))) =
        ∫ p in upper, H p := by
    refine setIntegral_congr_fun measurableSet_upper fun p hp => ?_
    have hp' : p 2 ≠ 0 := (show 0 < p 2 from hp).ne'
    simp only [hH, scaled_chart hh hp, Complex.real_smul]
    have : ((Real.exp (chart h c p 2) * f p : ℝ) : ℂ) =
        (p 2 : ℂ) * ((Real.exp (chart h c p 2) * f p / p 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hp']
    rw [this]; ring
  rw [e1, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
    simp [hH, not_imp_comm.1 (hfu p) hp],
    ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding H]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [hH, hfO, phased, capU, phase, chart_two, O.norm_map]
  by_cases h0 : F (p - d • x₀) = 0
  · simp [h0]
  obtain ⟨h2, h3⟩ := hsup p h0
  rw [hΦ p h2 h3]
  have e2 : Complex.exp ((τ * ((‖p‖ ^ 2 - c ^ 2) / (2 * h)) : ℝ) * Complex.I) =
      Complex.exp ((-(τ * (c ^ 2 / (2 * h))) : ℝ) * Complex.I) *
        Complex.exp ((τ * (‖p‖ ^ 2 / (2 * h)) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e2, show (‖p‖ ^ 2 - c ^ 2) / 2 / h = (‖p‖ ^ 2 - c ^ 2) / (2 * h) by rw [div_div]]
  ring

/-- `u = e^{D/h} F` is bounded with bounded support. -/
theorem capU_bound (hF : CapFn x₀ d r η F) (hh : 0 < h) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (c : ℝ) :
    Measurable (capU x₀ d c h F) ∧ (∃ m, ∀ p, |capU x₀ d c h F p| ≤ m) ∧
      ∀ p, (1 + d) * r + 1 < ‖p‖ → capU x₀ d c h F p = 0 := by
  obtain ⟨hFm, ⟨m, hm⟩, hF0⟩ := hF
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have huz : ∀ p, (1 + d) * r + 1 < ‖p‖ → capU x₀ d c h F p = 0 := fun p hp => by
    rw [capU, hF0 _ fun hc => ?_, mul_zero]
    have h3 := norm_add_le (p - d • x₀) (d • x₀)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hd, hx] at h3
    linarith [hc.1]
  refine ⟨by unfold capU; fun_prop,
    ⟨Real.exp ((((1 + d) * r + 1) ^ 2 - c ^ 2) / 2 / h) * m, fun p => ?_⟩, huz⟩
  by_cases hp : (1 + d) * r + 1 < ‖p‖
  · rw [huz p hp, abs_zero]; positivity
  · rw [capU, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h4 := pow_le_pow_left₀ (norm_nonneg p) (not_lt.1 hp) 2
    gcongr
    exact hm _

/-- **The lower bound for the exact flat kernel form**: it controls `h⁴` times the half norm
in the global chart, with a constant independent of `h`. -/
theorem exists_kernel_lower {ε c₀ : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ}
    (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) (hψ0 : ∀ l, 0 ≤ ψ l) (hc₀ : 0 < c₀)
    (hsym : ∀ τ (ξ : E3), c₀ / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capKer ψ τ) ξ).re)
    (hl : 0 < lam) (hr : 0 < r) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) (c : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ F, CapFn x₀ d r η F →
      κ * h ^ 4 * capHalfNorm lam O x₀ d c h F ≤
        ∫ p, ∫ v, capU x₀ d c h F p * capU x₀ d c h F (p + v) *
          wK ψ (‖v‖ / √h) (depthDiff h p v) := by
  set T := (1 + d) * r + 1 with hT
  obtain ⟨C, hC, hpull⟩ := exists_chart_pull (T := T) (by positivity) hρ₁
  obtain ⟨κ, hκ, hhalf⟩ := exists_half_le_slices hl
  refine ⟨κ * c₀ / (C * π), by positivity, fun h hh h1 F hF => ?_⟩
  obtain ⟨hUm, ⟨m, hm⟩, hU0⟩ := capU_bound hF hh hx hd c
  obtain ⟨hi, hJ⟩ := form_eq_integral_freq H he hψ hψ0 hh hUm hm hU0
  set U := capU x₀ d c h F
  set J := ∫ p, ∫ v, U p * U (p + v) * wK ψ (‖v‖ / √h) (depthDiff h p v)
  set q := fun τ => (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ U) (phased h τ U)).re
    with hq
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  have hs2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  have hq0 : ∀ τ, 0 ≤ q τ := fun τ =>
    (lineForm_coercive (integrable_capW H hh τ) (A := 1 + τ ^ 2)
      (by nlinarith [sq_nonneg τ]) (by positivity) (capW_symbol_lower hc₀.le hsym hh h1 τ)
      (memLp_phased h τ hUm hm hU0)).1
  obtain ⟨hu1, hu2⟩ := scaled_cap_mem hF hh hρ₁ hx hd hlens c
  obtain ⟨B, hB⟩ := scaled_cap_support hF hh hρ₁ hx hd hlens c
  set A := C * h ^ 2 / (√h ^ 3 * c₀ * h ^ 4) with hA
  have hslice : ∀ τ, ∫ ξ, ‖𝓕 (fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) *
      (scaled h c (framed O x₀ d F) ζ : ℂ)) ξ‖ ^ 2 / chartW (1 + τ ^ 2) h ξ ≤ A * q τ := by
    intro τ
    have hec : Continuous fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) := by fun_prop
    have hv1 : Integrable fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) *
        (scaled h c (framed O x₀ d F) ζ : ℂ) :=
      hu1.bdd_mul (c := 1) hec.aestronglyMeasurable
        (.of_forall fun ζ => (Complex.norm_exp_ofReal_mul_I _).le)
    have hv2 : MemLp (fun ζ : E3 => Complex.exp ((τ * ζ 2 : ℝ) * Complex.I) *
        (scaled h c (framed O x₀ d F) ζ : ℂ)) 2 :=
      hu2.mono hv1.aestronglyMeasurable (.of_forall fun ζ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    refine integral_div_le_of_pairing hv1 hv2
      (contDiff_fourier_of_support hv1 fun x hx' => by rw [hB x hx']; simp) ?_ (fun ξ => ?_)
      (mul_nonneg (by positivity) (hq0 τ)) fun G => ?_
    · unfold chartW
      exact (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).add (by fun_prop)
    · have : 0 ≤ τ ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2 + 4 * π ^ 2 * ξ 2 ^ 2 / h := by positivity
      unfold chartW; linarith
    obtain ⟨Φ, hΦ, hΦE⟩ := hpull h c hh h1 O G
    have k1 := slice_pairing (integrable_capW H hh τ) (a := 1 + τ ^ 2)
      (by nlinarith [sq_nonneg τ]) hh.le (by positivity) (capW_symbol_lower_scale hsym hh τ)
      (memLp_phased h τ hUm hm hU0) Φ
    have k2 := mul_le_mul_of_nonneg_right (hΦE (1 + τ ^ 2) (by nlinarith [sq_nonneg τ])) (hq0 τ)
    rw [pairing_chart hh hρ₁ hF.2.2 hx hd hlens (by linarith : (1 + d) * r ≤ T) τ hΦ, norm_mul,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← chartEnergy_eq, mul_pow]
    set X := ‖∫ p, conj (Φ p) * phased h τ U p‖ ^ 2
    have k3 : √h ^ 3 * c₀ * X ≤ C * h ^ 2 * chartEnergy (1 + τ ^ 2) h G * q τ := k1.trans k2
    have k4 : X ≤ C * h ^ 2 * chartEnergy (1 + τ ^ 2) h G * q τ / (√h ^ 3 * c₀) := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact k3
    calc _ ≤ ((h ^ 2)⁻¹) ^ 2 * (C * h ^ 2 * chartEnergy (1 + τ ^ 2) h G * q τ / (√h ^ 3 * c₀)) := by
          gcongr
      _ = _ := by rw [hA]; field_simp
  have hfin := hhalf h hh h1 _ hu1 hu2 _ (hi.const_mul A) hslice
  rw [integral_const_mul, hJ] at hfin
  change κ * √h * capHalfNorm lam O x₀ d c h F ≤ A * (π * J) at hfin
  set N := capHalfNorm lam O x₀ d c h F
  have h5 : √h ^ 4 = h ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hs2]
  calc κ * c₀ / (C * π) * h ^ 4 * N
      = (√h ^ 3 * c₀ * h ^ 4 / (C * π * h ^ 2)) * (κ * √h * N) := by
        have : √h ^ 3 * √h = h ^ 2 := by rw [← h5]; ring
        have e : (√h ^ 3 * c₀ * h ^ 4 / (C * π * h ^ 2)) * (κ * √h * N) =
            (√h ^ 3 * √h) * (c₀ * h ^ 4 * κ * N) / (C * π * h ^ 2) := by ring
        rw [e, this]; field_simp
    _ ≤ (√h ^ 3 * c₀ * h ^ 4 / (C * π * h ^ 2)) * (A * (π * J)) := by gcongr
    _ = J := by rw [hA]; field_simp

end Main

/-! ## The form bound for the flat lens cap -/

section Cap

open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

variable {r₀ R r d η lam : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}

/-- **The form bound for the Euclidean metric**: `κ N_h(F) ≤ h⁻³ Q_h(F)` for every bounded
`F` on the cap, with `κ` independent of `h` and `F`, for the norm `N_h = capHalfNorm` of the global
chart and an admissible weight. -/
theorem exists_capForm_lower (hR : 0 < R) (hrR : r ≤ R) (hr : 0 < r) (hx : ‖x₀‖ = r) (hd : 0 < d)
    (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η) (hlens : (1 - d ^ 2) * r ^ 2 < ((1 + d) * r - η) ^ 2)
    (hO : O x₀ = r • EuclideanSpace.single 2 1) (hl : 0 < lam) :
    ∃ (S h₀ κ : ℝ) (ψ : ℝ → ℝ), 0 < S ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < κ ∧ Continuous ψ ∧
      (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧ (∀ l, S ≤ |l| → ψ l = 0) ∧
      (∀ h ∈ Ioo 0 h₀, (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) ∧
      ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
        κ * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F ≤
          (h ^ 3)⁻¹ * capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F := by
  obtain ⟨S, c₀, ε, ψ, g₁, g₂, g₃, hS1, hc₀, hψ, he, hψb, hψ0, H, hsym⟩ := exists_cutoff_symbol
  have hdr : 0 ≤ d * r := by positivity
  have hρ : 0 ≤ (1 + d) * r - η := by nlinarith
  set gap := ((1 + d) * r - η) ^ 2 - (r₀ + d * r) ^ 2 with hgap
  have hgap0 : 0 < gap := sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  obtain ⟨κ, hκ, hker⟩ := exists_kernel_lower (lam := lam) H he hψ (fun l => (hψb l).1) hc₀ hsym hl
    hr (div_pos (sub_pos.2 hlens) (by positivity : 0 < 2 * d * r)) hx hd.le
    (fun z hz => lens_third_coord hr hx hd hρ hO hz) ((1 + d) * r - η)
  have hcl : ∀ h ∈ Ioo 0 (min 1 (gap / (2 * S) ^ 2)),
      (r₀ + d * r) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * r - η) ^ 2 := fun h hh => by
    have h2 := hh.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨2 * S, min 1 (gap / (2 * S) ^ 2), κ, ψ, by positivity, by positivity, min_le_left _ _, hκ,
    hψ, hψb, hψ0, hcl, fun h hh F hF => ?_⟩
  have hh0 : 0 < h := hh.1
  have key := hker h hh0 (hh.2.le.trans (min_le_left _ _)) F hF
  obtain ⟨hFm, ⟨m, hm⟩, hF0⟩ := hF
  rw [capForm_eq_kernel hR hrR hx hd.le hr₀ hρ (hcl h hh) hh0 hψ (fun l => (hψb l).1)
    (fun l => (hψb l).2) hψ0 hF0 hFm hm]
  set J := ∫ p, ∫ v, capU x₀ d ((1 + d) * r - η) h F p *
    capU x₀ d ((1 + d) * r - η) h F (p + v) * wK ψ (‖v‖ / √h) (depthDiff h p v)
  calc _ = (h ^ 4)⁻¹ * (κ * h ^ 4 * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F) := by field_simp
    _ ≤ (h ^ 4)⁻¹ * J := by gcongr
    _ = _ := by field_simp

/-- The weight of `exists_capForm_lower` meets the hypotheses `hWB` and `hWS` of
`lensCapCoercivity_of_boxes`, with bound `1`. -/
theorem capWeight_admissible {S : ℝ} {ψ : ℝ → ℝ} (hψ : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1)
    (hS : ∀ l, S ≤ |l| → ψ l = 0) :
    (∀ (h : ℝ) (z : E3) (w : Dir), |capWeight ψ x₀ d h z w| ≤ 1) ∧
      ∀ h : ℝ, 0 < h → ∀ (z : E3) (w : Dir), capWeight ψ x₀ d h z w ≠ 0 →
        inner ℝ (z + d • x₀) (launch euclidG z w) ^ 2 ≤ S ^ 2 * h :=
  ⟨fun _ _ _ => abs_gaussCut_le (fun l => (hψ l).1) (fun l => (hψ l).2) _,
    fun _ hh _ _ hw => capWeight_support hh hS hw⟩

/-- **The hypothesis `hbox` of `lensCapCoercivity_of_boxes` for the Euclidean metric**, for any
family of measurable cutoffs with `|χ| ≤ 1`, from the form bound. -/
theorem hbox_of_capForm_lower {κ h₀ : ℝ} {W : ℝ → E3 → Dir → ℝ}
    (hlow : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      κ * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F ≤
        (h ^ 3)⁻¹ * capForm euclidG euclidDg r₀ R x₀ d r η W h F)
    {ι : Type*} (s : ℝ → Finset ι) {χ : ℝ → ι → E3 → ℝ} (hχm : ∀ h j, Measurable (χ h j))
    (hχ1 : ∀ h x, ∑ j ∈ s h, χ h j x ^ 2 ≤ 1) :
    ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F → ∀ j ∈ s h,
      κ * capHalfNorm lam O x₀ d ((1 + d) * r - η) h (fun y => χ h j y * F y) ≤
        (h ^ 3)⁻¹ * capForm euclidG euclidDg r₀ R x₀ d r η W h (fun y => χ h j y * F y) := by
  intro h hh F ⟨hFm, ⟨m, hm⟩, hF0⟩ j hj
  refine hlow h hh _ ⟨(hχm h j).mul hFm, ⟨m, fun z => ?_⟩, fun z hz => ?_⟩
  swap
  · beta_reduce; rw [hF0 z hz, mul_zero]
  have h1 : χ h j z ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => χ h j z ^ 2) (fun _ _ => sq_nonneg _) hj).trans (hχ1 h z)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).1 h1)).trans (hm z)

/-- **The dual form of the bound**: `κ h (∫ e^{D/h} F φ)² ≤ ‖φ‖²_{H¹} Q_h(F)`. -/
theorem exists_capForm_dual_lower (hR : 0 < R) (hrR : r ≤ R) (hr : 0 < r) (hx : ‖x₀‖ = r)
    (hd : 0 < d) (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η)
    (hlens : (1 - d ^ 2) * r ^ 2 < ((1 + d) * r - η) ^ 2) :
    ∃ (S h₀ κ : ℝ) (ψ : ℝ → ℝ), 0 < S ∧ 0 < h₀ ∧ 0 < κ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, S ≤ |l| → ψ l = 0) ∧ ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F → ∀ φ : E3 → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ →
          κ * h * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
            ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
              capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F := by
  obtain ⟨O, hO⟩ := exists_frame x₀
  rw [hx] at hO
  have hρ : 0 ≤ (1 + d) * r - η := by nlinarith [mul_pos hd hr]
  obtain ⟨S, h₀, κ, ψ, hS, hh₀, hh₁, hκ, -, hψ, hψS, -, hlow⟩ :=
    exists_capForm_lower (lam := 1) hR hrR hr hx hd hr₀ hη hlens hO one_pos
  obtain ⟨K, hK, hdu⟩ := exists_cap_duality (lam := 1) one_pos hr
    (div_pos (sub_pos.2 hlens) (by positivity : 0 < 2 * d * r)) hx hd.le
    fun z hz => lens_third_coord hr hx hd hρ hO hz
  refine ⟨S, h₀, κ / K, ψ, hS, hh₀, by positivity, hψ, hψS, fun h hh F hF φ hφ hφc => ?_⟩
  have hh0 : 0 < h := hh.1
  have k1 := hdu h hh0 (hh.2.le.trans hh₁) F hF φ hφ hφc
  have k2 := hlow h hh F hF
  set I := ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z
  set P := (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
  set N := capHalfNorm 1 O x₀ d ((1 + d) * r - η) h F
  set Q := capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F
  have hP : 0 ≤ P := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  calc κ / K * h * I ^ 2 ≤ κ / K * h * (K * h ^ 2 * P * N) := by gcongr
    _ = h ^ 3 * P * (κ * N) := by field_simp
    _ ≤ h ^ 3 * P * ((h ^ 3)⁻¹ * Q) := by gcongr
    _ = P * Q := by field_simp

end Cap

end

end MathlibExt.Analysis.Scattering.FlatCapFormBound3D
