/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D

/-!
# Good frames from two kinds of averaged quantities (Theorem A, A1 wiring, layer 2b)

Some good-frame quantities are only bounded on average over `(τ, U)` (Lemma aq, A2's source bound);
others are bounded on average over `U` for each `τ` separately (the `U2` frame terms `zDer`). The
second kind needs only measurability in `U`. `habStep2Bound_of_good2` takes both: it chooses `τ` by
the first family and then applies Markov in `U` to both. No named input.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D

open MeasureTheory Set Metric
open scoped ENNReal SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Two families of good-frame conditions.** `Z` is averaged over `(τ, U)` on `[T, 2T]`, `W` over
`U` for each `τ ∈ [T, 2T]`. If `|J| ≤ η` wherever all `Zᵢ ≤ Lᵢ` and all `W_k ≤ L'_k`, and
`Σ mᵢ/Lᵢ + Σ m'_k/L'_k ≤ β`, then `HabStep2Bound Hh ρ η β`. -/
theorem habStep2Bound_of_good2 {T : ℝ} (hT : 0 < T) (Z : ι → ℝ → Rot → ℝ≥0∞)
    (hZ : ∀ i, Measurable (Function.uncurry (Z i))) (m L : ι → ℝ≥0∞) (hL0 : ∀ i, L i ≠ 0)
    (hLt : ∀ i, L i ≠ ⊤)
    (hm : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i)
    (W : κ → ℝ → Rot → ℝ≥0∞) (hW : ∀ k τ, Measurable (W k τ)) (m' L' : κ → ℝ≥0∞)
    (hL0' : ∀ k, L' k ≠ 0) (hLt' : ∀ k, L' k ≠ ⊤)
    (hm' : ∀ k, ∀ τ ∈ Icc T (2 * T), ∫⁻ U, W k τ U ∂rotRho ≤ m' k)
    (Hh : Fin 3 → R3 → ℂ) {ρ η β : ℝ}
    (hβ : ∑ i, m i / L i + ∑ k, m' k / L' k ≤ ENNReal.ofReal β)
    (hJ : ∀ τ ∈ Icc T (2 * T), ∀ r ∈ Ioc 0 ρ, ∀ U, (∀ i, Z i τ U ≤ L i) →
      (∀ k, W k τ U ≤ L' k) → ‖habJ Hh r U‖ ≤ η) :
    HabStep2Bound Hh ρ η β := by
  obtain ⟨τ, hτ, hbad⟩ := exists_tau_good hT Z hZ m L hL0 hLt hm
  have hbad' := rotRho_exists_gt_le (fun k => W k τ) (fun k => hW k τ) L' hL0' hLt'
  set B := {U | ∃ i, L i < Z i τ U} ∪ {U | ∃ k, L' k < W k τ U}
  refine ⟨toMeasurable rotRho B, measurableSet_toMeasurable _ _, ?_,
    fun r hr U hU => hJ τ hτ r hr U (fun i => ?_) (fun k => ?_)⟩
  · rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add hbad (hbad'.trans ?_)).trans hβ)
    exact Finset.sum_le_sum fun k _ => ENNReal.div_le_div_right (hm' k τ hτ) _
  · by_contra h
    exact hU (subset_toMeasurable _ _ (Or.inl ⟨i, not_le.1 h⟩))
  · by_contra h
    exact hU (subset_toMeasurable _ _ (Or.inr ⟨k, not_le.1 h⟩))

/-- The pointwise weight of the Step 0 integrand: `|stepZeroIntegrand| ≤ stepZeroWt · N₁ N₂`. -/
def stepZeroWt (P₁ P₂ : MagPot) (x : R3) : ℝ :=
  2 * (∑ j, ‖(P₁.A j x : ℂ) - P₂.A j x‖) + (∑ j, ‖(P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2‖) +
    ‖P₁.g0 x - P₂.g0 x‖ + 2 * ∑ j, ‖P₁.g j x - P₂.g j x‖

theorem norm_stepZeroIntegrand_le (P₁ P₂ : MagPot) {u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ}
    {N₁ N₂ : ℝ} (hu₁ : ∀ x, ‖u₁ x‖ ≤ N₁) (hG₁ : ∀ j x, ‖G₁ j x‖ ≤ N₁)
    (hu₂ : ∀ x, ‖u₂ x‖ ≤ N₂) (hG₂ : ∀ j x, ‖G₂ j x‖ ≤ N₂) (x : R3) :
    ‖stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x‖ ≤ stepZeroWt P₁ P₂ x * (N₁ * N₂) := by
  have hN₁ : 0 ≤ N₁ := (norm_nonneg _).trans (hu₁ x)
  have hN₂ : 0 ≤ N₂ := (norm_nonneg _).trans (hu₂ x)
  have hp : ∀ j, ‖u₁ x * G₂ j x - u₂ x * G₁ j x‖ ≤ 2 * (N₁ * N₂) := fun j => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul (hu₁ x) (hG₂ j x) (norm_nonneg _) hN₁
    have := mul_le_mul (hu₂ x) (hG₁ j x) (norm_nonneg _) hN₂
    linarith
  have hq : ∀ j, ‖G₁ j x * u₂ x + u₁ x * G₂ j x‖ ≤ 2 * (N₁ * N₂) := fun j => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul (hG₁ j x) (hu₂ x) (norm_nonneg _) hN₁
    have := mul_le_mul (hu₁ x) (hG₂ j x) (norm_nonneg _) hN₁
    linarith
  have huu : ‖u₁ x‖ * ‖u₂ x‖ ≤ N₁ * N₂ := mul_le_mul (hu₁ x) (hu₂ x) (norm_nonneg _) hN₁
  have h1 : ‖∑ j, Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) * (u₁ x * G₂ j x - u₂ x * G₁ j x)‖ ≤
      2 * (∑ j, ‖(P₁.A j x : ℂ) - P₂.A j x‖) * (N₁ * N₂) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    nlinarith [hp j, norm_nonneg ((P₁.A j x : ℂ) - P₂.A j x)]
  have h2 : ‖∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) * u₁ x * u₂ x‖ ≤
      (∑ j, ‖(P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2‖) * (N₁ * N₂) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left huu (norm_nonneg _)
  have h3 : ‖(P₁.g0 x - P₂.g0 x) * u₁ x * u₂ x‖ ≤ ‖P₁.g0 x - P₂.g0 x‖ * (N₁ * N₂) := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left huu (norm_nonneg _)
  have h4 : ‖∑ j, (P₁.g j x - P₂.g j x) * (G₁ j x * u₂ x + u₁ x * G₂ j x)‖ ≤
      2 * (∑ j, ‖P₁.g j x - P₂.g j x‖) * (N₁ * N₂) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    nlinarith [hq j, norm_nonneg (P₁.g j x - P₂.g j x)]
  unfold stepZeroIntegrand stepZeroWt
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    le_rfl).trans ?_
  nlinarith [h1, h2, h3, h4]

/-- **The amplitude Step 0 integral** is at most `(∫ stepZeroWt) · N₁ N₂` for Schwartz
amplitudes with `|aᵢ|, |∂ⱼ aᵢ| ≤ Nᵢ`. -/
theorem norm_integral_stepZero_le (P₁ P₂ : MagPot) (hw : Integrable (stepZeroWt P₁ P₂))
    {a₁ a₂ : 𝓢(R3, ℂ)} {N₁ N₂ : ℝ} (hu₁ : ∀ x, ‖a₁ x‖ ≤ N₁)
    (hG₁ : ∀ j x, ‖MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₁ j x‖ ≤ N₁)
    (hu₂ : ∀ x, ‖a₂ x‖ ≤ N₂)
    (hG₂ : ∀ j x, ‖MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₂ j x‖ ≤ N₂) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ a₁
        (MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₁) a₂
        (MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₂) x‖ ≤
      (∫ x, stepZeroWt P₁ P₂ x) * (N₁ * N₂) := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hw.mul_const _)
    (Filter.Eventually.of_forall fun x => norm_stepZeroIntegrand_le P₁ P₂ hu₁ hG₁ hu₂ hG₂ x)

/-- For a real `a`, `|a − Re w| ≤ |a − w|`. -/
theorem norm_ofReal_sub_re_le (a : ℝ) (w : ℂ) : ‖(a : ℂ) - (w.re : ℂ)‖ ≤ ‖(a : ℂ) - w‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.abs_re_le_norm ((a : ℂ) - w)
  simpa using h

/-- **The smoothing error with real low parts** (A2's `Alow = Re(ψ · lpLow N A)`, `ψ` real):
`∫ |jDot U H − ψ Σⱼ zⱼ (Re lpLow N A₁ⱼ − Re lpLow N A₂ⱼ)|` has the same `N^{-s}` bound as with the
complex low parts. -/
theorem lintegral_jDot_sub_gs_re_le (U : Rot) {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1)
    (hN : 0 < N) {A₁ A₂ : Fin 3 → R3 → ℝ} {H : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = (A₁ j x : ℂ) - A₂ j x)
    (hA₁ : ∀ j, Integrable fun x => (A₁ j x : ℂ)) (hA₂ : ∀ j, Integrable fun x => (A₂ j x : ℂ))
    (h₁ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∫⁻ x, ‖jDot U H x -
        (ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (A₁ j y : ℂ)) x).re : ℂ) -
          ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (A₂ j y : ℂ)) x).re : ℂ))‖ₑ ≤
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
          (slobD s (fun x => (A₁ j x : ℂ)) ^ (1 / 3 : ℝ) +
            slobD s (fun x => (A₂ j x : ℂ)) ^ (1 / 3 : ℝ))) := by
  have hre : ∀ {f : R3 → ℂ}, Integrable f →
      AEStronglyMeasurable (fun x => ((lpLow N f x).re : ℂ)) volume := fun hf =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable (integrable_lpLow hN hf).1))
  refine (lintegral_jDot_sub_gs_le U (A₁ := fun j x => (A₁ j x : ℂ))
    (A₂ := fun j x => (A₂ j x : ℂ)) hH (fun j x hx => by simp [h₁ j x hx])
    (fun j x hx => by simp [h₂ j x hx]) hψ1 hψ0 hψb
    (fun j => (hA₁ j).1.sub (hre (hA₁ j))) (fun j => (hA₂ j).1.sub (hre (hA₂ j)))).trans ?_
  gcongr with j
  rw [mul_add]
  have hmono : ∀ {f : R3 → ℝ}, Integrable (fun x => (f x : ℂ)) →
      eLpNorm (fun x => (f x : ℂ) - ((lpLow N (fun y => (f y : ℂ)) x).re : ℂ)) 3 volume ≤
        eLpNorm (fun x => (f x : ℂ) - lpLow N (fun y => (f y : ℂ)) x) 3 volume := fun hf =>
    eLpNorm_mono (hf.1.sub (hre hf)) fun x => norm_ofReal_sub_re_le _ _
  exact add_le_add ((hmono (hA₁ j)).trans (eLpNorm_sub_lpLow_le hs0 hs1 hN (hA₁ j)))
    ((hmono (hA₂ j)).trans (eLpNorm_sub_lpLow_le hs0 hs1 hN (hA₂ j)))

theorem avgOp_zero {Ω : Type*} (m : Ω → R3 → ℂ) (ω : Ω) : avgOp m ω (fun _ => 0) = fun _ => 0 := by
  have h : 𝓕 (fun _ : R3 => (0 : ℂ)) = 0 := by funext ξ; simp [Real.fourier_eq]
  have h' : 𝓕⁻ (0 : R3 → ℂ) = fun _ => 0 := by funext ξ; simp [Real.fourierInv_eq]
  unfold avgOp; rw [h]; simp only [Pi.zero_apply, mul_zero]; exact h'

theorem mcut_zero (m : 𝓢(R3, ℂ)) (N : ℝ) : mcut m N (fun _ => 0) = fun _ => 0 := by
  have h : 𝓕 (fun _ : R3 => (0 : ℂ)) = 0 := by funext ξ; simp [Real.fourier_eq]
  have h' : 𝓕⁻ (0 : R3 → ℂ) = fun _ => 0 := by funext ξ; simp [Real.fourierInv_eq]
  unfold mcut; rw [h]; simp only [Pi.zero_apply, mul_zero]; exact h'

theorem zDer_zero (a τ : ℝ) (J0 K : ℕ) (e : R3) (F : HabFrame) :
    zDer a τ J0 K e (fun _ => 0) F = 0 := by
  simp [zDer, zPiece, zSum, mcut_zero, avgOp_zero]

theorem slobNorm_zero (s : ℝ) : slobNorm s (fun _ => 0) = 0 := by
  simp [slobNorm]

/-- **The `jDot` Step 0 smallness on every frame**: for the pair `(jPot U P₁ P₂, zeroPot)` the size
is `CQ τ^{-c} ‖jDot‖_{W^{t,3}}`, with no frame-dependent part (`jPot` has no `A` and no `g`). -/
theorem habStepZeroSmall_jPot {a s t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ},
      1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P₁ P₂ : MagPot} {R₀ : ℝ}, MagCoeff P₁ R₀ → MagCoeff P₂ R₀ →
      ∀ U : Rot, slobNorm t (jDot U (potDiff P₁ P₂)) ≠ ⊤ → ∀ F : HabFrame,
      HabStepZeroSmall τ F (jPot U P₁ P₂) zeroPot
        ((CQ * ENNReal.ofReal (τ ^ (-avgRate t)) * slobNorm t (jDot U (potDiff P₁ P₂))) ^ 2) := by
  obtain ⟨CA, _hCA, CQ, hCQ, hlem⟩ := habStepZeroSmall_of_lemmas ha14 ha3 h1 h2 hs1 ht0 ht1
  refine ⟨CQ, hCQ, fun hτ8 J0 hJ1 hJ2 K hK1 hK2 P₁ P₂ R₀ hP₁ hP₂ U hS F => ?_⟩
  have hA : ∀ j, (fun x => ((jPot U P₁ P₂).A j x : ℂ) - (zeroPot.A j x : ℂ)) = fun _ => 0 :=
    fun j => by funext x; simp [jPot, zeroPot]
  have hg : ∀ j, (fun x => (jPot U P₁ P₂).g j x - zeroPot.g j x) = fun _ => 0 :=
    fun j => by funext x; simp [jPot, zeroPot]
  have h := hlem hτ8 hJ1 hJ2 hK1 hK2 (magCoeff_jPot hP₁ hP₂ U).magIntCoeff magIntCoeff_zeroPot
    (fun j => by rw [hA, slobNorm_zero]; exact ENNReal.zero_ne_top)
    (by rw [stepZeroD0_jPot]; exact hS)
    (fun j => by rw [hg, slobNorm_zero]; exact ENNReal.zero_ne_top)
    F
  simp only [hA, hg, slobNorm_zero, zDer_zero, stepZeroD0_jPot, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add] at h
  exact h

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
