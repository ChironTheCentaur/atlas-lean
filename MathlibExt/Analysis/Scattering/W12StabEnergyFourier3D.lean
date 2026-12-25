/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabEnergy3D
public import MathlibExt.Analysis.Scattering.W12StabGamma3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Fourier side of the energy step (SB5b)

CAL-STAB-ROUGH-W12-3D, rung SB5b (handoff `sb5/HANDOFF_SB5.md`, step 3).

* `integral_mul_fderiv_eq_of_hasWeakGrad`: a real weak gradient tests complex smooth compactly
  supported functions (real and imaginary parts).
* `fourier_inner_weakGrad`: `𝓕(⟨∇g, v⟩)(ξ) = 2πi ⟨v, ξ⟩ 𝓕g(ξ)` for `g`, `∇g` integrable and
  vanishing off a ball (test `χ · e^{-2πi⟨x,ξ⟩}`, `χ` a bump equal to `1` near the ball).
* `enorm_setIntegral_conj_mul_le`: Cauchy–Schwarz on a set, in `ℝ≥0∞`.
* `lintegral_high_fourier_le_grad`: `∫_{|ξ|>ρ} |ĝ|² ≤ (2πρ)⁻² ∫ |∇g|²`.
* `lintegral_high_fourier_le_k`: SB3's translation-average tail lemma in the variable `ξ` of
  `𝓕` (no `2π` rescaling): `∫_{|ξ| ≥ ρ} |f̂|² ≤ 3δ` from `‖f(· − t eₖ) − f‖₂² ≤ δ`, `t ≤ 2/(πρ)`.
* `ofReal_integral_mul_eq_fourier`: real Plancherel, `∫ f h = ∫ conj(f̂) ĥ` on `L¹ ∩ L²`.
* `habPotHat_sub_eq`: `q̂₁ − q̂₂ = ŵ + 2πi ∑ⱼ ξⱼ (Δaⱼ)^`, `w = |a₁|² − |a₂|²`, `Δa = a₁ − a₂`.
* `enorm_pairing_split_le`: with `Dⱼ = 2πi ξⱼ ĝ`, the pairing `∑ⱼ ∫ conj(Dⱼ) Aⱼ − ∫ conj(ĝ) W_λ`
  splits at `|ξ| = ρ` into `∫_{|ξ|≤ρ} conj(ĝ)(q̂₁ − q̂₂ − ŵ^λ)` plus the two high-frequency pieces.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabEnergyFourier3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal FourierTransform ComplexConjugate ContDiff Real

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The Fourier transform of a weak gradient -/

section WeakGradFourier

variable {g : R3 → ℝ} {G : R3 → R3}

theorem integrable_mul_bdd_of_continuous_compact {f : R3 → ℂ} (hg : Integrable g)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable fun x => (g x : ℂ) * f x := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  refine (hg.norm.mul_const C).mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- A weak gradient tests complex smooth compactly supported functions. -/
theorem integral_mul_fderiv_eq_of_hasWeakGrad (hw : HasWeakGrad g G) (hg : Integrable g)
    (hG : Integrable G) {ψ : R3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : R3) :
    ∫ x, (g x : ℂ) * fderiv ℝ ψ x v = -∫ x, ((inner ℝ (G x) v : ℝ) : ℂ) * ψ x := by
  have hψ' : ContDiff ℝ ∞ ψ := hψ
  have hdψ : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψc : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R3 →L[ℝ] ℂ => L v) (by simp)
  have hI1 := integrable_mul_bdd_of_continuous_compact hg hdψ hdψc
  have hGv : Integrable fun x => inner ℝ (G x) v := hG.inner_const v
  have hI2 := integrable_mul_bdd_of_continuous_compact hGv hψ.continuous hc
  have hre : ContDiff ℝ ∞ fun x => (ψ x).re := Complex.reCLM.contDiff.comp hψ'
  have him : ContDiff ℝ ∞ fun x => (ψ x).im := Complex.imCLM.contDiff.comp hψ'
  have hrec : HasCompactSupport fun x => (ψ x).re := hc.comp_left (g := Complex.re) (by simp)
  have himc : HasCompactSupport fun x => (ψ x).im := hc.comp_left (g := Complex.im) (by simp)
  have hdiff : ∀ x, DifferentiableAt ℝ ψ x := fun x =>
    (hψ.differentiable (by simp)).differentiableAt
  have dre : ∀ x, fderiv ℝ (fun y => (ψ y).re) x v = (fderiv ℝ ψ x v).re := fun x => by
    have := (Complex.reCLM.hasFDerivAt (x := ψ x)).comp x (hdiff x).hasFDerivAt
    rw [show (fun y => (ψ y).re) = Complex.reCLM ∘ ψ from rfl, this.fderiv]
    rfl
  have dim : ∀ x, fderiv ℝ (fun y => (ψ y).im) x v = (fderiv ℝ ψ x v).im := fun x => by
    have := (Complex.imCLM.hasFDerivAt (x := ψ x)).comp x (hdiff x).hasFDerivAt
    rw [show (fun y => (ψ y).im) = Complex.imCLM ∘ ψ from rfl, this.fderiv]
    rfl
  have wr := hw _ hre hrec v
  have wi := hw _ him himc v
  simp only [dre] at wr
  simp only [dim] at wi
  have r1 := integral_re hI1
  have r2 := integral_re hI2
  have i1 := integral_im hI1
  have i2 := integral_im hI2
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at r1 r2 i1 i2
  apply Complex.ext
  · rw [Complex.neg_re, ← r1, ← r2, wr]
  · rw [Complex.neg_im, ← i1, ← i2, wi]

/-- The plane wave is smooth. -/
theorem contDiff_planeWave (ξ : R3) : ContDiff ℝ ∞ (planeWave ξ) := by
  unfold planeWave
  refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)

theorem planeWave_comm (x ξ : R3) : planeWave x ξ = planeWave ξ x := by
  simp only [planeWave, real_inner_comm]

/-- `𝓕 f ξ = ∫ e^{-2πi⟨x, ξ⟩} f x`. -/
theorem fourier_eq_integral_planeWave (f : R3 → ℂ) (ξ : R3) :
    𝓕 f ξ = ∫ x, planeWave ξ x * f x := by
  rw [fourier_eq_planeWave]
  simp only [planeWave_comm]

/-- **The Fourier transform of a weak gradient.** For `g`, `∇g` integrable and vanishing off the
ball of radius `R`: `𝓕(⟨∇g, v⟩)(ξ) = 2πi ⟨v, ξ⟩ 𝓕 g(ξ)`. -/
theorem fourier_inner_weakGrad (hw : HasWeakGrad g G) (hg : Integrable g) (hG : Integrable G)
    {R : ℝ} (hgo : ∀ x, R < ‖x‖ → g x = 0) (hGo : ∀ x, R < ‖x‖ → G x = 0) (v ξ : R3) :
    𝓕 (fun x => ((inner ℝ (G x) v : ℝ) : ℂ)) ξ =
      2 * π * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ) * 𝓕 (fun x => (g x : ℂ)) ξ := by
  let χ : ContDiffBump (0 : R3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set ψ : R3 → ℂ := fun x => (χ x : ℂ) * planeWave ξ x with hψdef
  have hψ : ContDiff ℝ ∞ ψ :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (contDiff_planeWave ξ)
  have hc : HasCompactSupport ψ := by
    have h1 : HasCompactSupport fun x => (χ x : ℂ) :=
      χ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    exact h1.mul_right
  have hone : ∀ x : R3, ‖x‖ < |R| + 1 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; exact hx.le)
  have hloc : ∀ x : R3, ‖x‖ ≤ R → fderiv ℝ ψ x v = fderiv ℝ (planeWave ξ) x v := by
    intro x hx
    have hxb : x ∈ ball (0 : R3) (|R| + 1) := by
      rw [mem_ball, dist_zero_right]; linarith [le_abs_self R]
    have hev : ψ =ᶠ[𝓝 x] planeWave ξ := by
      filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
      rw [mem_ball, dist_zero_right] at hy
      simp [hψdef, hone y hy]
    rw [hev.fderiv_eq]
  have key := integral_mul_fderiv_eq_of_hasWeakGrad hw hg hG hψ hc v
  have e1 : ∀ x, (g x : ℂ) * fderiv ℝ ψ x v =
      -(2 * π * Complex.I) * ((inner ℝ v ξ : ℝ) : ℂ) * (planeWave ξ x * (g x : ℂ)) := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · rw [hloc x hx, fderiv_planeWave_apply]; ring
    · rw [hgo x (lt_of_not_ge hx)]; simp
  have e2 : ∀ x, ((inner ℝ (G x) v : ℝ) : ℂ) * ψ x =
      planeWave ξ x * ((inner ℝ (G x) v : ℝ) : ℂ) := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · have : χ x = 1 := hone x (by linarith [le_abs_self R])
      simp [hψdef, this, mul_comm]
    · rw [hGo x (lt_of_not_ge hx)]; simp
  simp only [e1, e2] at key
  rw [integral_const_mul] at key
  rw [fourier_eq_integral_planeWave, fourier_eq_integral_planeWave]
  linear_combination key

end WeakGradFourier

/-! ## Cauchy–Schwarz, Bessel above `ρ`, the tail in the `𝓕` variable -/

section Bounds

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

/-- **Cauchy–Schwarz on a set**, in `ℝ≥0∞`. -/
theorem enorm_setIntegral_conj_mul_le {F H : R3 → ℂ} (s : Set R3)
    (hF : AEMeasurable F (volume.restrict s)) (hH : AEMeasurable H (volume.restrict s)) :
    ‖∫ x in s, conj (F x) * H x‖ₑ ≤
      (∫⁻ x in s, ‖F x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x in s, ‖H x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) Real.HolderConjugate.two_two
    hF.eNorm hH.eNorm
  simp only [ENNReal.rpow_two] at h
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr fun x => ?_
  simp

theorem enorm_sq_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem inner_unitE_left (j : Fin 3) (ξ : R3) : inner ℝ (unitE j) ξ = ξ j := by
  rw [unitE, EuclideanSpace.inner_single_left]; simp

theorem sum_enorm_coord_sq (V : R3) :
    ∑ j : Fin 3, ‖((inner ℝ V (unitE j) : ℝ) : ℂ)‖ₑ ^ 2 = ‖V‖ₑ ^ 2 := by
  simp_rw [enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, inner_unitE_left, Real.norm_eq_abs, sq_abs]

/-- `∑ⱼ ∫ |⟨G, eⱼ⟩|² = ∫ |G|²`. -/
theorem sum_lintegral_coord_sq {G : R3 → R3} (hG : AEMeasurable G volume) :
    ∑ j : Fin 3, ∫⁻ x, ‖((inner ℝ (G x) (unitE j) : ℝ) : ℂ)‖ₑ ^ 2 = ∫⁻ x, ‖G x‖ₑ ^ 2 := by
  rw [← lintegral_finsetSum' _ (f := fun j x => ‖((inner ℝ (G x) (unitE j) : ℝ) : ℂ)‖ₑ ^ 2)
    (fun j _ => ((Complex.measurable_ofReal.comp_aemeasurable
    (hG.inner_const (c := unitE j)))).eNorm.pow_const 2)]
  exact lintegral_congr fun x => sum_enorm_coord_sq (G x)

variable {g : R3 → ℝ} {G : R3 → R3}

/-- **Bessel above `ρ`.** `(2πρ)² ∫_{|ξ| > ρ} |ĝ|² ≤ ∫ |∇g|²`. -/
theorem lintegral_high_fourier_le_grad (hw : HasWeakGrad g G) (hg : Integrable g)
    (hG : Integrable G) (hG2 : MemLp G 2 volume) {R : ℝ}
    (hgo : ∀ x, R < ‖x‖ → g x = 0) (hGo : ∀ x, R < ‖x‖ → G x = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ENNReal.ofReal ((2 * π * ρ) ^ 2) *
        ∫⁻ ξ in (closedBall (0 : R3) ρ)ᶜ, ‖𝓕 (fun x => (g x : ℂ)) ξ‖ₑ ^ 2 ≤
      ∫⁻ x, ‖G x‖ₑ ^ 2 := by
  have hGj : ∀ j : Fin 3, Integrable fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ) := fun j =>
    (hG.inner_const (unitE j)).ofReal
  have hGj2 : ∀ j : Fin 3, MemLp (fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ)) 2 volume :=
    fun j => (hG2.inner_const (unitE j)).ofReal
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 * π * ρ) ^ 2)
  have hm : Measurable fun ξ => ∑ j : Fin 3,
      ‖𝓕 (fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ)) ξ‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun j _ =>
      (W12LowPiecesHS3D.continuous_fourier_of_integrable (hGj j)).measurable.eNorm.pow_const 2
  calc c * ∫⁻ ξ in (closedBall (0 : R3) ρ)ᶜ, ‖𝓕 (fun x => (g x : ℂ)) ξ‖ₑ ^ 2
      = ∫⁻ ξ in (closedBall (0 : R3) ρ)ᶜ, c * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ₑ ^ 2 :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ξ in (closedBall (0 : R3) ρ)ᶜ, ∑ j : Fin 3,
          ‖𝓕 (fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
        refine setLIntegral_mono hm fun ξ hξ => ?_
        have hξ' : ρ < ‖ξ‖ := by simpa [mem_closedBall, dist_zero_right] using hξ
        simp_rw [fourier_inner_weakGrad hw hg hG hgo hGo, inner_unitE_left, enorm_sq_eq_ofReal]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← ENNReal.ofReal_mul
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [norm_mul, Complex.norm_real, Complex.norm_ofNat, Complex.norm_I,
          Real.norm_eq_abs, mul_one, abs_of_pos Real.pi_pos]
        have hn := EuclideanSpace.norm_sq_eq ξ
        simp only [Real.norm_eq_abs, sq_abs] at hn
        have hρξ : ρ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hρ hξ'.le 2
        have e : ∑ j : Fin 3, (2 * π * |ξ j| * ‖𝓕 (fun x => (g x : ℂ)) ξ‖) ^ 2 =
            (2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 := by
          rw [hn]; simp only [mul_pow, sq_abs, Finset.mul_sum, Finset.sum_mul]
        rw [e]
        calc (2 * π * ρ) ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2
            = (2 * π) ^ 2 * ρ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 := by ring
          _ ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 := by gcongr
    _ ≤ ∫⁻ ξ, ∑ j : Fin 3, ‖𝓕 (fun x => ((inner ℝ (G x) (unitE j) : ℝ) : ℂ)) ξ‖ₑ ^ 2 :=
        setLIntegral_le_lintegral _ _
    _ = ∑ j : Fin 3, ∫⁻ x, ‖((inner ℝ (G x) (unitE j) : ℝ) : ℂ)‖ₑ ^ 2 := by
        rw [lintegral_finsetSum _ fun j _ =>
          (W12LowPiecesHS3D.continuous_fourier_of_integrable (hGj j)).measurable.eNorm.pow_const 2]
        exact Finset.sum_congr rfl fun j _ =>
          W12LowPiecesHS3D.lintegral_fourier_sq (hGj j) (hGj2 j)
    _ = ∫⁻ x, ‖G x‖ₑ ^ 2 := sum_lintegral_coord_sq hG.aemeasurable

/-- SB3's tail lemma in the variable of `𝓕`: `∫_{|ξ| ≥ ρ} |f̂|² ≤ 3δ` from the translation
modulus `‖f(· − t eₖ) − f‖₂² ≤ δ` for `0 ≤ t ≤ 4/(2πρ)`. -/
theorem lintegral_high_fourier_le_k {f : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2 volume)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hmod : ∀ k : Fin 3, ∀ t ∈ Icc (0 : ℝ) (4 / (2 * π * ρ)),
      ∫⁻ x, ‖f (x - t • unitE k) - f x‖ₑ ^ 2 ≤ ENNReal.ofReal δ) :
    ∫⁻ ξ in {ξ : R3 | ρ ≤ ‖ξ‖}, ‖𝓕 f ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (3 * δ) := by
  have hρ₁ : 0 < 2 * π * ρ := by positivity
  have h := W12StabGamma3D.lintegral_high_fourier_le hf hf2 hδ hρ₁ hmod
  set S : Set R3 := {ξ : R3 | ρ ≤ ‖ξ‖}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set H : R3 → ℝ≥0∞ := S.indicator fun ξ => ‖𝓕 f ξ‖ₑ ^ 2 with hHdef
  have hHm : Measurable H :=
    ((W12LowPiecesHS3D.continuous_fourier_of_integrable hf).measurable.eNorm.pow_const 2).indicator
      hSm
  have hr : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  have hcomp : (fun η : R3 => H ((2 * π)⁻¹ • η)) =
      {η : R3 | 2 * π * ρ ≤ ‖η‖}.indicator fun η => ‖𝓕 f ((2 * π)⁻¹ • η)‖ₑ ^ 2 := by
    funext η
    have hmem : (2 * π)⁻¹ • η ∈ S ↔ η ∈ {η : R3 | 2 * π * ρ ≤ ‖η‖} := by
      simp only [S, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π), mul_comm]
    by_cases hη : (2 * π)⁻¹ • η ∈ S
    · rw [hHdef, indicator_of_mem hη, indicator_of_mem (hmem.1 hη)]
    · rw [hHdef, indicator_of_notMem hη, indicator_of_notMem (fun h' => hη (hmem.2 h'))]
  have hsc := W12MollifiedRates3D.lintegral_comp_smul_pos hHm hr
  rw [hcomp, lintegral_indicator (measurableSet_le measurable_const measurable_norm)] at hsc
  rw [hsc, lintegral_indicator hSm] at h
  have hinv : ((2 * π)⁻¹ ^ 3)⁻¹ = (2 * π) ^ 3 := by rw [inv_pow, inv_inv]
  have e3 : ENNReal.ofReal (3 * ((2 * π) ^ 3 * δ)) =
      ENNReal.ofReal ((2 * π) ^ 3) * ENNReal.ofReal (3 * δ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
  rw [hinv, e3] at h
  have h0 : ENNReal.ofReal ((2 * π) ^ 3) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 h

end Bounds

/-! ## Plancherel for real functions, the potential's symbol, the frequency split -/

section Pairing

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

/-- **Real Plancherel.** `∫ f h = ∫ conj(f̂) ĥ` for real `f, h ∈ L¹ ∩ L²`. -/
theorem ofReal_integral_mul_eq_fourier {f h : R3 → ℝ} (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hh : Integrable h) (hh2 : MemLp h 2 volume) :
    ((∫ x, f x * h x : ℝ) : ℂ) =
      ∫ ξ, conj (𝓕 (fun x => (f x : ℂ)) ξ) * 𝓕 (fun x => (h x : ℂ)) ξ := by
  refine Eq.trans ?_ (FourierPlancherelL1L2.integral_conj_mul_fourier_eq hf.ofReal hf2.ofReal
    hh.ofReal hh2.ofReal).symm
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.conj_ofReal]

theorem norm_planeWave (ξ x : R3) : ‖planeWave ξ x‖ = 1 := by
  unfold planeWave
  rw [show -(2 * (π : ℂ) * Complex.I) * ((inner ℝ x ξ : ℝ) : ℂ) =
    ((-(2 * π * inner ℝ x ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem integrable_planeWave_mul {u : R3 → ℂ} (hu : Integrable u) (ξ : R3) :
    Integrable fun x => planeWave ξ x * u x := by
  refine hu.norm.mono' ?_ (Eventually.of_forall fun x => by rw [norm_mul, norm_planeWave, one_mul])
  exact ((contDiff_planeWave ξ).continuous.aestronglyMeasurable).mul hu.aestronglyMeasurable

/-- **The symbol of `q_{a₁} − q_{a₂}`.** With `w = |a₁|² − |a₂|²` and `Δa = a₁ − a₂`:
`q̂₁(ξ) − q̂₂(ξ) = ŵ(ξ) + 2πi ∑ⱼ ξⱼ (Δaⱼ)^(ξ)`. -/
theorem habPotHat_sub_eq {a₁ a₂ : R3 → R3} (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2) (ξ : R3) :
    habPotHat a₁ ξ - habPotHat a₂ ξ =
      𝓕 (fun x => ((‖a₁ x‖ ^ 2 - ‖a₂ x‖ ^ 2 : ℝ) : ℂ)) ξ +
        2 * π * Complex.I * ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) *
          𝓕 (fun x => ((inner ℝ (a₁ x - a₂ x) (unitE j) : ℝ) : ℂ)) ξ := by
  have hsplit : ∀ {a : R3 → R3}, Integrable a → Integrable (fun x => ‖a x‖ ^ 2) →
      habPotHat a ξ = 𝓕 (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ)) ξ + 2 * π * Complex.I *
        ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) * 𝓕 (fun x => ((inner ℝ (a x) (unitE j) : ℝ) : ℂ)) ξ := by
    intro a ha ha'
    have hj : ∀ j : Fin 3, Integrable fun x =>
        planeWave ξ x * ((inner ℝ (a x) (unitE j) : ℝ) : ℂ) := fun j =>
      integrable_planeWave_mul (ha.inner_const (unitE j)).ofReal ξ
    simp_rw [fourier_eq_integral_planeWave]
    rw [Finset.mul_sum]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => ((hj j).const_mul _).const_mul _, habPotHat]
    refine Eq.trans ?_ (integral_add (integrable_planeWave_mul ha'.ofReal ξ)
        (integrable_finsetSum _ fun j _ => ((hj j).const_mul _).const_mul _))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hin : inner ℝ (a x) ξ = ∑ j : Fin 3, inner ℝ (a x) (unitE j) * ξ j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr ξ]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, EuclideanSpace.basisFun_repr, mul_comm,
        EuclideanSpace.basisFun_apply]
      rfl
    simp only [hin]
    push_cast
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hsplit ha₁ ha₁', hsplit ha₂ ha₂']
  have hl : 𝓕 (fun x => ((‖a₁ x‖ ^ 2 - ‖a₂ x‖ ^ 2 : ℝ) : ℂ)) ξ =
      𝓕 (fun x => ((‖a₁ x‖ ^ 2 : ℝ) : ℂ)) ξ - 𝓕 (fun x => ((‖a₂ x‖ ^ 2 : ℝ) : ℂ)) ξ := by
    simp_rw [fourier_eq_integral_planeWave]
    refine Eq.trans ?_ (integral_sub (integrable_planeWave_mul ha₁'.ofReal ξ)
      (integrable_planeWave_mul ha₂'.ofReal ξ))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast; ring
  have hr : ∀ j : Fin 3, 𝓕 (fun x => ((inner ℝ (a₁ x - a₂ x) (unitE j) : ℝ) : ℂ)) ξ =
      𝓕 (fun x => ((inner ℝ (a₁ x) (unitE j) : ℝ) : ℂ)) ξ -
        𝓕 (fun x => ((inner ℝ (a₂ x) (unitE j) : ℝ) : ℂ)) ξ := by
    intro j
    simp_rw [fourier_eq_integral_planeWave]
    refine Eq.trans ?_ (integral_sub (integrable_planeWave_mul (ha₁.inner_const (unitE j)).ofReal ξ)
      (integrable_planeWave_mul (ha₂.inner_const (unitE j)).ofReal ξ))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_sub_left]; push_cast; ring
  rw [hl]
  simp_rw [hr, mul_sub, Finset.sum_sub_distrib]
  ring

/-- `conj(2πi t z) = −2πi t conj z` for real `t`. -/
theorem conj_two_pi_I_mul (t : ℝ) (z : ℂ) :
    conj (2 * π * Complex.I * (t : ℂ) * z) = -(2 * π * Complex.I) * (t : ℂ) * conj z := by
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- **The frequency split of the pairing.** If `Dⱼ = 2πi ξⱼ ĝ` and `Q = (W_low + W_high) + 2πi ∑ⱼ ξⱼ Aⱼ`,
then on `B = closedBall 0 ρ`
`‖∑ⱼ ∫ conj(Dⱼ) Aⱼ − ∫ conj(ĝ) W_low‖ ≤ ‖∫_B conj(ĝ)(Q − W_high)‖ + ∑ⱼ ‖∫_{Bᶜ} conj(Dⱼ) Aⱼ‖
+ ‖∫_{Bᶜ} conj(ĝ) W_low‖`. -/
theorem enorm_pairing_split_le {gh Wl Wh Q : R3 → ℂ} {D A : Fin 3 → R3 → ℂ} (ρ : ℝ)
    (hD : ∀ j ξ, D j ξ = 2 * π * Complex.I * ((ξ j : ℝ) : ℂ) * gh ξ)
    (hQ : ∀ ξ, Q ξ = (Wl ξ + Wh ξ) + 2 * π * Complex.I * ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) * A j ξ)
    (hDA : ∀ j, Integrable fun ξ => conj (D j ξ) * A j ξ)
    (hgW : Integrable fun ξ => conj (gh ξ) * Wl ξ) :
    ‖(∑ j : Fin 3, ∫ ξ, conj (D j ξ) * A j ξ) - ∫ ξ, conj (gh ξ) * Wl ξ‖ₑ ≤
      ‖∫ ξ in closedBall (0 : R3) ρ, conj (gh ξ) * (Q ξ - Wh ξ)‖ₑ +
        ∑ j : Fin 3, ‖∫ ξ in (closedBall (0 : R3) ρ)ᶜ, conj (D j ξ) * A j ξ‖ₑ +
        ‖∫ ξ in (closedBall (0 : R3) ρ)ᶜ, conj (gh ξ) * Wl ξ‖ₑ := by
  set B := closedBall (0 : R3) ρ
  have hB : MeasurableSet B := measurableSet_closedBall
  have e1 : ∀ j, ∫ ξ, conj (D j ξ) * A j ξ =
      (∫ ξ in B, conj (D j ξ) * A j ξ) + ∫ ξ in Bᶜ, conj (D j ξ) * A j ξ := fun j =>
    (integral_add_compl hB (hDA j)).symm
  have e2 : ∫ ξ, conj (gh ξ) * Wl ξ =
      (∫ ξ in B, conj (gh ξ) * Wl ξ) + ∫ ξ in Bᶜ, conj (gh ξ) * Wl ξ :=
    (integral_add_compl hB hgW).symm
  have elow : (∑ j : Fin 3, ∫ ξ in B, conj (D j ξ) * A j ξ) - ∫ ξ in B, conj (gh ξ) * Wl ξ =
      -∫ ξ in B, conj (gh ξ) * (Q ξ - Wh ξ) := by
    rw [← integral_finsetSum _ fun j _ => (hDA j).integrableOn,
      ← integral_sub (integrable_finsetSum _ fun j _ => (hDA j).integrableOn) hgW.integrableOn,
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hD, hQ, conj_two_pi_I_mul]
    have hs : ∑ j : Fin 3, -(2 * π * Complex.I) * ((ξ j : ℝ) : ℂ) * conj (gh ξ) * A j ξ =
        -(conj (gh ξ) * (2 * π * Complex.I * ∑ j : Fin 3, ((ξ j : ℝ) : ℂ) * A j ξ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    ring
  simp_rw [e1, Finset.sum_add_distrib]
  rw [e2, show ∀ a b c d : ℂ, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by ring,
    elow]
  refine (eNorm_add_le _ _).trans ?_
  rw [eNorm_neg, add_assoc]
  gcongr
  refine eNorm_sub_le.trans ?_
  gcongr
  exact eNorm_sum_le _ _

end Pairing

end MathlibExt.Analysis.Scattering.W12StabEnergyFourier3D
