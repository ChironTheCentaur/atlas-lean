/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticRieszLp3D
public import Mathlib.Analysis.Fourier.Convolution

/-!
# MS8a-G0b(3): the Littlewood–Paley kernels of the gauge and their Fourier symbols

* `lpPhi ξ = β ξ - β (2 ξ)` with `β` a smooth bump (`1` on `B₁`, `0` off `B₂`): smooth, compactly
  supported, `0` on `B_{1/2}`, and the dyadic sums telescope (`sum_lpPhi_range`).
* `lpSym l ξ = ξ_l φ(ξ) / (2πi|ξ|²)` is smooth and compactly supported, so a Schwartz function;
  `lpEll l := 𝓕⁻ (lpSym l)` is the gauge kernel (`ψ_N = Σ_k 2^{-k} Σ_l dil 2^k (lpEll l) ∗ H_l`).
* `lpK j l := ∂_j lpEll l` is mean-zero (so the G0 bounds apply) and has symbol
  `ξ_j ξ_l φ(ξ) / |ξ|²` (`fourier_lpK`).
* `𝓕 (dil N κ) ξ = 𝓕 κ (N⁻¹ ξ)` and `𝓕 (convK K f) = 𝓕 K · 𝓕 f`, hence
  `𝓕 (rzT (lpK j l) S f) ξ = ξ_j ξ_l / |ξ|² · (Σ_{k∈S} φ(2^{-k} ξ)) · 𝓕 f ξ` (`fourier_rzT_lpK`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Real
open scoped ENNReal LineDeriv SchwartzMap FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## 1. Fourier transform of a dilation and of a convolution -/

theorem convK_eq_convolution (K f : R3 → ℂ) :
    convK K f = convolution K f (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext x; rw [convolution_def]; rfl

theorem fourier_convK {K f : R3 → ℂ} (hK : Integrable K) (hf : Integrable f) (ξ : R3) :
    𝓕 (convK K f) ξ = 𝓕 K ξ * 𝓕 f ξ := by
  rw [convK_eq_convolution]; exact Real.fourier_mul_convolution_eq hK hf ξ

theorem fourier_dil (κ : R3 → ℂ) {N : ℝ} (hN : 0 < N) (ξ : R3) :
    𝓕 (dil N κ) ξ = 𝓕 κ (N⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hd : Module.finrank ℝ R3 = 3 := by simp
  have h := Measure.integral_comp_smul (μ := (volume : Measure R3))
    (fun y : R3 => (N ^ 3 : ℝ) • (𝐞 (-inner ℝ (N⁻¹ • y) ξ) • κ y)) N
  simp only [hd] at h
  calc ∫ v, 𝐞 (-inner ℝ v ξ) • dil N κ v
      = ∫ x, (fun y : R3 => (N ^ 3 : ℝ) • (𝐞 (-inner ℝ (N⁻¹ • y) ξ) • κ y)) (N • x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [dil, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
        rw [smul_comm]
    _ = ∫ y, 𝐞 (-inner ℝ y (N⁻¹ • ξ)) • κ y := by
        rw [h, integral_smul, smul_smul, abs_of_pos (inv_pos.2 (pow_pos hN 3)),
          inv_mul_cancel₀ (pow_pos hN 3).ne', one_smul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [real_inner_smul_left, real_inner_smul_right]

/-! ## 2. The dyadic bump -/

/-- The bump `β`: `1` on `closedBall 0 1`, `0` off `ball 0 2`. -/
def lpBumpC : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The annulus piece `φ ξ = β ξ - β (2 ξ)`. -/
def lpPhi (ξ : R3) : ℝ := lpBumpC ξ - lpBumpC ((2 : ℝ) • ξ)

theorem contDiff_lpPhi : ContDiff ℝ ∞ lpPhi :=
  lpBumpC.contDiff.sub (lpBumpC.contDiff.comp (contDiff_const_smul _))

theorem hasCompactSupport_lpPhi : HasCompactSupport lpPhi :=
  lpBumpC.hasCompactSupport.sub (lpBumpC.hasCompactSupport.comp_smul (by norm_num))

theorem lpPhi_eq_zero {ξ : R3} (hξ : ‖ξ‖ ≤ 1 / 2) : lpPhi ξ = 0 := by
  have h1 : lpBumpC ξ = 1 := lpBumpC.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]; change ‖ξ‖ ≤ 1; linarith)
  have h2 : lpBumpC ((2 : ℝ) • ξ) = 1 := lpBumpC.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_two]; change 2 * ‖ξ‖ ≤ 1
    linarith)
  rw [lpPhi, h1, h2, sub_self]

/-- **Telescoping**: `Σ_{j < m} φ(2^{-(j-n)} ξ) = β(2^{-(m-1-n)} ξ) − β(2^{n+1} ξ)`. -/
theorem sum_lpPhi_range (n : ℤ) (m : ℕ) (ξ : R3) :
    ∑ j ∈ Finset.range m, lpPhi (((2 : ℝ) ^ (-((j : ℤ) - n))) • ξ) =
      lpBumpC (((2 : ℝ) ^ (-((m : ℤ) - 1 - n))) • ξ) - lpBumpC (((2 : ℝ) ^ (n + 1)) • ξ) := by
  set G : ℕ → ℝ := fun j => lpBumpC (((2 : ℝ) ^ (-((j : ℤ) - 1 - n))) • ξ)
  have hterm : ∀ j : ℕ, lpPhi (((2 : ℝ) ^ (-((j : ℤ) - n))) • ξ) = G (j + 1) - G j := by
    intro j
    simp only [lpPhi, G, smul_smul]
    congr 2
    · congr 2; push_cast; ring
    · rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_range_sub]
  simp only [G]
  congr 3; push_cast; ring

/-! ## 3. The gauge symbols and kernels -/

/-- The symbol `ξ_l φ(ξ) / (2πi|ξ|²)` of the gauge kernel. -/
def lpSymF (l : Fin 3) (ξ : R3) : ℂ :=
  (2 * π * Complex.I)⁻¹ * ((ξ l / ‖ξ‖ ^ 2 * lpPhi ξ : ℝ) : ℂ)

theorem hasCompactSupport_lpSymF (l : Fin 3) : HasCompactSupport (lpSymF l) :=
  (((hasCompactSupport_lpPhi.mul_left (f := fun ξ : R3 => ξ l / ‖ξ‖ ^ 2)).comp_left
    Complex.ofReal_zero).mul_left (f := fun _ => (2 * π * Complex.I)⁻¹))

theorem lpSymF_eventuallyEq_zero (l : Fin 3) {ξ : R3} (hξ : ‖ξ‖ < 1 / 2) :
    lpSymF l =ᶠ[nhds ξ] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with η hη
  simp [lpSymF, lpPhi_eq_zero (le_of_lt hη)]

theorem contDiff_lpSymF (l : Fin 3) : ContDiff ℝ ∞ (lpSymF l) := by
  refine contDiff_iff_contDiffAt.2 fun ξ => ?_
  rcases lt_or_ge ‖ξ‖ (1 / 2) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (lpSymF_eventuallyEq_zero l h)
  · have hξ : ξ ≠ 0 := by rintro rfl; norm_num at h
    have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hξ)
    have h1 : ContDiffAt ℝ ∞ (fun η : R3 => η l) ξ :=
      (EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun η : R3 => ‖η‖ ^ 2) ξ := (contDiff_norm_sq ℝ).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun η : R3 => η l / ‖η‖ ^ 2 * lpPhi η) ξ :=
      (h1.div h2 hn).mul contDiff_lpPhi.contDiffAt
    exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h3)

/-- The symbol as a Schwartz function. -/
def lpSym (l : Fin 3) : 𝓢(R3, ℂ) := (hasCompactSupport_lpSymF l).toSchwartzMap (contDiff_lpSymF l)

/-- The gauge kernel `ℓ_l = 𝓕⁻¹ (lpSym l)`. -/
def lpEll (l : Fin 3) : 𝓢(R3, ℂ) := 𝓕⁻ (lpSym l)

/-- The gradient kernels `K_{jl} = ∂_j ℓ_l`. -/
def lpK (j l : Fin 3) : 𝓢(R3, ℂ) := ∂_{eb j} (lpEll l)

theorem integral_lpK (j l : Fin 3) : ∫ z, lpK j l z = 0 :=
  integral_lineDerivOp_eq_zero _ _

theorem fourier_lpEll (l : Fin 3) (ξ : R3) : 𝓕 (⇑(lpEll l)) ξ = lpSymF l ξ := by
  rw [← SchwartzMap.fourier_coe, lpEll, FourierInvPair.fourier_fourierInv_eq]; rfl

theorem integrable_dilS (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) : Integrable (dil N κ) :=
  ((κ.integrable).comp_smul hN.ne').smul (N ^ 3)

theorem integrable_convK {K f : R3 → ℂ} (hK : Integrable K) (hf : Integrable f) :
    Integrable (convK K f) := by
  rw [convK_eq_convolution]; exact hK.integrable_convolution _ hf

theorem fourier_lpK (j l : Fin 3) (ξ : R3) :
    𝓕 (⇑(lpK j l)) ξ = ((ξ j * ξ l / ‖ξ‖ ^ 2 : ℝ) : ℂ) * (lpPhi ξ : ℂ) := by
  have h := congrArg (fun F : 𝓢(R3, ℂ) => F ξ)
    (SchwartzMap.fourier_lineDerivOp_eq (lpEll l) (eb j))
  have ht : (fun x : R3 => inner ℝ x (eb j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (eb j)).hasTemperateGrowth
  simp only [SchwartzMap.smulLeftCLM_apply_apply ht, smul_apply] at h
  rw [← SchwartzMap.fourier_coe, lpK, h, SchwartzMap.fourier_coe, fourier_lpEll, lpSymF]
  have hi : inner ℝ ξ (eb j) = ξ j := by simp [eb, EuclideanSpace.inner_single_right]
  have h0 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hi]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  field_simp

/-- **The symbol of the dyadic gradient sums.** -/
theorem fourier_rzT_lpK (j l : Fin 3) (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f)
    (ξ : R3) :
    𝓕 (rzT (lpK j l) S f) ξ = ((ξ j * ξ l / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (∑ k ∈ S, (lpPhi (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ)) * 𝓕 f ξ := by
  have he : rzT (lpK j l) S f = ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) (lpK j l)) f := by
    funext a; simp [rzT, Finset.sum_apply]
  have hi : ∀ k : ℤ, Integrable (convK (dil ((2 : ℝ) ^ k) (lpK j l)) f) := fun k =>
    integrable_convK (integrable_dilS _ (zpow_pos (by norm_num : (0 : ℝ) < 2) k)) hf
  rw [he, Real.fourier_eq]
  simp_rw [Finset.sum_apply, Finset.smul_sum]
  rw [integral_finsetSum _ fun k _ => (Real.fourierIntegral_convergent_iff ξ).2 (hi k)]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hN : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) k
  rw [← Real.fourier_eq, fourier_convK (integrable_dilS _ hN) hf,
    fourier_dil _ hN, fourier_lpK]
  have hk : ((2 : ℝ) ^ k)⁻¹ ≠ 0 := inv_ne_zero hN.ne'
  congr 1
  congr 1
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hN]
  field_simp

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
