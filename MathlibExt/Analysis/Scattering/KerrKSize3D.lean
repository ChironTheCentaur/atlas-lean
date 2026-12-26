/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellAssembly3D

/-!
# Kerr Maxwell, increasing stability in `k`: plane-wave sizes charged by `Im ζ` only

Rung R2 of `kerr-k` (`diffraction-tomography/kerr-k/PLAN.md` §5–6). Lemma X_K
(`c4LeV_planeWave`) charges `e^{π Σ|ζᵢ|}`, which counts the real part of `ζ`, so a real wave
of length `k` costs `e^{√3 π k}` although `|e^{iζ·x}| = 1`. Here:
* `zIm ζ = Σ|Im ζᵢ|` and `c4LeV_planeWave_im`: the `C⁴(Q̄)` size of `p e^{iζ·x}` is at most
  `‖p‖ e^{π zIm ζ} (1 + zN ζ)⁴`;
* `c4LeV_planeWave_real`: a real wave with `‖p‖ ≤ 1` and `Σ|ζᵢ|² ≤ k²` has size `≤ (1 + 2k)⁴`,
  with no exponential factor;
* `zIm_sq_le`: `zIm ζ² ≤ 3 Σ (Im ζᵢ)²`.
Theorem K's files are not changed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- `Σ |Im ζᵢ|`. -/
def zIm (ζ : Fin 3 → ℂ) : ℝ := ∑ i, |(ζ i).im|

lemma zIm_nonneg (ζ : Fin 3 → ℂ) : 0 ≤ zIm ζ := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma zIm_le_zN (ζ : Fin 3 → ℂ) : zIm ζ ≤ zN ζ :=
  Finset.sum_le_sum fun _ _ => Complex.abs_im_le_norm _

lemma zIm_eq_zero {ζ : Fin 3 → ℂ} (h : ∀ i, (ζ i).im = 0) : zIm ζ = 0 := by
  simp [zIm, h]

lemma zIm_sq_le (ζ : Fin 3 → ℂ) : zIm ζ ^ 2 ≤ 3 * ∑ i, (ζ i).im ^ 2 := by
  simp only [zIm, Fin.sum_univ_three]
  nlinarith [sq_abs (ζ 0).im, sq_abs (ζ 1).im, sq_abs (ζ 2).im,
    sq_nonneg (|(ζ 0).im| - |(ζ 1).im|), sq_nonneg (|(ζ 1).im| - |(ζ 2).im|),
    sq_nonneg (|(ζ 0).im| - |(ζ 2).im|)]

/-- On `Q̄`, `Re (iζ·x) ≤ π Σ|Im ζᵢ|`. -/
lemma re_pwL_le_im (ζ : Fin 3 → ℂ) {x : R3} (hx : x ∈ cubeQc) :
    (pwL ζ x).re ≤ π * zIm ζ := by
  rw [pwL_apply, Complex.re_sum, zIm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hxj := hx j (mem_univ _)
  have e : (Complex.I * ζ j * (x j : ℂ)).re = -(ζ j).im * x j := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [e]
  calc -(ζ j).im * x j ≤ |(ζ j).im| * x j :=
        mul_le_mul_of_nonneg_right (neg_le_abs _) hxj.1
    _ ≤ |(ζ j).im| * π := mul_le_mul_of_nonneg_left hxj.2 (abs_nonneg _)
    _ = π * |(ζ j).im| := mul_comm _ _

/-- The `C⁴(Q̄)` size of `p e^{iζ·x}`, charging only `Im ζ` in the exponent. -/
def sizeKI (p ζ : Fin 3 → ℂ) : ℝ := ‖p‖ * Real.exp (π * zIm ζ) * (1 + zN ζ) ^ 4

/-- **Lemma X_K, imaginary-part form.** -/
theorem c4LeV_planeWave_im (ζ p : Fin 3 → ℂ) : C4LeV (planeWave ζ p) (sizeKI p ζ) := by
  intro x hx n hn
  refine (norm_iteratedFDeriv_planeWave_le ζ p n x).trans ?_
  have hZ := zN_nonneg ζ
  have h1 : ‖pwL ζ‖ ^ n ≤ (1 + zN ζ) ^ 4 :=
    calc ‖pwL ζ‖ ^ n ≤ (1 + zN ζ) ^ n := by
          gcongr; exact (norm_pwL_le ζ).trans (by linarith)
      _ ≤ (1 + zN ζ) ^ 4 := pow_le_pow_right₀ (by linarith) hn
  unfold sizeKI
  gcongr
  exact re_pwL_le_im ζ hx

lemma sizeKI_le_sizeK (p ζ : Fin 3 → ℂ) : sizeKI p ζ ≤ sizeK p ζ := by
  unfold sizeKI sizeK
  have := zN_nonneg ζ
  gcongr
  exact zIm_le_zN ζ

lemma zN_sq_le (ζ : Fin 3 → ℂ) : zN ζ ^ 2 ≤ 3 * nsq ζ := by
  simp only [zN, nsq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖ζ 0‖ - ‖ζ 1‖), sq_nonneg (‖ζ 1‖ - ‖ζ 2‖),
    sq_nonneg (‖ζ 0‖ - ‖ζ 2‖)]

/-- `nsq ζ ≤ k²` gives `Σ|ζᵢ| ≤ 2k`. -/
lemma zN_le_two_mul {ζ : Fin 3 → ℂ} {k : ℝ} (hk : 0 ≤ k) (h : nsq ζ ≤ k ^ 2) :
    zN ζ ≤ 2 * k := by
  have hs := zN_sq_le ζ
  have hz := zN_nonneg ζ
  nlinarith

/-- **Real waves have polynomial size.** If `Im ζ = 0`, `‖p‖ ≤ 1` and `nsq ζ ≤ k²`, then
`p e^{iζ·x}` has `C⁴(Q̄)` size `≤ (1 + 2k)⁴`. -/
theorem c4LeV_planeWave_real {ζ p : Fin 3 → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hre : ∀ i, (ζ i).im = 0) (hp : ‖p‖ ≤ 1) (hζ : nsq ζ ≤ k ^ 2) :
    C4LeV (planeWave ζ p) ((1 + 2 * k) ^ 4) := by
  refine c4LeV_mono (c4LeV_planeWave_im ζ p) ?_
  unfold sizeKI
  rw [zIm_eq_zero hre, mul_zero, Real.exp_zero, mul_one]
  have hz := zN_nonneg ζ
  calc ‖p‖ * (1 + zN ζ) ^ 4 ≤ 1 * (1 + 2 * k) ^ 4 := by
        gcongr
        exact zN_le_two_mul hk hζ
    _ = (1 + 2 * k) ^ 4 := one_mul _

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
