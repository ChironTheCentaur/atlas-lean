/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

/-!
# The kernel `|y - z|⁻²` in the anisotropic scaling `(√h Y, h X)`, on a slope cone (BR-11d-2 Q1)

On an `M √h` box of the cap, the curved cap form is compared with `launchOp` in the coordinates
`y = Λ_h ζ`, `Λ_h ζ = (√h ζ₀, √h ζ₁, h ζ₂)` (tangential `√h`, normal `h`). The kernel
`|y - z|⁻²` is not of `#1550`'s isotropic form there:
`‖Λ_h w‖² = h q_h(w)` with `q_h(w) = ‖w‖² - (1 - h) w₂²`. But on the slope cone
`‖w‖² ≤ s (‖w‖² - w₂²)` cut out by the slope weight, the ratio `r_h(w) = ‖w‖² / q_h(w)` is at most
`s` with gradient `O(s² / ‖w‖)`, uniformly in `h ∈ (0, 1]`. So a scaled amplitude `b` times `r_h` is
an `OffDiagAmplitude` with explicit constants and `#1550`'s `H^{-1/2}` form bound applies in `ζ`.

* `scaledSq`, `norm_scaleMap_sq`: `‖Λ_h w‖² = h q_h(w)`;
* `inv_norm_scaleMap_sq`: `‖Λ_h w‖⁻² = h⁻¹ r_h(w) ‖w‖⁻²`, the kernel identity;
* `coneRatio_le`, `norm_fderiv_coneRatio_le`: `r_h ≤ s` and `‖D r_h(w)‖ ≤ (2 s + 4 s²) / ‖w‖` on
  the cone, for `0 < h ≤ 1`;
* `ConeAmp`: hypotheses on a scaled amplitude (vanishes on the diagonal to first order, `C¹` off
  it, supported in the cone and in a ball);
* `offDiagAmplitude_coneAmp`: `b · r_h` is an `OffDiagAmplitude` with
  `C₀ = s B₀`, `C₁ = s B₁ + 4 (s + 2 s²) B₀`;
* `abs_re_inner_le_coneAmp`: the resulting `H^{-1/2}` bound;
* `coneAmp_mul`: a multiplier `m` (`|m| ≤ m₀`, `‖Dm‖ ≤ m₁`) keeps `ConeAmp`, with
  `B₀ ↦ m₀ B₀`, `B₁ ↦ m₀ B₁ + 2 L m₁ B₀`. The conjugation phase `e^{(φ(ξ) - φ(ζ))}` and the
  patching weight `(χ(ξ) - χ(ζ))²` are such multipliers.

## Scope

The constants are uniform in `h ∈ (0, 1]` and explicit in the box size `M`, not independent of it:
on bent chords the cone parameter is `s ≈ 1 + (S + α₁ M)²` and the support radius `L ≳ M`, so the
bound grows polynomially in `M` (and exponentially through `ConeAmp.mul` with the phase). It is used
with `M` fixed first and then `h` small. `InCone` and every bound are in the scaled variable `ζ`.
Abstract: the amplitude `b` is a hypothesis. Not here (BR-11d-2 Q2-Q5, released): which amplitude
the curved cap form minus the curved-bend `launchOp` actually has, and its `h`-uniform bounds. The
linear change of variables `y = Λ_h ζ` in the double integral (Jacobian `h²` in each variable) is
the consumer's.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScaledConeSchur3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MeasureTheory Real Filter Topology Metric Set

/-- `‖w‖² = w₀² + w₁² + w₂²`. -/
lemma norm_sq_eq (w : E3) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]

/-- The quadratic form `q_h(w) = ‖w‖² - (1 - h) w₂²`, so that `‖Λ_h w‖² = h q_h(w)`. -/
def scaledSq (h : ℝ) (w : E3) : ℝ := ‖w‖ ^ 2 - (1 - h) * w 2 ^ 2

/-- The anisotropic scaling `Λ_h w = (√h w₀, √h w₁, h w₂)`. -/
def scaleMap (h : ℝ) (w : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then h * w i else √h * w i)

lemma norm_scaleMap_sq {h : ℝ} (hh : 0 ≤ h) (w : E3) : ‖scaleMap h w‖ ^ 2 = h * scaledSq h w := by
  rw [norm_sq_eq, scaledSq, norm_sq_eq]
  simp only [scaleMap, PiLp.toLp_apply]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true]
  have := Real.sq_sqrt hh
  ring_nf; rw [this]; ring

lemma scaledSq_eq (h : ℝ) (w : E3) : scaledSq h w = w 0 ^ 2 + w 1 ^ 2 + h * w 2 ^ 2 := by
  rw [scaledSq, norm_sq_eq]; ring

lemma scaledSq_pos {h : ℝ} (hh : 0 < h) {w : E3} (hw : w ≠ 0) : 0 < scaledSq h w := by
  rw [scaledSq_eq]
  by_contra hc
  have a0 := sq_nonneg (w 0); have a1 := sq_nonneg (w 1)
  have a2 := mul_nonneg hh.le (sq_nonneg (w 2))
  have e0 : w 0 ^ 2 = 0 := by linarith
  have e1 : w 1 ^ 2 = 0 := by linarith
  have e2 : w 2 ^ 2 = 0 := by
    have : h * w 2 ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hh.ne'
  have z0 := pow_eq_zero_iff two_ne_zero |>.1 e0
  have z1 := pow_eq_zero_iff two_ne_zero |>.1 e1
  have z2 := pow_eq_zero_iff two_ne_zero |>.1 e2
  exact hw (by ext i; fin_cases i <;> simpa)

/-- The ratio `r_h(w) = ‖w‖² / q_h(w)`. -/
def coneRatio (h : ℝ) (w : E3) : ℝ := ‖w‖ ^ 2 * (scaledSq h w)⁻¹

/-- **The kernel identity**: `‖Λ_h w‖⁻² = h⁻¹ r_h(w) ‖w‖⁻²`. -/
theorem inv_norm_scaleMap_sq {h : ℝ} (hh : 0 < h) {w : E3} (hw : w ≠ 0) :
    (‖scaleMap h w‖ ^ 2)⁻¹ = h⁻¹ * coneRatio h w * (‖w‖ ^ 2)⁻¹ := by
  have hq := scaledSq_pos hh hw
  have hn : ‖w‖ ^ 2 ≠ 0 := by positivity
  rw [norm_scaleMap_sq hh.le, coneRatio]
  field_simp

/-- The slope cone `‖w‖² ≤ s (‖w‖² - w₂²)` (normal part at most `√(s - 1)` times the tangential). -/
def InCone (s : ℝ) (w : E3) : Prop := ‖w‖ ^ 2 ≤ s * (‖w‖ ^ 2 - w 2 ^ 2)

lemma isClosed_inCone (s : ℝ) : IsClosed {w : E3 | InCone s w} :=
  isClosed_le (by fun_prop) (by fun_prop)

lemma scaledSq_ge {h s : ℝ} (hh : 0 ≤ h) (hs : 0 < s) {w : E3} (hw : InCone s w) :
    ‖w‖ ^ 2 / s ≤ scaledSq h w := by
  rw [div_le_iff₀ hs, scaledSq]
  have : 0 ≤ s * h * w 2 ^ 2 := by have := sq_nonneg (w 2); positivity
  unfold InCone at hw
  nlinarith [hw]

lemma coneRatio_nonneg {h : ℝ} (hh : 0 < h) (w : E3) : 0 ≤ coneRatio h w := by
  by_cases hw : w = 0
  · simp [coneRatio, hw]
  exact mul_nonneg (by positivity) (inv_nonneg.2 (scaledSq_pos hh hw).le)

lemma coneRatio_le {h s : ℝ} (hh : 0 < h) (hs : 0 < s) {w : E3}
    (hw : InCone s w) : coneRatio h w ≤ s := by
  by_cases hw0 : w = 0
  · simp [coneRatio, hw0, hs.le]
  have hq := scaledSq_pos hh hw0
  rw [coneRatio, ← div_eq_mul_inv, div_le_iff₀ hq]
  have := scaledSq_ge hh.le hs hw
  rw [div_le_iff₀ hs] at this
  linarith

/-! ## The derivative of the ratio -/

/-- The coordinate `w ↦ w₂`. -/
def proj2 : E3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2

lemma proj2_apply (w : E3) : proj2 w = w 2 := rfl

lemma abs_apply2_le (w : E3) : |w 2| ≤ ‖w‖ := by
  have h := norm_sq_eq w
  have : |w 2| ^ 2 ≤ ‖w‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma norm_proj2_le : ‖proj2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [proj2_apply, Real.norm_eq_abs, one_mul]; exact abs_apply2_le w

lemma hasFDerivAt_normSq (w : E3) :
    HasFDerivAt (fun w : E3 => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
  have := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  rwa [ofNat_smul_eq_nsmul (R := ℝ)]

lemma norm_two_innerSL_le (w : E3) : ‖(2 : ℝ) • innerSL ℝ w‖ ≤ 2 * ‖w‖ := by
  rw [norm_smul, innerSL_apply_norm, Real.norm_two]

/-- `q_h` has a derivative of norm at most `4 ‖w‖`, for `0 ≤ h ≤ 1`. -/
lemma exists_hasFDerivAt_scaledSq {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (w : E3) :
    ∃ q' : E3 →L[ℝ] ℝ, HasFDerivAt (scaledSq h) q' w ∧ ‖q'‖ ≤ 4 * ‖w‖ := by
  have h2 : HasFDerivAt (fun w : E3 => w 2 * w 2) (w 2 • proj2 + w 2 • proj2) w :=
    proj2.hasFDerivAt.mul proj2.hasFDerivAt
  have hf := (hasFDerivAt_normSq w).sub (h2.const_mul (1 - h))
  refine ⟨_, hf.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [scaledSq, sq]), ?_⟩
  refine (norm_sub_le _ _).trans ?_
  have hp := norm_proj2_le
  have h1h : |1 - h| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have ha := abs_apply2_le w
  have e : ‖(1 - h) • (w 2 • proj2 + w 2 • proj2)‖ ≤ 2 * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |1 - h| * ‖w 2 • proj2 + w 2 • proj2‖ ≤ 1 * (|w 2| * 1 + |w 2| * 1) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
      _ ≤ 2 * ‖w‖ := by linarith
  linarith [norm_two_innerSL_le w]

/-- `r_h` is differentiable off `0`, with `‖D r_h(w)‖ ≤ (2 s + 4 s²) / ‖w‖` on the cone. -/
lemma exists_hasFDerivAt_coneRatio {h s : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hs : 0 < s) {w : E3}
    (hw0 : w ≠ 0) : ∃ r' : E3 →L[ℝ] ℝ, HasFDerivAt (coneRatio h) r' w ∧
      (InCone s w → ‖r'‖ ≤ (2 * s + 4 * s ^ 2) / ‖w‖) := by
  obtain ⟨q', hq', hqn⟩ := exists_hasFDerivAt_scaledSq hh.le hh1 w
  have hq := scaledSq_pos hh hw0
  have hinv := (hasFDerivAt_inv hq.ne').comp w hq'
  have hr := (hasFDerivAt_normSq w).mul hinv
  refine ⟨_, hr, fun hw => ?_⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hge := scaledSq_ge hh.le hs hw
  set q := scaledSq h w
  have hq' : q⁻¹ ≤ s / ‖w‖ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hq]; rw [div_le_iff₀ hs] at hge
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
  have hsp : ‖(ContinuousLinearMap.toSpanSingleton ℝ (-(q ^ 2)⁻¹)).comp q'‖ ≤
      (q⁻¹) ^ 2 * (4 * ‖w‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity), inv_pow]
    gcongr
  refine (norm_add_le _ _).trans ?_
  simp only [Function.comp_apply]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (inv_pos.2 hq)]
  calc ‖w‖ ^ 2 * ‖(ContinuousLinearMap.toSpanSingleton ℝ (-(q ^ 2)⁻¹)).comp q'‖ +
        q⁻¹ * ‖(2 : ℝ) • innerSL ℝ w‖
      ≤ ‖w‖ ^ 2 * ((s / ‖w‖ ^ 2) ^ 2 * (4 * ‖w‖)) + s / ‖w‖ ^ 2 * (2 * ‖w‖) := by
        gcongr
        · exact hsp.trans (by gcongr)
        · exact norm_two_innerSL_le w
    _ = (2 * s + 4 * s ^ 2) / ‖w‖ := by field_simp; ring

/-! ## Cone amplitudes -/

/-- Hypotheses on a scaled amplitude `b(ξ, ζ)`: `|b| ≤ B₀ |ξ - ζ|`, `C¹` off the diagonal with
`‖Db‖ ≤ B₁`, zero off the slope cone and off `B(z₀, L)²`. -/
structure ConeAmp (b : E3 × E3 → ℝ) (s B₀ B₁ L : ℝ) (z₀ : E3) : Prop where
  s_pos : 0 < s
  L_pos : 0 < L
  B₀_nonneg : 0 ≤ B₀
  B₁_nonneg : 0 ≤ B₁
  smooth : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 b p
  le : ∀ p : E3 × E3, |b p| ≤ B₀ * ‖p.1 - p.2‖
  le' : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ b p‖ ≤ B₁
  cone : ∀ p : E3 × E3, ¬ InCone s (p.1 - p.2) → b p = 0
  supp : ∀ p : E3 × E3, p.1 ∉ ball z₀ L ∨ p.2 ∉ ball z₀ L → b p = 0

lemma coneRatio_sub_comm (h : ℝ) (x y : E3) : coneRatio h (y - x) = coneRatio h (x - y) := by
  have e : (y - x) 2 ^ 2 = (x - y) 2 ^ 2 := by simp only [PiLp.sub_apply]; ring
  rw [coneRatio, coneRatio, scaledSq, scaledSq, norm_sub_rev, e]

/-- The amplitude `b(ξ, ζ) r_h(ξ - ζ)` of the scaled kernel. -/
def scaledAmp (h : ℝ) (b : E3 × E3 → ℝ) (p : E3 × E3) : ℝ := b p * coneRatio h (p.1 - p.2)

/-- The derivative of `p ↦ p.1 - p.2`. -/
def diffCLM : E3 × E3 →L[ℝ] E3 := ContinuousLinearMap.fst ℝ E3 E3 - ContinuousLinearMap.snd ℝ E3 E3

lemma norm_diffCLM_le : ‖diffCLM‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := ContinuousLinearMap.norm_fst_le ℝ E3 E3
  have h2 := ContinuousLinearMap.norm_snd_le ℝ E3 E3
  linarith

lemma contDiffAt_coneRatio {h : ℝ} (hh : 0 < h) {w : E3} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (coneRatio h) w := by
  have h1 : ContDiffAt ℝ 1 (fun w : E3 => ‖w‖ ^ 2) w := (contDiff_norm_sq ℝ).contDiffAt
  have h2 : ContDiffAt ℝ 1 (scaledSq h) w := by
    unfold scaledSq
    exact h1.sub (contDiffAt_const.mul ((proj2.contDiff.contDiffAt).pow 2))
  exact h1.mul (h2.inv (scaledSq_pos hh hw).ne')

theorem scaledAmp_bounds {b : E3 × E3 → ℝ} {s B₀ B₁ L h : ℝ} {z₀ : E3} (hb : ConeAmp b s B₀ B₁ L z₀)
    (hh : 0 < h) (hh1 : h ≤ 1) :
    (∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (scaledAmp h b) p) ∧
    (∀ p : E3 × E3, |scaledAmp h b p| ≤ s * B₀ * ‖p.1 - p.2‖) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ (scaledAmp h b) p‖ ≤ s * B₁ + 4 * (s + 2 * s ^ 2) * B₀) ∧
    (∀ p : E3 × E3, p.1 ∉ ball z₀ L ∨ p.2 ∉ ball z₀ L → scaledAmp h b p = 0) := by
  have hs := hb.s_pos
  have hδ : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ContDiffAt ℝ 1 (fun p : E3 × E3 => coneRatio h (p.1 - p.2)) p := fun p hp =>
    (contDiffAt_coneRatio hh (sub_ne_zero.2 hp)).comp p (contDiff_fst.sub contDiff_snd).contDiffAt
  refine ⟨fun p hp => (hb.smooth p hp).mul (hδ p hp), fun p => ?_, fun p hp => ?_,
    fun p hp => by simp [scaledAmp, hb.supp p hp]⟩
  · by_cases hc : InCone s (p.1 - p.2)
    · rw [scaledAmp, abs_mul, abs_of_nonneg (coneRatio_nonneg hh _)]
      calc |b p| * coneRatio h (p.1 - p.2) ≤ B₀ * ‖p.1 - p.2‖ * s :=
            mul_le_mul (hb.le p) (coneRatio_le hh hs hc) (coneRatio_nonneg hh _)
              (by have := hb.B₀_nonneg; positivity)
        _ = s * B₀ * ‖p.1 - p.2‖ := by ring
    · rw [scaledAmp, hb.cone p hc, zero_mul, abs_zero]
      have := hb.B₀_nonneg; positivity
  · have hw : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    have hC : 0 ≤ s * B₁ + 4 * (s + 2 * s ^ 2) * B₀ := by
      have := hb.B₀_nonneg; have := hb.B₁_nonneg; positivity
    by_cases hc : InCone s (p.1 - p.2)
    · have hbd : HasFDerivAt b (fderiv ℝ b p) p :=
        ((hb.smooth p hp).differentiableAt (by norm_num)).hasFDerivAt
      obtain ⟨r', hr', hrn⟩ := exists_hasFDerivAt_coneRatio hh hh1 hs hw
      have hr0 : HasFDerivAt (coneRatio h) r' (diffCLM p) := by simpa [diffCLM] using hr'
      have hr : HasFDerivAt (fun p : E3 × E3 => coneRatio h (p.1 - p.2)) (r'.comp diffCLM) p :=
        (hr0.comp p diffCLM.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun q => by simp [diffCLM])
      have hprod : HasFDerivAt (fun p => b p * coneRatio h (p.1 - p.2)) _ p := hbd.mul hr
      rw [show scaledAmp h b = fun p => b p * coneRatio h (p.1 - p.2) from rfl, hprod.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (coneRatio_nonneg hh _)]
      have h1 : |b p| * ‖r'.comp diffCLM‖ ≤
          B₀ * ‖p.1 - p.2‖ * ((2 * s + 4 * s ^ 2) / ‖p.1 - p.2‖ * 2) := by
        refine mul_le_mul (hb.le p) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
          (norm_nonneg _) (by have := hb.B₀_nonneg; positivity)
        exact mul_le_mul (hrn hc) norm_diffCLM_le (norm_nonneg _)
          (by have := norm_pos_iff.2 hw; positivity)
      have h2 : coneRatio h (p.1 - p.2) * ‖fderiv ℝ b p‖ ≤ s * B₁ :=
        mul_le_mul (coneRatio_le hh hs hc) (hb.le' p hp) (norm_nonneg _) hs.le
      have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hw
      have h3 : B₀ * ‖p.1 - p.2‖ * ((2 * s + 4 * s ^ 2) / ‖p.1 - p.2‖ * 2) =
          4 * (s + 2 * s ^ 2) * B₀ := by field_simp; ring
      linarith
    · -- off the closed cone, `b` vanishes near `p`
      have hopen : IsOpen {p : E3 × E3 | ¬ InCone s (p.1 - p.2)} :=
        (isClosed_inCone s).isOpen_compl.preimage (continuous_fst.sub continuous_snd)
      have hev : scaledAmp h b =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hc] with q hq
        simp [scaledAmp, hb.cone q hq]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hC

/-- **The scaled amplitude is an `OffDiagAmplitude`**, with explicit constants, for every
`h ∈ (0, 1]` and every `D > 2 L`. -/
theorem offDiagAmplitude_coneAmp {b : E3 × E3 → ℝ} {s B₀ B₁ L h D : ℝ} {z₀ : E3}
    (hb : ConeAmp b s B₀ B₁ L z₀) (hh : 0 < h) (hh1 : h ≤ 1) (hLD : 2 * L < D) :
    OffDiagAmplitude (fun x y => scaledAmp h b (x, y))
      (fun x y => (fderiv ℝ (scaledAmp h b) (x, y)).comp (ContinuousLinearMap.inl ℝ E3 E3))
      (s * B₀) (s * B₁ + 4 * (s + 2 * s ^ 2) * B₀) D := by
  obtain ⟨h1, h2, h3, h4⟩ := scaledAmp_bounds hb hh hh1
  have := hb.s_pos; have := hb.B₀_nonneg; have := hb.B₁_nonneg
  exact offDiagAmplitude_of_contDiffAt hb.L_pos hLD (by positivity) (by positivity) h1 h2 h3 h4

/-- The swapped amplitude `b(ζ, ξ)` is a cone amplitude when `b` is one with the same constants
(the cone and the ball are symmetric). -/
theorem ConeAmp.swap {b : E3 × E3 → ℝ} {s B₀ B₁ L : ℝ} {z₀ : E3} (hb : ConeAmp b s B₀ B₁ L z₀)
    (hsm : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (fun p => b p.swap) p)
    (hd : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ (fun p => b p.swap) p‖ ≤ B₁) :
    ConeAmp (fun p => b p.swap) s B₀ B₁ L z₀ where
  s_pos := hb.s_pos
  L_pos := hb.L_pos
  B₀_nonneg := hb.B₀_nonneg
  B₁_nonneg := hb.B₁_nonneg
  smooth := hsm
  le p := by simpa [norm_sub_rev] using hb.le p.swap
  le' := hd
  cone p hp := hb.cone p.swap fun hc => hp (by
    have e : (p.2 - p.1) 2 ^ 2 = (p.1 - p.2) 2 ^ 2 := by simp only [PiLp.sub_apply]; ring
    unfold InCone at hc ⊢
    rwa [Prod.fst_swap, Prod.snd_swap, norm_sub_rev, e] at hc)
  supp p hp := hb.supp p.swap (by simpa [or_comm] using hp)

/-- **The `H^{-1/2}` form bound in the scaled variable.** If `b` and its swap are cone amplitudes,
the operator with kernel `b(ξ, ζ) r_h(ξ - ζ) |ξ - ζ|⁻²` satisfies `#1550`'s bound with
`C₀ = s B₀`, `C₁ = s B₁ + 4 (s + 2 s²) B₀` and `D = 3 L`, uniformly in `h ∈ (0, 1]`. -/
theorem abs_re_inner_le_coneAmp {b : E3 × E3 → ℝ} {s B₀ B₁ L h lam : ℝ} {z₀ : E3}
    (hb : ConeAmp b s B₀ B₁ L z₀) (hb' : ConeAmp (fun p => b p.swap) s B₀ B₁ L z₀)
    (hh : 0 < h) (hh1 : h ≤ 1) (hlam : 0 < lam) (f : SchwartzMap E3 ℂ) :
    |(inner ℂ ((offDiagAmplitude_coneAmp hb hh hh1 (by linarith [hb.L_pos] : 2 * L < 3 * L)).op
        (f.toLp 2)) (f.toLp 2)).re| ≤
      4 * π * (3 * L) * √(lam * (3 * L * (s * B₀)) ^ 2 +
        3 * (s * B₁ + 4 * (s + 2 * s ^ 2) * B₀ + 2 * (s * B₀)) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hsw : (fun x y => scaledAmp h b (y, x)) =
      fun x y => scaledAmp h (fun p => b p.swap) (x, y) := by
    funext x y; simp only [scaledAmp, Prod.swap_prod_mk]; rw [coneRatio_sub_comm]
  have h₂ := offDiagAmplitude_coneAmp hb' hh hh1 (by linarith [hb.L_pos] : 2 * L < 3 * L)
  rw [← hsw] at h₂
  exact (offDiagAmplitude_coneAmp hb hh hh1 (by linarith [hb.L_pos])).abs_re_inner_le h₂ hlam f

/-! ## Multipliers: the conjugation phase and the patching weight -/

/-- **A bounded `C¹` multiplier keeps a cone amplitude**: if `|m| ≤ m₀` and `‖Dm‖ ≤ m₁` on the
closed ball squared, `b m` is a cone amplitude with `B₀ ↦ m₀ B₀` and
`B₁ ↦ m₀ B₁ + 2 L m₁ B₀`. For the conjugation phase `m = e^{φ(ξ) - φ(ζ)}` with `‖Dφ‖ ≤ P` one can
take `m₀ = e^{2 L P}`, `m₁ = 2 P e^{2 L P}`; for the patching weight `m = (χ(ξ) - χ(ζ))²` with
`‖Dχ‖ ≤ K`, `m₀ = (2 L K)²`, `m₁ = 8 L K²`. -/
theorem ConeAmp.mul {b m : E3 × E3 → ℝ} {s B₀ B₁ L m₀ m₁ : ℝ} {z₀ : E3}
    (hb : ConeAmp b s B₀ B₁ L z₀) (hm0 : 0 ≤ m₀) (hm1 : 0 ≤ m₁)
    (hms : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 m p)
    (hmb : ∀ p : E3 × E3, p.1 ∈ closedBall z₀ L → p.2 ∈ closedBall z₀ L →
      |m p| ≤ m₀ ∧ ‖fderiv ℝ m p‖ ≤ m₁) :
    ConeAmp (fun p => b p * m p) s (m₀ * B₀) (m₀ * B₁ + 2 * L * m₁ * B₀) L z₀ where
  s_pos := hb.s_pos
  L_pos := hb.L_pos
  B₀_nonneg := mul_nonneg hm0 hb.B₀_nonneg
  B₁_nonneg := by have := hb.B₀_nonneg; have := hb.B₁_nonneg; have := hb.L_pos; positivity
  smooth p hp := (hb.smooth p hp).mul (hms p hp)
  le p := by
    by_cases hin : p.1 ∈ ball z₀ L ∧ p.2 ∈ ball z₀ L
    · have hm := (hmb p (ball_subset_closedBall hin.1) (ball_subset_closedBall hin.2)).1
      rw [abs_mul]
      calc |b p| * |m p| ≤ B₀ * ‖p.1 - p.2‖ * m₀ :=
            mul_le_mul (hb.le p) hm (abs_nonneg _) (by have := hb.B₀_nonneg; positivity)
        _ = m₀ * B₀ * ‖p.1 - p.2‖ := by ring
    · rw [not_and_or] at hin
      rw [hb.supp p hin, zero_mul, abs_zero]
      have := mul_nonneg hm0 hb.B₀_nonneg; positivity
  le' p hp := by
    have hC : 0 ≤ m₀ * B₁ + 2 * L * m₁ * B₀ := by
      have := hb.B₀_nonneg; have := hb.B₁_nonneg; have := hb.L_pos; positivity
    by_cases hin : p.1 ∈ closedBall z₀ L ∧ p.2 ∈ closedBall z₀ L
    · obtain ⟨hm, hdm⟩ := hmb p hin.1 hin.2
      have hbd : HasFDerivAt b (fderiv ℝ b p) p :=
        ((hb.smooth p hp).differentiableAt (by norm_num)).hasFDerivAt
      have hmd : HasFDerivAt m (fderiv ℝ m p) p :=
        ((hms p hp).differentiableAt (by norm_num)).hasFDerivAt
      have hprod : HasFDerivAt (fun p => b p * m p) _ p := hbd.mul hmd
      rw [hprod.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hr : ‖p.1 - p.2‖ ≤ 2 * L := by
        have := norm_sub_le (p.1 - z₀) (p.2 - z₀)
        rw [sub_sub_sub_cancel_right] at this
        have h3 := mem_closedBall_iff_norm.1 hin.1
        have h4 := mem_closedBall_iff_norm.1 hin.2
        linarith
      have h1 : |b p| * ‖fderiv ℝ m p‖ ≤ B₀ * (2 * L) * m₁ :=
        mul_le_mul ((hb.le p).trans (mul_le_mul_of_nonneg_left hr hb.B₀_nonneg)) hdm
          (norm_nonneg _) (by have := hb.B₀_nonneg; have := hb.L_pos; positivity)
      have h2 : |m p| * ‖fderiv ℝ b p‖ ≤ m₀ * B₁ :=
        mul_le_mul hm (hb.le' p hp) (norm_nonneg _) hm0
      linarith
    · -- outside the closed ball squared, `b` vanishes near `p`
      have hopen : IsOpen {p : E3 × E3 | ¬ (p.1 ∈ closedBall z₀ L ∧ p.2 ∈ closedBall z₀ L)} := by
        have : IsClosed {p : E3 × E3 | p.1 ∈ closedBall z₀ L ∧ p.2 ∈ closedBall z₀ L} :=
          (isClosed_closedBall.preimage continuous_fst).inter
            (isClosed_closedBall.preimage continuous_snd)
        exact this.isOpen_compl
      have hev : (fun p => b p * m p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hin] with q hq
        rw [Set.mem_ofPred_eq, not_and_or] at hq
        rw [hb.supp q (hq.imp (fun h h' => h (ball_subset_closedBall h'))
          (fun h h' => h (ball_subset_closedBall h'))), zero_mul]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hC
  cone p hp := by rw [hb.cone p hp, zero_mul]
  supp p hp := by rw [hb.supp p hp, zero_mul]

end MathlibExt.Analysis.Scattering.ScaledConeSchur3D
