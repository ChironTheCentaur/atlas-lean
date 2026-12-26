/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D

/-!
# The amplitude and remainder pieces of the Step 0 form (Theorem A, MS6c-2a, step 3)

A Schwartz amplitude has `‖ιa‖²_{Ẋ^{1/2}_ζ} ≤ (1 + 4τ) M(a)` with the frame-free
`M(a) = ∫ (1 + |2πξ|)² |â|²` (`sq_norm_habEmbedDot_le_ampM`; `M(a) < ∞` by comparing with
`X^{1/2}` at `τ = 1`). With the density identities, every bounded `B` extending the Step 0 form
bounds the three pieces with a realised remainder (`stepZero_pieces_le`):
`|s(a₁, w₂)| ≤ ‖B‖ √((1+4τ)M(a₁)) ‖ψ₂‖`, `|s(w₁, a₂)| ≤ ‖B‖ ‖ψ₁‖ √((1+4τ)M(a₂))`,
`|s(w₁, w₂)| ≤ ‖B‖ ‖ψ₁‖ ‖ψ₂‖`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D

open MeasureTheory Filter
open scoped SchwartzMap ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D

/-- `(1 + |k|)² ≤ 50 (|p_ζ(k)| + 1)` at `τ = 1`. -/
theorem one_add_sq_le_habSym_one (F : HabFrame) (k : R3) :
    (1 + ‖k‖) ^ 2 ≤ 50 * (‖habSym 1 F k‖ + 1) := by
  have h2 : |inner ℝ F.e2 k| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm F.e2 k
    rwa [F.norm_e2, one_mul] at this
  have hre : ‖k‖ ^ 2 - 2 * ‖k‖ ≤ ‖habSym 1 F k‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp only [habSym, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [abs_le] at h2
    refine le_trans ?_ (neg_le_abs _)
    linarith [h2.2]
  have hk := norm_nonneg k
  have hm := norm_nonneg (habSym 1 F k)
  rcases le_or_gt 4 ‖k‖ with h | h
  · nlinarith
  · nlinarith

/-- The frame-free amplitude size `M(a) = ∫ (1 + |2πξ|)² |â(ξ)|²`. -/
def ampM (a : 𝓢(R3, ℂ)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖freq ξ‖) ^ 2) * ‖(𝓕 a : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2

theorem ampM_lt_top (F : HabFrame) (a : 𝓢(R3, ℂ)) : ampM a < ⊤ := by
  refine lt_of_le_of_lt (b := ENNReal.ofReal 50 * habX 1 F (1 / 2) a) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (habX_half_lt_top zero_le_one F a))
  rw [habX, habXHat_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) zero_le_one,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (one_add_sq_le_habSym_one F _)

/-- `‖u‖²_{Ẋ^{1/2}_ζ} ≤ (1 + 4|τ|) M(u)`. -/
theorem habXdot_half_le_ampM (τ : ℝ) (F : HabFrame) (a : 𝓢(R3, ℂ)) :
    habXdot τ F (1 / 2) a ≤ ENNReal.ofReal (1 + 4 * |τ|) * ampM a := by
  rw [habXdot, habXdotHat_half, ampM, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (norm_habSym_le_any τ F _)

theorem norm_habEmbedDot_le_ampM (τ : ℝ) (F : HabFrame) (a : 𝓢(R3, ℂ)) :
    ‖habEmbedDot τ F a‖ ≤ Real.sqrt ((1 + 4 * |τ|) * (ampM a).toReal) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_norm_habEmbedDot]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ampM_lt_top F a).ne) (habXdot_half_le_ampM τ F a)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ} {F : HabFrame}

/-- **MS6c-2a, step 3.** The three Step 0 pieces with a realised remainder, bounded by `‖B‖`. -/
theorem stepZero_pieces_le {Φ₁ : HabXDotSp τ F → R3 → ℂ} {DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ}
    {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ} {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ F Φ₁ DΦ₁) (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂)
    (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) (Φ₂ ψ₂) (fun j => DΦ₂ (unitE j) ψ₂) x‖ ≤
        ‖B‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ ∧
    ‖∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) a₂ (sGrad a₂) x‖ ≤
        ‖B‖ * ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) ∧
    ‖∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) (Φ₂ ψ₂)
        (fun j => DΦ₂ (unitE j) ψ₂) x‖ ≤ ‖B‖ * ‖ψ₁‖ * ‖ψ₂‖ := by
  have hop : ∀ φ₁ φ₂, ‖B φ₁ φ₂‖ ≤ ‖B‖ * ‖φ₁‖ * ‖φ₂‖ := fun φ₁ φ₂ => B.le_opNorm₂ φ₁ φ₂
  refine ⟨?_, ?_, ?_⟩
  · rw [← stepZero_identity_left hR₂ hP₁ hP₂ hB a₁ ψ₂]
    refine (hop _ _).trans ?_
    gcongr
    exact norm_habEmbedDot_le_ampM τ F a₁
  · have e : (∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) a₂ (sGrad a₂) x) =
        B ψ₁ (habEmbedDot τ F.neg a₂) := by
      rw [stepZero_identity_both hR₁ hR₂ hP₁ hP₂ hB ψ₁ (habEmbedDot τ F.neg a₂)]
      refine integral_congr_ae ?_
      filter_upwards [hR₂.1 a₂, hR₂.2.1 (unitE 0) a₂, hR₂.2.1 (unitE 1) a₂,
        hR₂.2.1 (unitE 2) a₂] with x h0 h1 h2 h3
      simp only [stepZeroIntegrand, Fin.sum_univ_three, h0, h1, h2, h3, sGrad]
    rw [e]
    refine (hop _ _).trans ?_
    gcongr
    exact norm_habEmbedDot_le_ampM τ F.neg a₂
  · rw [← stepZero_identity_both hR₁ hR₂ hP₁ hP₂ hB ψ₁ ψ₂]
    exact hop _ _

end MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
