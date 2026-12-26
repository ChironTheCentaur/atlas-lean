/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCutSix3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

/-!
# The per-frame bound for `J` (Theorem A, MS6d, first piece)

The Step 0 integrand is bilinear, so for `fᵢ = aᵢ + Φᵢψᵢ`
`∫ s(f₁, f₂) = ∫ s(a₁, a₂) + ∫ s(a₁, w₂) + ∫ s(w₁, a₂) + ∫ s(w₁, w₂)` with all four integrable
(`integral_stepZero_cgoF_split`), and the last three are bounded by `stepZero_pieces_le`
(`norm_integral_stepZero_cgoF_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ} {F : HabFrame}

/-- The Step 0 integrand is bilinear: the four pieces of `s(a + w, b + z)`. -/
theorem stepZeroIntegrand_add4 (P₁ P₂ : MagPot) (a w b z : R3 → ℂ) (Da Dw Db Dz : Fin 3 → R3 → ℂ)
    (x : R3) :
    stepZeroIntegrand P₁ P₂ (fun y => a y + w y) (fun j y => Da j y + Dw j y)
        (fun y => b y + z y) (fun j y => Db j y + Dz j y) x =
      stepZeroIntegrand P₁ P₂ a Da b Db x + stepZeroIntegrand P₁ P₂ a Da z Dz x +
        stepZeroIntegrand P₁ P₂ w Dw b Db x + stepZeroIntegrand P₁ P₂ w Dw z Dz x := by
  simp only [stepZeroIntegrand, Fin.sum_univ_three]
  ring

theorem cgoDF_eq_sGrad (DΦ : R3 → HabXDotSp τ F → R3 → ℂ) (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F) :
    cgoDF DΦ a ψ = fun j y => sGrad a j y + DΦ (unitE j) ψ y := by
  funext j y; simp only [cgoDF, sGrad, UnboundedMagneticCGO3D.pd_schwartz]

variable {Φ₁ : HabXDotSp τ F → R3 → ℂ} {DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ}
  {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ} {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ}

/-- **The four pieces**, all integrable on `ℝ³`. -/
theorem integral_stepZero_cgoF_split (hR₁ : HabRealise6 τ F Φ₁ DΦ₁)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    Integrable (stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
      (cgoDF DΦ₂ a₂ ψ₂)) ∧
    ∫ x, stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
      (cgoDF DΦ₂ a₂ ψ₂) x =
      (∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x) +
      (∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) (Φ₂ ψ₂) (fun j => DΦ₂ (unitE j) ψ₂) x) +
      (∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) a₂ (sGrad a₂) x) +
      ∫ x, stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) (Φ₂ ψ₂)
        (fun j => DΦ₂ (unitE j) ψ₂) x := by
  have Iaa := integrable_stepZeroIntegrand hP₁.magIntCoeff hP₂.magIntCoeff a₁ a₂
  have Iaw := (pair_stepZero_left hR₂ hP₁ hP₂ a₁).2 ψ₂
  have Iwa := (pair_stepZero_right hR₁ hP₁ hP₂ (a₂.memLp 6 volume)
    (fun j => (∂_{unitE j} a₂ : 𝓢(R3, ℂ)).memLp 2 volume)).2 ψ₁
  have Iww : Integrable fun x => stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁)
      (Φ₂ ψ₂) (fun j => DΦ₂ (unitE j) ψ₂) x := by
    obtain ⟨φ, hφc, hφ⟩ := exists_schwartz_test_one R₀
    obtain ⟨-, h6, h2⟩ := memLp_cut_Phi hR₂ ψ₂ φ φ.continuous hφc
    refine ((pair_stepZero_right hR₁ hP₁ hP₂ h6 h2).2 ψ₁).congr
      (Eventually.of_forall fun x => ?_)
    exact (stepZeroIntegrand_cut_right hP₁ hP₂ hφ _ _ _ _ x).symm
  have hpt : (stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
      (cgoDF DΦ₂ a₂ ψ₂)) = fun x =>
      stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x +
      stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) (Φ₂ ψ₂) (fun j => DΦ₂ (unitE j) ψ₂) x +
      stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) a₂ (sGrad a₂) x +
      stepZeroIntegrand P₁ P₂ (Φ₁ ψ₁) (fun j => DΦ₁ (unitE j) ψ₁) (Φ₂ ψ₂)
        (fun j => DΦ₂ (unitE j) ψ₂) x := by
    funext x
    rw [cgoDF_eq_sGrad, cgoDF_eq_sGrad]
    exact stepZeroIntegrand_add4 P₁ P₂ a₁ (Φ₁ ψ₁) a₂ (Φ₂ ψ₂) _ _ _ _ x
  rw [hpt]
  refine ⟨((Iaa.add Iaw).add Iwa).add Iww, ?_⟩
  have e1 := integral_add ((Iaa.add Iaw).add Iwa) Iww
  have e2 := integral_add (Iaa.add Iaw) Iwa
  have e3 := integral_add Iaa Iaw
  simp only [Pi.add_apply] at e1 e2 e3
  rw [e1, e2, e3]

theorem stepZeroIntegrand_eq_zero_of_lt (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {x : R3} (hx : R₀ < ‖x‖) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (v : R3 → ℂ)
    (H : Fin 3 → R3 → ℂ) : stepZeroIntegrand P₁ P₂ u G v H x = 0 := by
  simp only [stepZeroIntegrand, hP₁.A0 _ x hx, hP₁.g00 x hx, hP₁.gj0 _ x hx,
    hP₂.A0 _ x hx, hP₂.g00 x hx, hP₂.gj0 _ x hx, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero, sub_self]

/-- With potentials supported in `‖x‖ ≤ R₀ < 1`, the Step 0 integral over `B` is the one over `ℝ³`. -/
theorem integral_μB_stepZero (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (v : R3 → ℂ) (H : Fin 3 → R3 → ℂ) :
    ∫ x, stepZeroIntegrand P₁ P₂ u G v H x ∂μB = ∫ x, stepZeroIntegrand P₁ P₂ u G v H x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  refine stepZeroIntegrand_eq_zero_of_lt hP₁ hP₂ ?_ u G v H
  simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
  linarith

/-- **The unconjugated Step 0 term**: `|∫_B s(f₁, f₂)| ≤ |∫ s(a₁, a₂)| +
‖B‖(√((1+4|τ|)M(a₁))‖ψ₂‖ + ‖ψ₁‖√((1+4|τ|)M(a₂)) + ‖ψ₁‖‖ψ₂‖)`. -/
theorem norm_integral_stepZero_cgoF_le (hR₁ : HabRealise6 τ F Φ₁ DΦ₁)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    (hR : R₀ < 1) {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
      (cgoDF DΦ₂ a₂ ψ₂) x ∂μB‖ ≤
      ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ +
        ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
          ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
  rw [integral_μB_stepZero hP₁ hP₂ hR, (integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂).2]
  obtain ⟨h1, h2, h3⟩ := stepZero_pieces_le hR₁ hR₂ hP₁ hP₂ hB a₁ a₂ ψ₁ ψ₂
  refine norm_add₄_le.trans ?_
  have := norm_nonneg B
  nlinarith [h1, h2, h3]

/-- Three-factor Hölder `3, 6, 2`. -/
theorem norm_integral_mul3_le {μ : Measure R3} {g h k : R3 → ℂ} (hg : MemLp g 3 μ)
    (hh : MemLp h 6 μ) (hk : MemLp k 2 μ) :
    ‖∫ x, g x * h x * k x ∂μ‖ ≤
      (eLpNorm g 3 μ).toReal * (eLpNorm h 6 μ).toReal * (eLpNorm k 2 μ).toReal := by
  have m1 : MemLp (g * h) 2 μ := hg.mul hh
  have hmul : eLpNorm (g * h * k) 1 μ ≤ eLpNorm g 3 μ * eLpNorm h 6 μ * eLpNorm k 2 μ := by
    have e1 : eLpNorm (g * h * k) 1 μ ≤ eLpNorm (g * h) 2 μ * eLpNorm k 2 μ :=
      eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) m1.aestronglyMeasurable hk.aestronglyMeasurable
    have e2 : eLpNorm (g * h) 2 μ ≤ eLpNorm g 3 μ * eLpNorm h 6 μ :=
      eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) hg.aestronglyMeasurable hh.aestronglyMeasurable
    exact e1.trans (mul_le_mul_left e2 _)
  calc ‖∫ x, g x * h x * k x ∂μ‖ ≤ ∫ x, ‖(g * h * k) x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (g * h * k) 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm (m1.aestronglyMeasurable.mul hk.aestronglyMeasurable), eLpNorm_one_eq_lintegral_eNorm]
        exact m1.aestronglyMeasurable.mul hk.aestronglyMeasurable
    _ ≤ (eLpNorm g 3 μ * eLpNorm h 6 μ * eLpNorm k 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hg.eLpNorm_ne_top
          hh.eLpNorm_ne_top) hk.eLpNorm_ne_top) hmul
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]

end MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
