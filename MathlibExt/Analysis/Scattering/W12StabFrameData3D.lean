/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabJetBessel3D
public import MathlibExt.Analysis.Scattering.W12StabTraceErr3D
public import MathlibExt.Analysis.Scattering.W12StabFrameErr3D

/-!
# The data-error trace bound `FrameDataBound` (CAL-STAB-ROUGH-W12, SB4 slice 3c, R5)

The named input of SB6 (`W12StabFrameErr3D.FrameDataBound`) is discharged here from a DtN
distance `δ` (`HasWeakDtNDistLe … δ`): the compression defect `E = P Q_T P − P N P` of a frame is
trace class with

  `‖E‖₁ ≤ δ √(c₁² jetK(τ, |Q|, a, b, (2C)² M₁⁺)) √(c₂² jetK(τ, |Q|, a, b, (2C)² M₂⁻))`,

`c_j = 4 N_j e^{|τ| 3L/2}` (`N_j` the cut constant of `χ_j`), `a = ‖Lφ𝒜‖`-bound
`√(lowB τ 4 · ∫ηB²) + √2/(4τ)`, `b = ‖Ld𝒜‖`-bound `4τ√(lowB τ 4 · ∫ηB²) + √2` (`ηB = boxBump`, `1` on
`Q_L`), `C = molC B` (so `‖W_j‖ ≤ 2C`), and `M₁⁺`, `M₂⁻` the Hilbert–Schmidt bounds of the two
sources at the full potential `molV`.

Power of `τ`: `jetK = O(τ³)` (value weight `(4 + 6|τ|)²` times `a² = O(τ)`, gradient `b² = O(τ³)`,
plane waves `O(τ²)`), so `D = O(τ³ e^{3|τ|L}) δ (M₁⁺ M₂⁻)^{1/2}`: `T³`, under the paper's `T⁴`.

* `trSummable_trNormW_compDefect_le`: the bound for any frame data (generic coefficients);
* `frameDataBound_of_dataErr`: **`FrameDataBound … D`** for the mollified family.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabFrameData3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12TraceSplit3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D
open MathlibExt.Analysis.Scattering.W12FrameBound3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12FrameInstance3D
open MathlibExt.Analysis.Scattering.W12TraceBound3D
open MathlibExt.Analysis.Scattering.W12SourceColumns3D
open MathlibExt.Analysis.Scattering.W12TailInverse3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12SourceFourier3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "L2" => Lp ℂ 2 (volume : Measure R3)

open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open Filter Set Metric Topology
open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D
open MeasureTheory Filter Set Metric Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MathlibExt.Analysis.Scattering.W12StabFrameErr3D
open MathlibExt.Analysis.Scattering.W12StabTraceErr3D
open MathlibExt.Analysis.Scattering.W12StabJetBessel3D
open MathlibExt.Analysis.Scattering.W12StabJetMul3D
open MathlibExt.Analysis.Scattering.W12StabBoxRealise3D
open MathlibExt.Analysis.Scattering.W12StabPairingErr3D
open MathlibExt.Analysis.Scattering.W12StabDataError3D
open MathlibExt.Analysis.Scattering.W12StabSizes3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D


/-- The `‖Lφ 𝒜‖` bound at `R = 4` (`norm_Lφ_opAL_le`). -/
def aR (τ I : ℝ) : ℝ := √(lowB τ 4 * I) + √2 / (4 * τ)

/-- The `‖Ld_i 𝒜‖` bound at `R = 4` (`norm_Ld_opAL_le`). -/
def bR (τ I : ℝ) : ℝ := 4 * τ * √(lowB τ 4 * I) + √2

/-- **The data-error constant** `δ √(c₁² K₁) √(c₂² K₂)`. -/
def dataErrD (τ L δ N₁ N₂ w₁ w₂ M₁ M₂ I : ℝ) : ℝ :=
  δ * (√(jetC τ N₁ L ^ 2 * jetK τ (L ^ 3) (aR τ I) (bR τ I) (w₁ ^ 2 * M₁)) *
    √(jetC τ N₂ L ^ 2 * jetK τ (L ^ 3) (aR τ I) (bR τ I) (w₂ ^ 2 * M₂)))

section Generic

variable {τ : ℝ} {F : HabFrame}

set_option maxHeartbeats 1600000 in
-- the pairing bound carries the full compression expression
/-- **The data-error trace bound for one frame** (any two media with a DtN distance `δ`). -/
theorem trSummable_trNormW_compDefect_le (hτ : 0 < τ) (P : PieceData τ F)
    (hR6 : HabRealise6 τ F P.Φ P.DΦ) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {N₁ N₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ N₁) (hc₂ : IsCut χ₂ N₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (r₁ x = 0 ∧ V₁ x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (r₂ x = 0 ∧ V₂ x = 0 ∧ ∀ m, G₂ m x = 0))
    {W₁ W₂ F₁ F₂ : L2 →L[ℂ] L2}
    (hW₁ : (opT hτ.ne' F (formR (habZeta τ F) r₁ V₁ G₁ P.Lφ P.Ld) - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (opT hτ.ne' F (formR (habZeta τ F) r₂ V₂ G₂ P.Lφ P.Ld) - F₂) = 1)
    {w₁ w₂ M₁ M₂ : ℝ} (hw₁ : ‖W₁‖ ≤ w₁) (hw₂ : ‖W₂‖ ≤ w₂)
    (hM₁ : BesselBound (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      r₁ V₁ G₁) M₁)
    (hM₂ : BesselBound (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      r₂ V₂ G₂) M₂) :
    TrSummable wBasis (compDefect
      (compat F₁ F₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁ V₁ G₁)
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂ V₂ G₂)
        ).starProjection
      (freeQ (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 r₁ V₁ G₁ -
        freeQ (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 r₂ V₂ G₂)
      (respOp W₁ (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          r₁ V₁ G₁)
          (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁ V₁ G₁) -
        respOp W₂ (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          r₂ V₂ G₂)
          (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂ V₂ G₂)))
    ∧ trNormW (compDefect
      (compat F₁ F₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁ V₁ G₁)
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂ V₂ G₂)
        ).starProjection
      (freeQ (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 r₁ V₁ G₁ -
        freeQ (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 r₂ V₂ G₂)
      (respOp W₁ (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          r₁ V₁ G₁)
          (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁ V₁ G₁) -
        respOp W₂ (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          r₂ V₂ G₂)
          (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂ V₂ G₂)))
      ≤ ENNReal.ofReal (dataErrD τ L δ N₁ N₂ w₁ w₂ M₁ M₂ (∫ x, (boxBump hL x) ^ 2)) := by
  set Cp := srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₁ V₁ G₁
  set Cm := srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld r₂ V₂ G₂
  have hpt := norm_inner_compress_sub_le_W12 hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P)
    he3 hR6 (hLφ_ηC P) (hLd_ηC P) h13 h23 hL hc_min hδ hγ₁ hγ₂ hCγ₁ hCγ₂ hχ₁ hχ₂ hne₁ hne₂
    hc₁ hc₂ hb hout r₁ V₁ r₂ V₂ G₁ G₂ hcoef₁ hcoef₂ (hηr_of_sq P hηr₁) (hηr_of_sq P hηr₂) hW₁ hW₂
  -- the realisation norms at `R = 4`
  have ha := norm_Lφ_opAL_le hτ (le_refl (4 : ℝ)) (boxPiece P hR6 hL) (abs_boxBump_le hL)
  have hb' := norm_Ld_opAL_le hτ (le_refl (4 : ℝ)) (boxPiece P hR6 hL) (abs_boxBump_le hL)
  -- Bessel bounds of `W₁ C₁⁺` and `W₂† C₂⁻`
  have hC₁ : BesselBound (W₁ ∘L Cp) (w₁ ^ 2 * M₁) :=
    besselBound_mono (besselBound_comp_left hM₁ W₁) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hw₁ 2) (besselBound_nonneg hM₁))
  have hC₂ : BesselBound (adjoint W₂ ∘L Cm) (w₂ ^ 2 * M₂) :=
    besselBound_mono (besselBound_comp_left hM₂ (adjoint W₂)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by rw [adjoint.norm_map]; exact hw₂) 2)
      (besselBound_nonneg hM₂))
  have hα := besselBound_alphaJ hτ.ne' he3 hL P hR6 N₁ hC₁ ha hb'
  have hβ := besselBound_betaJ hτ.ne' he3 hL P hR6 N₂ hC₂ ha hb'
  rw [μBox3_real_univ hL] at hα hβ
  have key := trSummable_trNormW_le_of_compress (Submodule.starProjection_norm_le _) hδ0 hα hβ
    (A := fun g => cgoCutNorm hτ.ne' hR6 he3 hL hc₁ (W₁ (Cp g)) g)
    (B := fun k => cgoCutNorm hτ.ne' (habRealise6_conj hR6) he3 hL hc₂
      (star (adjoint W₂ (Cm k))) (star k))
    (fun g => cgoCutNorm_nonneg _ _ _ _ _ _ _) (fun k => cgoCutNorm_nonneg _ _ _ _ _ _ _)
    (fun g => cgoCutNorm_le_alphaJ hτ.ne' he3 hL hc₁ P hR6 (W₁ ∘L Cp) g)
    (fun k => cgoCutNorm_conj_le_betaJ hτ.ne' he3 hL hc₂ P hR6 (adjoint W₂ ∘L Cm) k) hpt
  exact key

end Generic

section Mollified

variable {h₁ h₂ : R3 → ℝ} {R₀ : ℝ} {B : ℝ} {T τ : ℝ} {F : HabFrame}

set_option maxHeartbeats 1600000 in
-- instantiates the frame bound for the mollified family: two packages, the pairing, the jets
/-- **R5: the data-error input of SB6 is discharged.** For two mollified media whose DtN maps on
the box are `δ`-close (`HasWeakDtNDistLe … δ`), `FrameDataBound … D` holds with the explicit
`D = dataErrD τ L δ N₁ N₂ (2C) (2C) M₁⁺ M₂⁻ ∫ηB²` (`C = molC B`, `N_j` the cut constants of
`molChi T h_j`, `M₁⁺, M₂⁻` the Hilbert–Schmidt bounds of the two sources at `molV`). -/
theorem frameDataBound_of_dataErr
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T)) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    (P : PieceData τ F) (hR6 : HabRealise6 τ F P.Φ P.DΦ)
    (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → P.η x = 1)
    {L c_min C_max : ℝ} (hL : 0 < L) (hLR : 2 * (R₀ + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₁))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₂))}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    {N₁ N₂ : ℝ} (hN₁ : IsCut (molChi T h₁) N₁) (hN₂ : IsCut (molChi T h₂) N₂) {M₁ M₂ : ℝ}
    (hM₁ : BesselBound (srcPlus (zero_lt_one.trans_le (hT.trans hτ.1)).ne' F (continuous_ηC P)
      (hasCompactSupport_ηC P) he3 P.Lφ P.Ld (molR T (expW h₁) h₁) (molV T (expW h₁) h₁)
      (molG T (expW h₁) h₁)) M₁)
    (hM₂ : BesselBound (srcMinus (zero_lt_one.trans_le (hT.trans hτ.1)).ne' F (continuous_ηC P)
      (hasCompactSupport_ηC P) he3 P.Lφ P.Ld (molR T (expW h₂) h₂) (molV T (expW h₂) h₂)
      (molG T (expW h₂) h₂)) M₂) :
    FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P he3
      (dataErrD τ L δ N₁ N₂ (2 * molC B) (2 * molC B) M₁ M₂ (∫ x, (boxBump hL x) ^ 2)) := by
  intro Fr₁ W₁ Fr₂ W₂ hP₁ hP₂
  have hτ0 : 0 < τ := zero_lt_one.trans_le (hT.trans hτ.1)
  have hηr : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R₀ < ‖y‖ → h y = 0) →
      ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h) h x = 0 ∧
        molV T (expW h) h x = 0 ∧ ∀ m, molG T (expW h) h m x = 0) := fun hh hB hR => by
    filter_upwards [molCoef_far T hh hB hR] with x hx
    by_cases hxR : ‖x‖ ≤ R₀ + 1
    · exact Or.inl (by rw [hone x hxR]; norm_num)
    · exact Or.inr (hx (not_le.1 hxR))
  have hadd₁ : molVg T h₁ + (molV T (expW h₁) h₁ - molVg T h₁) = molV T (expW h₁) h₁ :=
    add_sub_cancel _ _
  have hadd₂ : molVg T h₂ + (molV T (expW h₂) h₂ - molVg T h₂) = molV T (expW h₂) h₂ :=
    add_sub_cancel _ _
  obtain ⟨hW₁, hW₂⟩ := inverses_of_tailPackage hτ0 P _ _ _ _ _ _ _ _ hP₁ hP₂
  rw [hadd₁] at hW₁
  rw [hadd₂] at hW₂
  obtain ⟨-, -, -, -, -, -, -, hWn₁, -⟩ := hP₁
  obtain ⟨-, -, -, -, -, -, -, hWn₂, -⟩ := hP₂
  exact trSummable_trNormW_compDefect_le hτ0 P hR6 he3 h13 h23 hL hc_min hδ0 hδ
    (aesm_expW hh₁) (aesm_expW hh₂) (abs_expW_le_exp hB₁) (abs_expW_le_exp hB₂)
    (contDiff_molChi T (hh₁.locallyIntegrable (by norm_num)))
    (contDiff_molChi T (hh₂.locallyIntegrable (by norm_num)))
    (fun x => (molChi_pos T h₁ x).ne') (fun x => (molChi_pos T h₂ x).ne') hN₁ hN₂
    (vanishesBoxBdryR_molChi T hR₁ hR₂ hL hLR) (hout_molChi T hR₁ hR₂ hLR)
    _ _ _ _ _ _ (molCoef_ae' T hh₁ hB₁ hR₁) (molCoef_ae' T hh₂ hB₂ hR₂)
    (hηr hh₁ hB₁ hR₁) (hηr hh₂ hB₂ hR₂) hW₁ hW₂ hWn₁ hWn₂ hM₁ hM₂

end Mollified

end MathlibExt.Analysis.Scattering.W12StabFrameData3D
