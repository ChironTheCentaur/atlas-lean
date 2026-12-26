/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D

/-!
# The per-frame `q̂` bound with the canonical phase remainder (Theorem A, row q3)

`w = a₁a₂ e̅_k − 1`, `∂ⱼw = (∂ⱼa₁ a₂ + a₁ ∂ⱼa₂) e̅_k + 2πi kⱼ (1 + w)` satisfy the hypotheses of
`enorm_qHat_le_frame` everywhere (`|e_k| = 1`), so the bound holds for any amplitudes
(`enorm_qHat_le_frame_w`). On `B₁` with `a₁a₂ = e^{-iΦ} e_k` this `w` is `e^{-iΦ} − 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ}

/-- The canonical phase remainder `w = a₁a₂ e̅_k − 1`. -/
def qW (a₁ a₂ : 𝓢(R3, ℂ)) (k : R3) (x : R3) : ℂ := a₁ x * a₂ x * conj (planeW k x) - 1

/-- Its derivative `(∂ⱼa₁ a₂ + a₁ ∂ⱼa₂) e̅_k + 2πi kⱼ (1 + w)`. -/
def qDW (a₁ a₂ : 𝓢(R3, ℂ)) (k : R3) (j : Fin 3) (x : R3) : ℂ :=
  (sGrad a₁ j x * a₂ x + a₁ x * sGrad a₂ j x) * conj (planeW k x) +
    2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (1 + qW a₁ a₂ k x)

theorem planeW_mul_conj (k x : R3) : planeW k x * conj (planeW k x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_planeW]; simp

theorem continuous_qW (a₁ a₂ : 𝓢(R3, ℂ)) (k : R3) : Continuous (qW a₁ a₂ k) :=
  show Continuous (fun x => a₁ x * a₂ x * conj (planeW k x) - 1) from ((a₁.continuous.mul a₂.continuous).mul
    (Complex.continuous_conj.comp (continuous_planeW k))).sub continuous_const

/-- **The per-frame bound for `q̂(k)`, canonical `w`.** -/
theorem enorm_qHat_le_frame_w {ε₀ s t M δ : ℝ} (hc₁ : HabMagClass ε₀ s t M P₁)
    (hc₂ : HabMagClass ε₀ s t M P₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    (hδ : MagDataErrLe P₁ P₂ δ) (hτ : 1 ≤ τ) (U : Rot)
    {Φ₁ : HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ (rotHabFrame U) Φ₁ DΦ₁) (hR₂ : HabRealise6 τ (rotHabFrame U).neg Φ₂ DΦ₂)
    {B : HabXDotSp τ (rotHabFrame U) →L[ℂ] HabXDotSp τ (rotHabFrame U).neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ (rotHabFrame U) u) (habEmbedDot τ (rotHabFrame U).neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ (rotHabFrame U)) (ψ₂ : HabXDotSp τ (rotHabFrame U).neg)
    (hu₁ : IsMagSolB P₁ (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
      (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)))
    (hu₂ : IsMagSolB P₂.negA (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
      (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)))
    (k : R3)
    (hDw : ∀ j, AEStronglyMeasurable (qDW a₁ a₂ k j) μB)
    (hwf : eLpNorm (qW a₁ a₂ k) (3 / 2) μB ≠ ⊤)
    (hDwf : ∀ j, eLpNorm (qDW a₁ a₂ k j) (3 / 2) μB ≠ ⊤) :
    ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm (qW a₁ a₂ k) (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (qDW a₁ a₂ k j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (qW a₁ a₂ k) (3 / 2) μB))) +
      ENNReal.ofReal (δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
            (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
          h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
            (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) +
        2 * τ * ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ +
        ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
        ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
          ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖)) := by
  refine enorm_qHat_le_frame hc₁ hc₂ hP₁ hP₂ hR hA₁ hA₂ hg0₁ hg₁ hg0₂ hg₂ hδ hτ U hR₁ hR₂ hB
    a₁ a₂ ψ₁ ψ₂ hu₁ hu₂ k (fun x => ?_) (fun j x => ?_)
    (continuous_qW a₁ a₂ k).aestronglyMeasurable hDw hwf hDwf
  · have h := planeW_mul_conj k x
    simp only [qW]
    linear_combination (-(a₁ x * a₂ x)) * h
  · have h := planeW_mul_conj k x
    simp only [qDW]
    linear_combination (-(sGrad a₁ j x * a₂ x + a₁ x * sGrad a₂ j x)) * h

end MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
