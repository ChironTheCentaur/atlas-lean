/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D

/-!
# The per-frame bound for `q̂` (Theorem A, row q3)

For CGOs `uᵢ = e^{±ζ·x}fᵢ`, `fᵢ = aᵢ + Φᵢψᵢ`, with amplitude product `a₁a₂ = e_k(1 + w)`:
`∫_B qPart(a₁,a₂) = ∫_B s(u₁,u₂) + 2iτ ∫_B (U(e₁+ie₂)·H) f₁f₂ − (∫_B s(f) − ∫_B s(a)) − ∫_B magPart(a₁,a₂)`
(`habQ_identity` with `s = magPart + qPart`), so
`|q̂(k)| ≤ Hölder(w) + δ‖u₁‖_{H¹}‖u₂‖_{H¹} + 2τ|J(f)| + |∫_B magPart(a)| + ‖B‖ R(a, ψ)`
(`enorm_qHat_le_frame`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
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

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ}

/-- `magPart = s − qPart` is integrable when `s` and `s(qOnly)` are. -/
theorem integrable_magPart_of {μ : Measure R3} {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} {v : R3 → ℂ}
    {H : Fin 3 → R3 → ℂ} (hs : Integrable (stepZeroIntegrand P₁ P₂ u G v H) μ)
    (hq : Integrable (stepZeroIntegrand (qOnly P₁) (qOnly P₂) u G v H) μ) :
    Integrable (qPart P₁ P₂ u G v H) μ ∧ Integrable (magPart P₁ P₂ u G v H) μ := by
  have hq' : Integrable (qPart P₁ P₂ u G v H) μ :=
    hq.congr (Eventually.of_forall fun x => stepZeroIntegrand_qOnly P₁ P₂ u G v H x)
  refine ⟨hq', (hs.sub hq').congr (Eventually.of_forall fun x => ?_)⟩
  simp only [Pi.sub_apply, stepZeroIntegrand_eq_mag_add_q]; ring

theorem integral_s_eq {μ : Measure R3} {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} {v : R3 → ℂ}
    {H : Fin 3 → R3 → ℂ} (hq : Integrable (qPart P₁ P₂ u G v H) μ)
    (hm : Integrable (magPart P₁ P₂ u G v H) μ) :
    ∫ x, stepZeroIntegrand P₁ P₂ u G v H x ∂μ =
      (∫ x, magPart P₁ P₂ u G v H x ∂μ) + ∫ x, qPart P₁ P₂ u G v H x ∂μ := by
  rw [← integral_add hm hq]
  exact integral_congr_ae (Eventually.of_forall fun x => stepZeroIntegrand_eq_mag_add_q _ _ _ _ _ _ x)

/-- **The per-frame bound for `q̂(k)`.** -/
theorem enorm_qHat_le_frame {ε₀ s t M δ : ℝ} (hc₁ : HabMagClass ε₀ s t M P₁)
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
    (k : R3) {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (hf : ∀ x, a₁ x * a₂ x = planeW k x * (1 + w x))
    (hD : ∀ j x, sGrad a₁ j x * a₂ x + a₁ x * sGrad a₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (1 + w x)))
    (hw : AEStronglyMeasurable w μB) (hDw : ∀ j, AEStronglyMeasurable (Dw j) μB)
    (hwf : eLpNorm w (3 / 2) μB ≠ ⊤) (hDwf : ∀ j, eLpNorm (Dw j) (3 / 2) μB ≠ ⊤) :
    ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm w (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (Dw j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm w (3 / 2) μB))) +
      ENNReal.ofReal (δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
            (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
          h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
            (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) +
        2 * τ * ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ +
        ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
        ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
          ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖)) := by
  have hτ0 : 0 < τ := by linarith
  have h₁ := magCoeff_qOnly hP₁
  have h₂ := magCoeff_qOnly hP₂
  set f₁ := cgoF Φ₁ a₁ ψ₁
  set f₂ := cgoF Φ₂ a₂ ψ₂
  set Df₁ := cgoDF DΦ₁ a₁ ψ₁
  set Df₂ := cgoDF DΦ₂ a₂ ψ₂
  -- the amplitude pieces
  obtain ⟨hqa, hma⟩ := integrable_magPart_of (μ := μB)
    (integrable_stepZeroIntegrand hP₁.magIntCoeff hP₂.magIntCoeff a₁ a₂).integrableOn
    (integrable_stepZeroIntegrand h₁.magIntCoeff h₂.magIntCoeff a₁ a₂).integrableOn
  -- the full pieces
  have hsplit := integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂
  obtain ⟨hqf, hmf⟩ := integrable_magPart_of (μ := μB) hsplit.1.integrableOn
    (integral_stepZero_cgoF_split hR₁ hR₂ h₁ h₂ a₁ a₂ ψ₁ ψ₂).1.integrableOn
  have hg3 : MemLp (jDot U (potDiff P₁ P₂)) 3 μB := (memLp_jDot hP₁ hP₂ U le_rfl).restrict _
  have ha₁6 : MemLp (⇑a₁) 6 μB := (a₁.memLp 6 volume).restrict _
  have hw₁ := memLp_Phi_μB hR₁ ψ₁
  have hw₂ := memLp_Phi_μB hR₂ ψ₂
  have hf₁6 : MemLp f₁ 6 μB := ha₁6.add hw₁.2
  have hf₂2 : MemLp f₂ 2 μB := (((a₂.memLp 2 volume).restrict _).add hw₂.1)
  have hm : Integrable (fun x => jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)) μB :=
    (integrable_mul3 hg3 hf₁6 hf₂2).congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hQ := habQ_identity P₁ P₂ τ U hm hmf hqf
  -- s(f) − s(a)
  have es : ‖(∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) -
      ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ ≤
      ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
    rw [integral_μB_stepZero hP₁ hP₂ hR, integral_μB_stepZero hP₁ hP₂ hR, hsplit.2]
    obtain ⟨e1, e2, e3⟩ := stepZero_pieces_le hR₁ hR₂ hP₁ hP₂ hB a₁ a₂ ψ₁ ψ₂
    have hs4 : ∀ a b c d : ℂ, a + b + c + d - a = b + c + d := fun _ _ _ _ => by ring
    rw [hs4]
    refine (norm_add₃_le).trans ?_
    have := norm_nonneg B
    nlinarith [e1, e2, e3]
  have hX := norm_stepZero_le hA₁ hA₂ hg0₁ hg₁ hg0₂ hg₂ hδ hu₁ hu₂
  -- the identity for ∫_B qPart(a)
  set Ia := ∫ x, qPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Ma := ∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Sa := ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB
  set Sf := ∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB
  set SC := ∫ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
    (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x ∂μB
  set J := ∫ x, jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x) ∂μB
  have eSa : Sa = Ma + Ia := integral_s_eq hqa hma
  have eSf : Sf = (∫ x, magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) +
      ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB := integral_s_eq hqf hmf
  have eIa : Ia = SC + 2 * Complex.I * τ * J - (Sf - Sa) - Ma := by
    rw [eSf, hQ, eSa]; ring
  have hIa : ‖Ia‖ ≤ δ * h1NormB (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁) *
        h1NormB (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) + 2 * τ * ‖J‖ + ‖Ma‖ +
      ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
    have hn : ‖2 * Complex.I * (τ : ℂ) * J‖ = 2 * τ * ‖J‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ0]; ring
    rw [eIa]
    have t1 := norm_sub_le (SC + 2 * Complex.I * τ * J - (Sf - Sa)) Ma
    have t2 := norm_sub_le (SC + 2 * Complex.I * τ * J) (Sf - Sa)
    have t3 := norm_add_le SC (2 * Complex.I * τ * J)
    linarith [hX, es, hn]
  -- the phase step
  have hph := enorm_integral_qPart_sub_qHat_le hc₁ hc₂ k (f₁ := ⇑a₁) (f₂ := ⇑a₂)
    (Df₁ := sGrad a₁) (Df₂ := sGrad a₂) hf hD hw hDw hwf hDwf
  have htri : ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      ‖Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ + ‖Ia‖ₑ := by
    have e : qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k =
        Ia - (Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k) := by ring
    calc ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ
        = ‖Ia - (Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k)‖ₑ := by rw [← e]
      _ ≤ ‖Ia‖ₑ + ‖Ia - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ := enorm_sub_le
      _ = _ := add_comm _ _
  refine htri.trans (add_le_add hph ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hIa

end MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D
