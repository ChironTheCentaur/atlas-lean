/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D

/-!
# The q-remainder of the q step (Theorem A, row q3, piece Q3E)

The `q`-part of the Step 0 integrand is the whole Step 0 integrand of the pair with the magnetic
potentials switched off: `qOnly P = ⟨0, g₀, g⟩` and `s(qOnly P₁, qOnly P₂) = qPart P₁ P₂`
(`stepZeroIntegrand_qOnly`). So the Step 0 machinery applies verbatim:

* `exists_qPartBilin_dot`: a q-only small bound `|∫ qPart(u, v)| ≤ C_Q X(u)^{1/2} X(v)^{1/2}` gives a
  bounded `B_q` on `Ẋ^{1/2}_ζ × Ẋ^{1/2}_{−ζ}` with `‖B_q‖ ≤ C C_Q` extending `∫ qPart`;
* `norm_integral_qPart_cgoF_sub_le`: for `fᵢ = aᵢ + Φᵢψᵢ`,
  `|∫_B qPart(f₁, f₂) − ∫_B qPart(a₁, a₂)| ≤ ‖B_q‖(√((1+4τ)M(a₁))‖ψ₂‖ + ‖ψ₁‖√((1+4τ)M(a₂)) + ‖ψ₁‖‖ψ₂‖)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D

/-- The potential with its magnetic part switched off. -/
def qOnly (P : MagPot) : MagPot := ⟨fun _ _ => 0, P.g0, P.g⟩

theorem stepZeroIntegrand_qOnly (P₁ P₂ : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    (v : R3 → ℂ) (H : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand (qOnly P₁) (qOnly P₂) u G v H x = qPart P₁ P₂ u G v H x := by
  simp only [stepZeroIntegrand, qPart, qOnly, Complex.ofReal_zero, sub_self, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

theorem integral_stepZero_qOnly (P₁ P₂ : MagPot) (μ : Measure R3) (u : R3 → ℂ)
    (G : Fin 3 → R3 → ℂ) (v : R3 → ℂ) (H : Fin 3 → R3 → ℂ) :
    ∫ x, stepZeroIntegrand (qOnly P₁) (qOnly P₂) u G v H x ∂μ = ∫ x, qPart P₁ P₂ u G v H x ∂μ :=
  integral_congr_ae (Eventually.of_forall fun x => stepZeroIntegrand_qOnly P₁ P₂ u G v H x)

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ} {F : HabFrame}

theorem magIntCoeff_qOnly (h : MagIntCoeff P₁) : MagIntCoeff (qOnly P₁) where
  A := fun _ => by simp [qOnly]
  A2 := fun _ => by simp [qOnly]
  g0 := h.g0
  g := h.g

theorem magCoeff_qOnly (h : MagCoeff P₁ R₀) : MagCoeff (qOnly P₁) R₀ where
  A3 := fun _ => by simpa [qOnly] using (MemLp.zero : MemLp (0 : R3 → ℂ) 3 volume)
  g3 := h.g3
  g0 := h.g0
  A0 := fun _ _ _ => rfl
  g00 := h.g00
  gj0 := h.gj0

/-- **Q3E-1.** A q-only small bound gives the bounded q-form `B_q`, `‖B_q‖ ≤ C C_Q`. -/
theorem exists_qPartBilin_dot (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) {R : ℝ}
    (hg0₁ : ∀ x, R < ‖x‖ → P₁.g0 x = 0) (hg₁ : ∀ j, ∀ x, R < ‖x‖ → P₁.g j x = 0)
    (hg0₂ : ∀ x, R < ‖x‖ → P₂.g0 x = 0) (hg₂ : ∀ j, ∀ x, R < ‖x‖ → P₂.g j x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, 1 ≤ τ → ∀ (F : HabFrame) (CQ : ℝ), 0 ≤ CQ →
      (∀ u v : 𝓢(R3, ℂ), ‖∫ x, qPart P₁ P₂ u (sGrad u) v (sGrad v) x‖ₑ ≤
        ENNReal.ofReal CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F.neg (1 / 2) v ^ (1 / 2 : ℝ))) →
      ∃ Bq : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖Bq‖ ≤ C * CQ ∧
        ∀ u v, Bq (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, qPart P₁ P₂ u (sGrad u) v (sGrad v) x := by
  obtain ⟨C, hC0, hC⟩ := exists_stepZeroBilin_dot (magIntCoeff_qOnly hP₁) (magIntCoeff_qOnly hP₂)
    (R := R) (fun _ _ _ => rfl) hg0₁ hg₁ (fun _ _ _ => rfl) hg0₂ hg₂
  refine ⟨C, hC0, fun τ hτ F CQ hCQ hQ => ?_⟩
  have hs : HabStepZeroSmall τ F (qOnly P₁) (qOnly P₂) (ENNReal.ofReal (CQ ^ 2)) := by
    intro u v
    rw [integral_stepZero_qOnly]
    have h := hQ u v
    have hh : ∀ X : ℝ≥0∞, (X ^ (1 / 2 : ℝ)) ^ 2 = X := fun X => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    calc ‖∫ x, qPart P₁ P₂ u (sGrad u) v (sGrad v) x‖ₑ ^ 2
        ≤ (ENNReal.ofReal CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
            habX τ F.neg (1 / 2) v ^ (1 / 2 : ℝ))) ^ 2 := by gcongr
      _ = ENNReal.ofReal (CQ ^ 2) * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v := by
        rw [mul_pow, mul_pow, hh, hh, ENNReal.ofReal_pow hCQ, mul_assoc]
  obtain ⟨B, hB, hBe⟩ := hC τ hτ F CQ hCQ hs
  exact ⟨B, hB, fun u v => (hBe u v).trans (integral_stepZero_qOnly P₁ P₂ volume _ _ _ _)⟩

variable {Φ₁ : HabXDotSp τ F → R3 → ℂ} {DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ}
  {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ} {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ}

/-- **Q3E-2.** The q-remainder of `fᵢ = aᵢ + Φᵢψᵢ`, bounded by `‖B_q‖`. -/
theorem norm_integral_qPart_cgoF_sub_le (hR₁ : HabRealise6 τ F Φ₁ DΦ₁)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    (hR : R₀ < 1) {Bq : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hBq : ∀ u v, Bq (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, qPart P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    ‖(∫ x, qPart P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂) x ∂μB) -
        ∫ x, qPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ ≤
      ‖Bq‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
  have h₁ := magCoeff_qOnly hP₁
  have h₂ := magCoeff_qOnly hP₂
  have hB : ∀ u v, Bq (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand (qOnly P₁) (qOnly P₂) u (sGrad u) v (sGrad v) x := fun u v =>
    (hBq u v).trans (integral_stepZero_qOnly P₁ P₂ volume _ _ _ _).symm
  simp only [← integral_stepZero_qOnly P₁ P₂]
  rw [integral_μB_stepZero h₁ h₂ hR, integral_μB_stepZero h₁ h₂ hR,
    (integral_stepZero_cgoF_split hR₁ hR₂ h₁ h₂ a₁ a₂ ψ₁ ψ₂).2]
  obtain ⟨e1, e2, e3⟩ := stepZero_pieces_le hR₁ hR₂ h₁ h₂ hB a₁ a₂ ψ₁ ψ₂
  have hsplit : ∀ a b c d : ℂ, a + b + c + d - a = b + c + d := fun _ _ _ _ => by ring
  rw [hsplit]
  refine (norm_add₃_le).trans ?_
  have := norm_nonneg Bq
  nlinarith [e1, e2, e3]

/-- **Q3d, magnetic remainder.** `magPart = s − qPart`, so its remainder is the Step 0 remainder
(bounded by `‖B‖`) minus the q-remainder (bounded by `‖B_q‖`). -/
theorem norm_integral_magPart_cgoF_sub_le (hR₁ : HabRealise6 τ F Φ₁ DΦ₁)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    (hR : R₀ < 1) {B Bq : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (hBq : ∀ u v, Bq (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, qPart P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    ‖(∫ x, magPart P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂) x ∂μB) -
        ∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ ≤
      (‖B‖ + ‖Bq‖) * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
  have h₁ := magCoeff_qOnly hP₁
  have h₂ := magCoeff_qOnly hP₂
  have hmq : ∀ (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (v : R3 → ℂ) (H : Fin 3 → R3 → ℂ),
      Integrable (stepZeroIntegrand P₁ P₂ u G v H) →
      Integrable (stepZeroIntegrand (qOnly P₁) (qOnly P₂) u G v H) →
      ∫ x, magPart P₁ P₂ u G v H x ∂μB =
        (∫ x, stepZeroIntegrand P₁ P₂ u G v H x ∂μB) - ∫ x, qPart P₁ P₂ u G v H x ∂μB := by
    intro u G v H hs hq
    have hq' : Integrable (qPart P₁ P₂ u G v H) :=
      hq.congr (Eventually.of_forall fun x => stepZeroIntegrand_qOnly P₁ P₂ u G v H x)
    rw [← integral_sub hs.integrableOn hq'.integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [stepZeroIntegrand_eq_mag_add_q]; ring
  rw [hmq _ _ _ _ (integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂).1
      (integral_stepZero_cgoF_split hR₁ hR₂ h₁ h₂ a₁ a₂ ψ₁ ψ₂).1,
    hmq _ _ _ _ (integrable_stepZeroIntegrand hP₁.magIntCoeff hP₂.magIntCoeff a₁ a₂)
      (integrable_stepZeroIntegrand h₁.magIntCoeff h₂.magIntCoeff a₁ a₂)]
  have eq := norm_integral_qPart_cgoF_sub_le hR₁ hR₂ hP₁ hP₂ hR hBq a₁ a₂ ψ₁ ψ₂
  have es : ‖(∫ x, stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁) (cgoF Φ₂ a₂ ψ₂)
        (cgoDF DΦ₂ a₂ ψ₂) x ∂μB) - ∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ ≤
      ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) := by
    rw [integral_μB_stepZero hP₁ hP₂ hR, integral_μB_stepZero hP₁ hP₂ hR,
      (integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂).2]
    obtain ⟨e1, e2, e3⟩ := stepZero_pieces_le hR₁ hR₂ hP₁ hP₂ hB a₁ a₂ ψ₁ ψ₂
    have hsplit : ∀ a b c d : ℂ, a + b + c + d - a = b + c + d := fun _ _ _ _ => by ring
    rw [hsplit]
    refine (norm_add₃_le).trans ?_
    have := norm_nonneg B
    nlinarith [e1, e2, e3]
  have hsub : ∀ a b c d : ℂ, a - c - (b - d) = (a - b) - (c - d) := fun _ _ _ _ => by ring
  rw [hsub]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add es eq

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
