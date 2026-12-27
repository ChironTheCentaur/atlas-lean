/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

/-!
# The Step 0 form on `Ẋ^{1/2}_ζ × Ẋ^{1/2}_{−ζ}` (Theorem A, MS6c-2a, step 1)

The `w`–`w` part of Haberman's terms II-IV (H:l.1170-1197) is the Step 0 form
`s(u, v) = ∫ stepZeroIntegrand P₁ P₂ u ∇u v ∇v` on the CGO remainders. Plain Hölder loses a
power of `τ` (`A² ∈ L^{3/2}` forces `L⁶`), so, as for MS5's `HabMagBilinSmall`, the per-frame
bound is a NAMED input in Haberman's multiplier class, `HabStepZeroSmall`
(`|s(u,v)|² ≤ ε X^{1/2}_ζ X^{1/2}_{−ζ}` on Schwartz pairs). Here: `s` is bilinear and local, and
the named bound gives the extension `B : Ẋ^{1/2}_ζ × Ẋ^{1/2}_{−ζ} → ℂ`, `‖B‖ ≤ C ε`
(`exists_stepZeroBilin_dot`), as `exists_magBilin_dot`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D

open MeasureTheory Filter LineDeriv
open scoped SchwartzMap ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

variable {P₁ P₂ : MagPot}

theorem integrable_stepZeroIntegrand (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂)
    (u v : 𝓢(R3, ℂ)) :
    Integrable (stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v)) := by
  unfold stepZeroIntegrand
  have hH : ∀ j, Integrable fun x => Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) := fun j =>
    ((hP₁.A j).sub (hP₂.A j)).const_mul Complex.I
  have hA2 : ∀ j, Integrable fun x => (P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2 := fun j =>
    (hP₁.A2 j).sub (hP₂.A2 j)
  have hg : ∀ j, Integrable fun x => P₁.g j x - P₂.g j x := fun j => (hP₁.g j).sub (hP₂.g j)
  refine (((integrable_finsetSum _ fun j _ => ?_).add (integrable_finsetSum _ fun j _ => ?_)).add
    ?_).sub (integrable_finsetSum _ fun j _ => ?_)
  · exact ((integrable_coeff_mul₂ (hH j) u (∂_{unitE j} v)).sub
      (integrable_coeff_mul₂ (hH j) v (∂_{unitE j} u))).congr
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply, sGrad]; ring)
  · exact (integrable_coeff_mul₂ (hA2 j) u v).congr
      (Eventually.of_forall fun x => by dsimp only; ring)
  · exact (integrable_coeff_mul₂ (hP₁.g0.sub hP₂.g0) u v).congr
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  · exact ((integrable_coeff_mul₂ (hg j) (∂_{unitE j} u) v).add
      (integrable_coeff_mul₂ (hg j) u (∂_{unitE j} v))).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply, sGrad]; ring)

/-- The Step 0 form on Schwartz space. -/
def stepZeroBilin (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) :
    𝓢(R3, ℂ) →ₗ[ℂ] 𝓢(R3, ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v => ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (fun u u' v => by
      rw [← integral_add (integrable_stepZeroIntegrand hP₁ hP₂ u v)
        (integrable_stepZeroIntegrand hP₁ hP₂ u' v)]
      congr 1; funext x
      simp only [stepZeroIntegrand, sGrad, lineDerivOp_add, add_apply, Fin.sum_univ_three]
      ring)
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x
      simp only [stepZeroIntegrand, sGrad, lineDerivOp_smul, smul_apply, smul_eq_mul,
        Fin.sum_univ_three]
      ring)
    (fun u v v' => by
      rw [← integral_add (integrable_stepZeroIntegrand hP₁ hP₂ u v)
        (integrable_stepZeroIntegrand hP₁ hP₂ u v')]
      congr 1; funext x
      simp only [stepZeroIntegrand, sGrad, lineDerivOp_add, add_apply, Fin.sum_univ_three]
      ring)
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x
      simp only [stepZeroIntegrand, sGrad, lineDerivOp_smul, smul_apply, smul_eq_mul,
        Fin.sum_univ_three]
      ring)

theorem stepZeroBilin_apply (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) (u v : 𝓢(R3, ℂ)) :
    stepZeroBilin hP₁ hP₂ u v = ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x := rfl

/-- **Localization.** If both coefficient sets vanish off an open `U` on which `φ = 1`, then
`s(u, v) = s(φu, φv)`. -/
theorem stepZeroBilin_local (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂)
    {φ : 𝓢(R3, ℂ)} {U : Set R3} (hU : IsOpen U) (hφ : ∀ x ∈ U, φ x = 1)
    (hA₁ : ∀ j, ∀ x ∉ U, P₁.A j x = 0) (hg0₁ : ∀ x ∉ U, P₁.g0 x = 0)
    (hg₁ : ∀ j, ∀ x ∉ U, P₁.g j x = 0)
    (hA₂ : ∀ j, ∀ x ∉ U, P₂.A j x = 0) (hg0₂ : ∀ x ∉ U, P₂.g0 x = 0)
    (hg₂ : ∀ j, ∀ x ∉ U, P₂.g j x = 0) (u v : 𝓢(R3, ℂ)) :
    stepZeroBilin hP₁ hP₂ u v = stepZeroBilin hP₁ hP₂ (schwartzMul φ u) (schwartzMul φ v) := by
  rw [stepZeroBilin_apply, stepZeroBilin_apply]
  congr 1; funext x
  by_cases hx : x ∈ U
  · have hev : ∀ w : 𝓢(R3, ℂ), (w : R3 → ℂ) =ᶠ[nhds x] schwartzMul φ w :=
      fun w => eventually_of_mem (hU.mem_nhds hx) fun y hy => by
        rw [schwartzMul_apply, hφ y hy, one_mul]
    have hd : ∀ (w : 𝓢(R3, ℂ)) j, (∂_{unitE j} w : 𝓢(R3, ℂ)) x =
        (∂_{unitE j} (schwartzMul φ w) : 𝓢(R3, ℂ)) x := fun w j => by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        (hev w).fderiv_eq]
    have hv : ∀ w : 𝓢(R3, ℂ), w x = schwartzMul φ w x := fun w => (hev w).eq_of_nhds
    simp only [stepZeroIntegrand, sGrad, ← hd, ← hv]
  · simp only [stepZeroIntegrand, hA₁ _ x hx, hg0₁ x hx, hg₁ _ x hx, hA₂ _ x hx, hg0₂ x hx,
      hg₂ _ x hx, Complex.ofReal_zero, mul_zero, zero_mul, zero_pow two_ne_zero,
      Finset.sum_const_zero, add_zero, sub_self]

/-- **The per-frame named input for terms II-IV** (Haberman's multiplier class):
`|s(u, v)|² ≤ ε ‖u‖²_{X^{1/2}_ζ} ‖v‖²_{X^{1/2}_{−ζ}}` on Schwartz functions, at the frame `F`. -/
def HabStepZeroSmall (τ : ℝ) (F : HabFrame) (P₁ P₂ : MagPot) (ε : ℝ≥0∞) : Prop :=
  ∀ u v : 𝓢(R3, ℂ), ‖∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x‖ₑ ^ 2 ≤
    ε * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v

/-- **MS6c-2a, step 1.** For coefficients vanishing off a fixed ball there is `C` such that the
named bound `HabStepZeroSmall τ F P₁ P₂ ε²` gives `B : Ẋ^{1/2}_ζ × Ẋ^{1/2}_{−ζ} → ℂ`, `‖B‖ ≤ C ε`,
extending `s`. -/
theorem exists_stepZeroBilin_dot (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) {R : ℝ}
    (hA₁ : ∀ j, ∀ x, R < ‖x‖ → P₁.A j x = 0) (hg0₁ : ∀ x, R < ‖x‖ → P₁.g0 x = 0)
    (hg₁ : ∀ j, ∀ x, R < ‖x‖ → P₁.g j x = 0)
    (hA₂ : ∀ j, ∀ x, R < ‖x‖ → P₂.A j x = 0) (hg0₂ : ∀ x, R < ‖x‖ → P₂.g0 x = 0)
    (hg₂ : ∀ j, ∀ x, R < ‖x‖ → P₂.g j x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabStepZeroSmall τ F P₁ P₂ (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball R
  set U : Set R3 := Metric.ball (0 : R3) (max R 0 + 1)
  have hout : ∀ x ∉ U, R < ‖x‖ := fun x hx => by
    simp only [U, Metric.mem_ball, dist_zero_right, not_lt] at hx
    linarith [le_max_left R 0]
  obtain ⟨C, hC0, hC⟩ := exists_habBilin_dot_of_local φ
  refine ⟨C, hC0, fun τ hτ F ε hε hs => ?_⟩
  exact hC τ hτ F (stepZeroBilin hP₁ hP₂)
    (stepZeroBilin_local hP₁ hP₂ Metric.isOpen_ball hφ (fun j x hx => hA₁ j x (hout x hx))
      (fun x hx => hg0₁ x (hout x hx)) (fun j x hx => hg₁ j x (hout x hx))
      (fun j x hx => hA₂ j x (hout x hx)) (fun x hx => hg0₂ x (hout x hx))
      (fun j x hx => hg₂ j x (hout x hx))) ε hε hs

end MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
