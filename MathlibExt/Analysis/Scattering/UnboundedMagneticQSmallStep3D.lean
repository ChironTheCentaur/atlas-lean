/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D

/-!
# Unbounded magnetic stability, q step, rung Q6c: Step 0 with a small `A`-part

`habA_pair_small`: for `N ≥ 1`, `|∫ H (∂_e u) w̄|` is at most
`(C N^{-(s₂−s)} D_{s₂}(H)^{1/3} + √6 |B(0,2N)|^½ ‖𝓕H‖₂) X(u)^½ X(w)^½`
(high part by Lemma U1 on `H − H_{≤N}`, low part by Bernstein). With the q-part bound this
gives `HabStepZeroSmall` (`habStepZeroSmall_small`) with a constant that is small when
`N` is large and then `‖𝓕H‖₂` is small.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform Real
open scoped ENNReal SchwartzMap ComplexConjugate LineDeriv

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQSmallStep3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

theorem integrable_mul_grad_conj {f : R3 → ℂ} (hf : Integrable f) (e : R3) (u w : 𝓢(R3, ℂ)) :
    Integrable fun x => f x * (∂_{e} u) x * conj (w x) :=
  (integrable_coeff_mul₂ hf (∂_{e} u) (schwartzConj w)).congr
    (Filter.Eventually.of_forall fun x => by simp only [schwartzConj_apply]; ring)

/-- The low-part constant: `√6 |B(0,2N)|^½ ‖𝓕H‖₂`. -/
def lowC (N : ℝ) (H : R3 → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal 6 ^ (1 / 2 : ℝ) *
    (volume (Metric.closedBall (0 : R3) (2 * N)) ^ (1 / 2 : ℝ) *
      (∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ))

/-- **The `A·∇` pairing, small form**: high part by Lemma U1 on `H − H_{≤N}`, low part by
Bernstein. -/
theorem habA_pair_small {a s s₂ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hss : s ≤ s₂) (hs₂ : s₂ ≤ 1) {e : R3}
    (he : ‖e‖ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 1 ≤ N →
      ∀ {H : R3 → ℂ}, Integrable H → Measurable H → slobD s₂ H ≠ ⊤ → ∀ (u w : 𝓢(R3, ℂ)),
      ‖∫ x, H x * (∂_{e} u) x * conj (w x)‖ₑ ≤
        (C * ENNReal.ofReal (N ^ (-(s₂ - s))) * slobD s₂ H ^ (1 / 3 : ℝ) + lowC N H) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := habU1_grad_high ha14 ha3 h1 h2 hss hs₂ e
  refine ⟨C, hC, ?_⟩
  intro τ hτ F N hN H hH hHm hD u w
  have hN0 : 0 < N := by linarith
  have hL := integrable_lpLow hN0 hH
  have I1 : Integrable fun x => (H x - lpLow N H x) * (∂_{e} u) x * conj (w x) :=
    integrable_mul_grad_conj (hH.sub hL) e u w
  have I2 := integrable_mul_grad_conj hL e u w
  have hsplit : ∫ x, H x * (∂_{e} u) x * conj (w x) =
      (∫ x, (H x - lpLow N H x) * (∂_{e} u) x * conj (w x)) +
        ∫ x, lpLow N H x * (∂_{e} u) x * conj (w x) := by
    rw [← integral_add I1 I2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
  rw [hsplit, add_mul]
  refine (eNorm_add_le _ _).trans (add_le_add (hU hτ F hN hH hHm hD u w) ?_)
  exact enorm_grad_pair_lpLow_le (by linarith) F he hN0 hH u w

/-- The A-difference `Hⱼ = A₁ⱼ − A₂ⱼ` as a complex function. -/
def aDiff (P₁ P₂ : MagPot) (j : Fin 3) : R3 → ℂ := fun x => (P₁.A j x : ℂ) - P₂.A j x

/-- **Q6c: Step 0 with a small A-part.** There are constants `C j < ∞` such that, for every
`τ ≥ 8`, frame `F`, cut `N ≥ 1`, and potentials whose A-differences `Hⱼ` are measurable with
`D_{s₂}(Hⱼ) < ∞`, the q-part bound `CQ` gives
`HabStepZeroSmall τ F P₁ P₂ ((2 ∑ⱼ (C j N^{-(s₂−s)} D_{s₂}(Hⱼ)^{1/3} + lowC N Hⱼ) + CQ)²)`,
`lowC N H = √6 |B(0,2N)|^½ ‖𝓕H‖₂`. -/
theorem habStepZeroSmall_small {a s s₂ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hss : s ≤ s₂) (hs₂ : s₂ ≤ 1) :
    ∃ C : Fin 3 → ℝ≥0∞, (∀ j, C j ≠ ⊤) ∧ ∀ {P₁ P₂ : MagPot}, MagIntCoeff P₁ → MagIntCoeff P₂ →
      (∀ j, Measurable (aDiff P₁ P₂ j)) → (∀ j, slobD s₂ (aDiff P₁ P₂ j) ≠ ⊤) →
      ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 1 ≤ N → ∀ (CQ : ℝ≥0∞),
      (∀ u v : 𝓢(R3, ℂ),
        ‖u2Pair (stepZeroD0 P₁ P₂) (fun j x => P₁.g j x - P₂.g j x) u v‖ₑ ≤
          CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))) →
      HabStepZeroSmall τ F P₁ P₂
        ((2 * ∑ j, (C j * ENNReal.ofReal (N ^ (-(s₂ - s))) *
            slobD s₂ (aDiff P₁ P₂ j) ^ (1 / 3 : ℝ) + lowC N (aDiff P₁ P₂ j)) + CQ) ^ 2) := by
  have he : ∀ j : Fin 3, ‖unitE j‖ ≤ 1 := fun j => by simp [unitE]
  choose C hC hU using fun j : Fin 3 => habA_pair_small ha14 ha3 h1 h2 hss hs₂ (he j)
  refine ⟨C, hC, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hm hD τ hτ F N hN CQ hQ
  refine habStepZeroSmall_of_U1_U2 hP₁ hP₂ _ CQ (fun G _ j u w => ?_) hQ
  exact hU j hτ G hN ((hP₁.A j).sub (hP₂.A j)) (hm j) (hD j) u w

end MathlibExt.Analysis.Scattering.UnboundedMagneticQSmallStep3D
