/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import MathlibExt.Analysis.Scattering.HabermanAvgQ3D

/-!
# `HabStepZeroSmall` is a theorem (Theorem A, MS6c-2a, step 1c)

Lemma U1(i)'s `habU1_grad_slobNorm` (MS2) and Lemma U2's `habU2a_avg` (MS4) discharge the two
hypotheses of `habStepZeroSmall_of_U1_U2` at every frame `F`, with the frame-dependent constant
`τ⁻¹ ∑ⱼ zDer(F)` of U2 for the difference datum. So `HabStepZeroSmall` is no input of Theorem A:
on the good frames (where that `zDer` term is bounded, a Markov bad set from U2's sphere bound) its
constant is `O(1)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D

open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D

/-- **MS6c-2a, step 1c.** For `1/4 < a < 1/3`, `1 − 2a < s`, `1/3 < s ≤ 1` (U1) and `0 < t < 1`
(U2) there are finite `CA`, `CQ` such that at every `τ ≥ 8` (with U2's level/`K` conditions),
every frame `F` and all potentials whose difference `H = A₁ − A₂` and difference datum have
finite `W^{s,3}`/`W^{t,·}` norms, `HabStepZeroSmall τ F P₁ P₂ ε` holds with
`ε = (2 CA ∑ⱼ ‖Hⱼ‖ + CQ τ^{−c}(‖d₀‖ + ∑ⱼ ‖dⱼ‖) + τ⁻¹ ∑ⱼ zDer(dⱼ, F))²`. -/
theorem habStepZeroSmall_of_lemmas {a s t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ CA : ℝ≥0∞, CA ≠ ⊤ ∧ ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ},
      1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P₁ P₂ : MagPot}, MagIntCoeff P₁ → MagIntCoeff P₂ →
      (∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≠ ⊤) →
      slobNorm t (stepZeroD0 P₁ P₂) ≠ ⊤ →
      (∀ j, slobNorm t (fun x => P₁.g j x - P₂.g j x) ≠ ⊤) → ∀ F : HabFrame,
      HabStepZeroSmall τ F P₁ P₂
        ((2 * ∑ j, CA * slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) +
          (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) *
            (slobNorm t (stepZeroD0 P₁ P₂) + ∑ j, slobNorm t (fun x => P₁.g j x - P₂.g j x)) +
          ENNReal.ofReal τ⁻¹ *
            ∑ j, zDer (avgA t) τ J0 K (habE j) (fun x => P₁.g j x - P₂.g j x) F)) ^ 2) := by
  obtain ⟨CA, hCA, hU1⟩ := habU1_grad_slobNorm ha14 ha3 h1 h2 hs1
  obtain ⟨CQ, hCQ, _C', _hC', hU2⟩ := habU2a_avg ht0 ht1
  refine ⟨CA, hCA, CQ, hCQ, fun hτ8 J0 hJ1 hJ2 K hK1 hK2 P₁ P₂ hP₁ hP₂ hH hd0 hd F => ?_⟩
  have hd0i : Integrable (stepZeroD0 P₁ P₂) :=
    (integrable_finsetSum _ fun j _ => (hP₁.A2 j).sub (hP₂.A2 j)).add (hP₁.g0.sub hP₂.g0)
  have hgi : ∀ j, Integrable fun x => P₁.g j x - P₂.g j x := fun j => (hP₁.g j).sub (hP₂.g j)
  refine habStepZeroSmall_of_U1_U2 hP₁ hP₂ (fun j => CA * slobNorm s
    (fun x => (P₁.A j x : ℂ) - P₂.A j x)) _ (fun G _ j u w => ?_) (fun u v => ?_)
  · exact hU1 hτ8 G ((hP₁.A j).sub (hP₂.A j)) (hH j) j u w
  · exact (hU2 hτ8 hJ1 hJ2 hK1 hK2 hd0i hgi hd0 hd).1 F u v

end MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
