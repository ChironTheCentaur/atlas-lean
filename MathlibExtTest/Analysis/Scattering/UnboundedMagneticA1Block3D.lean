/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D

/-! Statement freeze and axiom audit for UnboundedMagneticA1Block3D. -/

/-- `exists_cut_fun`, as stated. -/
example : ∃ J0 : ℝ → ℕ, ∀ τ, 8 ≤ τ → 1 ≤ habLev τ (J0 τ) ∧ habLev τ (J0 τ) ≤ 2 := by
  apply exists_cut_fun <;> assumption

/-- `exists_dyadic_fun`, as stated. -/
example :
    ∃ K : ℝ → ℕ, ∀ τ, 1 ≤ τ → τ ≤ (2 : ℝ) ^ K τ ∧ (2 : ℝ) ^ K τ ≤ 2 * τ := by
  apply exists_dyadic_fun <;> assumption

/-- `cut_le_log`, as stated. -/
example {T τ : ℝ} {J0 : ℕ} (hT : 1 ≤ T) (hτ : τ ≤ 2 * T) (hJ : 1 ≤ habLev τ J0) :
    (J0 : ℝ) + 1 ≤ 2 + Real.logb 2 T := by
  apply cut_le_log <;> assumption

/-- `lintegral_rot_zDer_le`, as stated. -/
example {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 →
      habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K → (2 : ℝ) ^ K ≤ 2 * τ →
      ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, Integrable g0 → (∀ j, Integrable (g j)) →
      slobNorm t g0 ≠ ⊤ → (∀ j, slobNorm t (g j) ≠ ⊤) →
      (Measurable fun U : Rot => ENNReal.ofReal τ⁻¹ *
          ∑ j, zDer (avgA t) τ J0 K (habE j) (g j) (rotHabFrame U)) ∧
      (Measurable fun U : Rot => ENNReal.ofReal τ⁻¹ *
          ∑ j, zDer (avgA t) τ J0 K (habE j) (g j) (rotHabFrame U).neg) ∧
      ∫⁻ U, ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (g j) (rotHabFrame U)
          ∂rotRho ≤ (sph univ)⁻¹ * (C' * ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ)) *
            ENNReal.ofReal (τ ^ (-avgRate t)) * (slobNorm t g0 + ∑ j, slobNorm t (g j))) ∧
      ∫⁻ U, ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (g j) (rotHabFrame U).neg
          ∂rotRho ≤ (sph univ)⁻¹ * (C' * ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ)) *
            ENNReal.ofReal (τ ^ (-avgRate t)) * (slobNorm t g0 + ∑ j, slobNorm t (g j))) := by
  apply lintegral_rot_zDer_le <;> assumption

/-- `habStep2Bound_block`, as stated. -/
example {s t a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t < 1)
    {R₀ : ℝ} (hR₀ : R₀ ≤ 1 / 2)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ CA CQ CA' CQ' CZ CQj C' Cq : ℝ≥0∞, ∃ cq T₀ : ℝ, 0 < cq ∧ 8 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
        (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hψb : ∀ x, ‖ψ x‖ ≤ 1)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        (hfA : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≠ ⊤)
        (hfd0 : slobNorm t (stepZeroD0 P₁ P₂) ≠ ⊤)
        (hfg : ∀ j, slobNorm t (fun x => P₁.g j x - P₂.g j x) ≠ ⊤)
        (hfA₁ : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≠ ⊤)
        (hfA₂ : ∀ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≠ ⊤)
        (hfc₁ : slobNorm t (stepZeroD0 (conjPot P₁) zeroPot) ≠ ⊤)
        (hfc₂ : slobNorm t (stepZeroD0 (conjPot P₂.negA) zeroPot) ≠ ⊤)
        (hfcg₁ : ∀ j, slobNorm t (fun x => conj (P₁.g j x)) ≠ ⊤)
        (hfcg₂ : ∀ j, slobNorm t (fun x => conj (P₂.g j x)) ≠ ⊤)
        (hfj : ∑ j, slobNorm t (potDiff P₁ P₂ j) ≠ ⊤) (hD : stepZeroHDat P₁ P₂ ≠ ⊤),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {ρ δ ηq lam SA M K ε₀ εj ε Sq E G β : ℝ} {mA : ℝ≥0∞},
      0 < ηq → 0 < lam → 0 ≤ δ → 0 ≤ SA → 0 ≤ M → 0 ≤ K → 0 ≤ ε₀ → 0 ≤ εj → 0 ≤ ε →
      0 ≤ Sq → 0 ≤ E → 0 ≤ G →
      MagDataErrLe P₁ P₂ δ → C * ε ≤ 1 / 2 →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      habD0 s t CA CQ T P₁ P₂ + 1 ≤ ENNReal.ofReal ε₀ →
      CQj * ENNReal.ofReal (T ^ (-avgRate t)) *
          ((1 + 9 ^ (1 / 3 : ℝ)) * (2 * ∑ j, slobNorm t (potDiff P₁ P₂ j))) ≤
        ENNReal.ofReal εj →
      habDB s t CA' CQ' CZ T P₁ + habDB s t CA' CQ' CZ T P₂.negA + ENNReal.ofReal lam ≤
        ENNReal.ofReal ε →
      Cq * ENNReal.ofReal (T ^ (-cq)) * (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g) +
          ENNReal.ofReal ηq ≤ ENNReal.ofReal Sq →
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
          ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
            ENNReal.ofReal ((100 * T) ^ (-s)) *
            (MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₁.A j x : ℂ)) ^ (1 / 3 : ℝ) +
              MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₂.A j x : ℂ)) ^ (1 / 3 : ℝ))) ≤
        ENNReal.ofReal E →
      2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal G →
      2 * mA + 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) *
          (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g)) / ENNReal.ofReal ηq +
        (sph univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t))) *
          ((slobNorm t (stepZeroD0 P₁ P₂) + ∑ j, slobNorm t (fun x => P₁.g j x - P₂.g j x)) +
            ((slobNorm t (stepZeroD0 (conjPot P₁) zeroPot) +
                ∑ j, slobNorm t (fun x => conj (P₁.g j x))) +
              (slobNorm t (stepZeroD0 (conjPot P₂.negA) zeroPot) +
                ∑ j, slobNorm t (fun x => conj (P₂.g j x)))) / ENNReal.ofReal lam) ≤
        ENNReal.ofReal β →
      HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ
        (habEta C T δ ε₀ εj (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2)) M K
          (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal E G) β := by
  apply habStep2Bound_block <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D.exists_cut_fun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cut_fun

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D.exists_dyadic_fun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dyadic_fun

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D.cut_le_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut_le_log

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D.lintegral_rot_zDer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_rot_zDer_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D.habStep2Bound_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStep2Bound_block

