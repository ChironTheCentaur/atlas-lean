/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Set Metric
open scoped ENNReal SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D

/-! Statement freeze and axiom audit for UnboundedMagneticA1Wire2_3D. -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- `habStep2Bound_of_good2`, as stated. -/
example {T : ℝ} (hT : 0 < T) (Z : ι → ℝ → Rot → ℝ≥0∞)
    (hZ : ∀ i, Measurable (Function.uncurry (Z i))) (m L : ι → ℝ≥0∞) (hL0 : ∀ i, L i ≠ 0)
    (hLt : ∀ i, L i ≠ ⊤)
    (hm : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i)
    (W : κ → ℝ → Rot → ℝ≥0∞) (hW : ∀ k τ, Measurable (W k τ)) (m' L' : κ → ℝ≥0∞)
    (hL0' : ∀ k, L' k ≠ 0) (hLt' : ∀ k, L' k ≠ ⊤)
    (hm' : ∀ k, ∀ τ ∈ Icc T (2 * T), ∫⁻ U, W k τ U ∂rotRho ≤ m' k)
    (Hh : Fin 3 → R3 → ℂ) {ρ η β : ℝ}
    (hβ : ∑ i, m i / L i + ∑ k, m' k / L' k ≤ ENNReal.ofReal β)
    (hJ : ∀ τ ∈ Icc T (2 * T), ∀ r ∈ Ioc 0 ρ, ∀ U, (∀ i, Z i τ U ≤ L i) →
      (∀ k, W k τ U ≤ L' k) → ‖habJ Hh r U‖ ≤ η) :
    HabStep2Bound Hh ρ η β := by
  exact habStep2Bound_of_good2 hT Z hZ m L hL0 hLt hm W hW m' L' hL0' hLt' hm' Hh hβ hJ

/-- `norm_stepZeroIntegrand_le`, as stated. -/
example (P₁ P₂ : MagPot) {u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ}
    {N₁ N₂ : ℝ} (hu₁ : ∀ x, ‖u₁ x‖ ≤ N₁) (hG₁ : ∀ j x, ‖G₁ j x‖ ≤ N₁)
    (hu₂ : ∀ x, ‖u₂ x‖ ≤ N₂) (hG₂ : ∀ j x, ‖G₂ j x‖ ≤ N₂) (x : R3) :
    ‖stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x‖ ≤ stepZeroWt P₁ P₂ x * (N₁ * N₂) := by
  apply norm_stepZeroIntegrand_le <;> assumption

/-- `norm_integral_stepZero_le`, as stated. -/
example (P₁ P₂ : MagPot) (hw : Integrable (stepZeroWt P₁ P₂))
    {a₁ a₂ : 𝓢(R3, ℂ)} {N₁ N₂ : ℝ} (hu₁ : ∀ x, ‖a₁ x‖ ≤ N₁)
    (hG₁ : ∀ j x, ‖MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₁ j x‖ ≤ N₁)
    (hu₂ : ∀ x, ‖a₂ x‖ ≤ N₂)
    (hG₂ : ∀ j x, ‖MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₂ j x‖ ≤ N₂) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ a₁
        (MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₁) a₂
        (MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.sGrad a₂) x‖ ≤
      (∫ x, stepZeroWt P₁ P₂ x) * (N₁ * N₂) := by
  apply norm_integral_stepZero_le <;> assumption

/-- `norm_ofReal_sub_re_le`, as stated. -/
example (a : ℝ) (w : ℂ) : ‖(a : ℂ) - (w.re : ℂ)‖ ≤ ‖(a : ℂ) - w‖ := by
  apply norm_ofReal_sub_re_le <;> assumption

/-- `lintegral_jDot_sub_gs_re_le`, as stated. -/
example (U : Rot) {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1)
    (hN : 0 < N) {A₁ A₂ : Fin 3 → R3 → ℝ} {H : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = (A₁ j x : ℂ) - A₂ j x)
    (hA₁ : ∀ j, Integrable fun x => (A₁ j x : ℂ)) (hA₂ : ∀ j, Integrable fun x => (A₂ j x : ℂ))
    (h₁ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∫⁻ x, ‖jDot U H x -
        (ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (A₁ j y : ℂ)) x).re : ℂ) -
          ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (A₂ j y : ℂ)) x).re : ℂ))‖ₑ ≤
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
          (slobD s (fun x => (A₁ j x : ℂ)) ^ (1 / 3 : ℝ) +
            slobD s (fun x => (A₂ j x : ℂ)) ^ (1 / 3 : ℝ))) := by
  apply lintegral_jDot_sub_gs_re_le <;> assumption

/-- `avgOp_zero`, as stated. -/
example {Ω : Type*} (m : Ω → R3 → ℂ) (ω : Ω) : avgOp m ω (fun _ => 0) = fun _ => 0 := by
  apply avgOp_zero <;> assumption

/-- `mcut_zero`, as stated. -/
example (m : 𝓢(R3, ℂ)) (N : ℝ) : mcut m N (fun _ => 0) = fun _ => 0 := by
  apply mcut_zero <;> assumption

/-- `zDer_zero`, as stated. -/
example (a τ : ℝ) (J0 K : ℕ) (e : R3) (F : HabFrame) :
    zDer a τ J0 K e (fun _ => 0) F = 0 := by
  apply zDer_zero <;> assumption

/-- `slobNorm_zero`, as stated. -/
example (s : ℝ) : slobNorm s (fun _ => 0) = 0 := by
  apply slobNorm_zero <;> assumption

/-- `habStepZeroSmall_jPot`, as stated. -/
example {a s t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ},
      1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P₁ P₂ : MagPot} {R₀ : ℝ}, MagCoeff P₁ R₀ → MagCoeff P₂ R₀ →
      ∀ U : Rot, slobNorm t (jDot U (potDiff P₁ P₂)) ≠ ⊤ → ∀ F : HabFrame,
      HabStepZeroSmall τ F (jPot U P₁ P₂) zeroPot
        ((CQ * ENNReal.ofReal (τ ^ (-avgRate t)) * slobNorm t (jDot U (potDiff P₁ P₂))) ^ 2) := by
  apply habStepZeroSmall_jPot <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.habStep2Bound_of_good2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStep2Bound_of_good2

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.norm_stepZeroIntegrand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_stepZeroIntegrand_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.norm_integral_stepZero_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_stepZero_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.norm_ofReal_sub_re_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ofReal_sub_re_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.lintegral_jDot_sub_gs_re_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_jDot_sub_gs_re_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.avgOp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avgOp_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.mcut_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mcut_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.zDer_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zDer_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.slobNorm_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D.habStepZeroSmall_jPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStepZeroSmall_jPot

