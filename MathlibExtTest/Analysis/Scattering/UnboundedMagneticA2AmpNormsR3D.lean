/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MeasureTheory Metric
open scoped ENNReal FourierTransform ContDiff SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA2AmpNormsR3D`: the statements, re-applied, and their axioms. -/

example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {χ ψ ψ' : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ'c : HasCompactSupport (ψ' : R3 → ℂ)) {Rχ Rb : ℝ}
    (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1) (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1)
    (hψ'1 : ∀ x ∈ ball (0 : R3) Rb, ψ' x = 1)
    (hψ's : tsupport (ψ' : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (ρ r : ℝ), |r| ≤ ρ →
        (eLpNorm (habAmp χ ψ N U P r : R3 → ℂ) 2 μB).toReal ≤ C ∧
        (eLpNorm (habAmp χ ψ N U P r : R3 → ℂ) 6 μB).toReal ≤ C ∧
        (∀ j, (eLpNorm (fun x => pd j (habAmp χ ψ N U P r) x) 2 μB).toReal ≤
          C * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ∧
        (ampM (habAmp χ ψ N U P r)).toReal ≤ (C * (1 + ρ) ^ 2 * (1 + habZ ψ N U P Rχ)) ^ 2 ∧
        HabAqAmp 1 (fun x => ψ' x * habAmp χ ψ N U P r x) ∧
        ∀ x ∈ ball (0 : R3) Rb, habAmp χ ψ N U P r x = ψ' x * habAmp χ ψ N U P r x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D.habAmp_normsR hs hs1 D₀ hχc hψc hψ'c hχ1 hχs hψ1 hψs hψ'1 hψ's

example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {s' : ℝ} (hs' : 0 ≤ s')
    (D₀ K : ℝ) (hK : 0 ≤ K)
    {χ ψ ψ' : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ'c : HasCompactSupport (ψ' : R3 → ℂ)) {Rχ : ℝ}
    (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1) (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1)
    (hψ's : tsupport (ψ' : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ → HabPhiSup ψ P s' K →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ τ : ℝ, N / 200 ≤ τ → ∀ (ρ r : ℝ), |r| ≤ ρ →
        ampNorm τ (fun x => ψ' x * habAmp χ ψ N U P r x) ≤
          ENNReal.ofReal (C * (1 + ρ) ^ 2 * (1 + habZ ψ N U P Rχ)) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D.habAmp_ampNormR hs hs1 hs' D₀ K hK hχc hψc hψ'c hχ1 hχs hψ1 hψs hψ's

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D.habAmp_normsR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D.habAmp_normsR

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D.habAmp_ampNormR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D.habAmp_ampNormR
