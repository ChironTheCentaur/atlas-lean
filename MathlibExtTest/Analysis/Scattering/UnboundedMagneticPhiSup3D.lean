/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D`

Axiom guards for the A2-4 (v) input `HabPhiSup ψ P 0 K` and its bridge to MS3d-P3's phase, and
a check that the proved statement is literally `HabPhiSup` at loss `0`.
-/

open MeasureTheory Metric
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D.habPhiSup_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPhiSup_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D.habPhase_eq_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPhase_eq_frame

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The statement, restated with `HabPhiSup` unfolded at `s' = 0` (`N ^ (1 - 0)`, `N ^ (2 - 0)`). -/
example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {ψ : 𝓢(R3, ℂ)}
    (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 (4 / 5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ →
      ∀ (U : MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.Rot) (N : ℝ), 1 ≤ N →
        ∀ x ∈ closedBall (0 : R3) 1,
          ‖iteratedFDeriv ℝ 1 (habPhase ψ N U P) x‖ ≤ K * N ^ (1 - (0 : ℝ)) ∧
          ‖iteratedFDeriv ℝ 2 (habPhase ψ N U P) x‖ ≤ K * N ^ (2 - (0 : ℝ)) :=
  habPhiSup_zero hs hs1 D₀ hψs

/-- The consumer: `habPhiSup_zero` discharges `habAmp_ampNorm`'s named input at `s' = 0`. -/
example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {χ ψ ψ' : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ'c : HasCompactSupport (ψ' : R3 → ℂ)) {Rχ : ℝ}
    (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1) (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 (4 / 5))
    (hψ's : tsupport (ψ' : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ →
      ∀ (U : MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.Rot) (N : ℝ), 1 ≤ N →
        ∀ τ : ℝ, N / 200 ≤ τ → ∀ (ρ r : ℝ), |r| ≤ ρ →
          ampNorm τ (fun x => ψ' x * habAmp χ ψ N U P r x) ≤
            ENNReal.ofReal (C * (1 + ρ) ^ 2 * (1 + habZ ψ N U P Rχ)) := by
  obtain ⟨K, hK, hP⟩ := habPhiSup_zero hs hs1 D₀ hψs
  obtain ⟨C, hC, hA⟩ :=
    habAmp_ampNorm hs hs1 le_rfl D₀ K hK hχc hψc hψ'c hχ1 hχs hψ1 hψs hψ's
  exact ⟨C, hC, fun P hi hm ht hD => hA P hi hm ht hD (hP P hi hm ht hD)⟩
