/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24Good3D`: the statements, re-applied, and their axioms. -/

example {s σ σ' Lψ : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (hσ0 : 0 < σ)
    (hσσ' : σ < σ') (hσ1 : σ < 1) (hLψ : 0 ≤ Lψ) (θ : 𝓢(E3, ℂ)) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    {χ ψ : 𝓢(E3, ℂ)}
    (hχc : HasCompactSupport (χ : E3 → ℂ)) (hψc : HasCompactSupport (ψ : E3 → ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ Lψ * ‖x - y‖)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) {Rχ : ℝ} (hRχ : 1 ≤ Rχ)
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≤ ENNReal.ofReal D₀ →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (τ : ℝ), 1 ≤ τ → ∀ {ρ r L : ℝ}, 0 ≤ r → r ≤ ρ → 0 ≤ L →
      habZ ψ N U P Rχ ≤ L →
      ∑ l, habNs (habV U) σ (BoundedMagneticCalderonStatement3D.pd l (gsOne ψ N U P)) ≤
        ENNReal.ofReal (L ^ 2) →
      (∀ l, wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) +
        wMassF (habV U) σ' (fun x => χ x *
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) ≤
          ENNReal.ofReal L) →
      (∀ l, wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => jKer r U x *
          (χ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ≤
        wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) +
          ENNReal.ofReal (2 * Real.pi * r) * wMassF (habV U) σ' (fun x => χ x *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) →
      ∀ w : 𝓢(E3, ℂ),
        ‖∫ x, conj (lapS (habAmp χ ψ N U P r) x) * HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ ≤
          K * ENNReal.ofReal ((1 + ρ) * (1 + L)) *
            habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D.enorm_lapS_good_le hs hs1 hσ0 hσσ' hσ1 hLψ θ hD₀ hχc hψc hψ1 hψL hψs hRχ hχs

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D.enorm_lapS_good_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D.enorm_lapS_good_le
