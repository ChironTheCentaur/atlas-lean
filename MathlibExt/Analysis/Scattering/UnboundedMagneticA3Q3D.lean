/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPairInput3D

/-!
# Theorem A from A2's exports alone

The q half `qPairInput_of_rate` (`UnboundedMagneticQPairInput3D`) is now a theorem, so the hypothesis `hq` of
`habThmAInputs_of_halves` (`UnboundedMagneticA3Close3D`) is discharged at `AR := HabA2RateInR (4/5)`. This is
statement (2) of ms9/r6b/A3_CLOSE_STATEMENT.lean, `habThmAInputs_of_a2`, and with `thmA_of_inputs` it gives
`UnboundedMagStabThmA` from A2's two exports `HabA2RateIn` and `HabA2RateInR (4/5)` (hypotheses here, not axioms).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA3Q3D

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPairInput3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The q half holds at `AR := HabA2RateInR (4/5)`. -/
theorem qHalf_of_rate
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1) {Bd : ℝ}
    (hψd : ∀ i x, ‖pd i ψ x‖ ≤ Bd) (s : ℝ) (hs : 1 / 3 < s) (hs1 : s < 1) :
    QHalf θ ψ (fun s t εA M => HabA2RateInR (4 / 5) s t εA M θ ψ) s :=
  fun _ hεA hA hAR => qPairInput_of_rate hs hs1 hθ hθs hψc hψ1 hψ0 hψb hψd hεA hA hAR

/-- **Statement (2) of the freeze file**: Theorem A's named inputs from A2's exports alone. -/
theorem habThmAInputs_of_a2
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1) {Bd : ℝ}
    (hψd : ∀ i x, ‖pd i ψ x‖ ≤ Bd)
    (hA2 : ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ HabA2RateInR (4 / 5) s t εA M θ ψ) :
    HabThmAInputs :=
  habThmAInputs_of_halves hθ hθs hψ1 hψ0 hψb _
    (qHalf_of_rate hθ hθs hψc hψ1 hψ0 hψb hψd) hA2

/-- **Theorem A from A2's two exports** (hypotheses until A2 proves them). -/
theorem unboundedMagStabThmA_of_a2
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1) {Bd : ℝ}
    (hψd : ∀ i x, ‖pd i ψ x‖ ≤ Bd)
    (hA2 : ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ HabA2RateInR (4 / 5) s t εA M θ ψ) :
    UnboundedMagStabThmA :=
  thmA_of_inputs (habThmAInputs_of_a2 hθ hθs hψc hψ1 hψ0 hψb hψd hA2)

end MathlibExt.Analysis.Scattering.UnboundedMagneticA3Q3D
