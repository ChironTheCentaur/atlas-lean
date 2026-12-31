/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSphereStatement3D

/-!
# Phase retrieval from a patch of one sphere: the frozen statement (3D)

**Theorem B on a patch.** As `PhaselessSphereUniqueness`, but the scanner records the total-field
intensity `|u(x, θ)|²` only at the points `x` of an open patch `U ∩ {‖x‖ = R_s}` of the sphere
(`U ⊆ ℝ³` open and meeting the sphere), still for every unit incident direction `θ`, at one
`k > 0`, with no reference wave and `R_s > 3ρ`.

## Contents

* `PhaselessPatchUniqueness`: the statement, frozen (a `Prop`), proved elsewhere.
* `phaselessPatch_hyp_nonempty`: the hypotheses hold for a nonzero contrast and a patch of
  radius `1`, so the statement is not vacuous.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D (lInfToSupportedL2)

/-- **Theorem B on a patch, frozen.** Two non-resonant contrasts on `X ⊆ closedBall 0 ρ` whose
total-field intensities agree at every point of an open patch `U ∩ {‖x‖ = R_s}` of the sphere
`‖x‖ = R_s > 3ρ`, for every unit incident direction, at one `k > 0`, are equal. -/
def PhaselessPatchUniqueness : Prop :=
  ∀ {k : ℝ}, 0 < k → ∀ {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η₁ η₂ : LInfR3 X),
    IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub (lInfToSupportedL2 hX hρ hXsub η₁)) →
    IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub (lInfToSupportedL2 hX hρ hXsub η₂)) →
    ∀ {Rs : ℝ}, 3 * ρ < Rs → ∀ {U : Set R3}, IsOpen U → (∃ x ∈ U, ‖x‖ = Rs) →
    (∀ x θ : R3, x ∈ U → ‖x‖ = Rs → ‖θ‖ = 1 →
      ‖sphereField k hX hρ hXsub η₁ θ x‖ ^ 2 = ‖sphereField k hX hρ hXsub η₂ θ x‖ ^ 2) →
    η₁ = η₂

/-- **Non-emptiness.** At every `k > 0` there is a nonzero non-resonant contrast on the closed
unit ball and a patch (the ball of radius `1` about a point of the sphere `‖x‖ = 4`) meeting
every hypothesis of `PhaselessPatchUniqueness` (with `η₁ = η₂`). -/
theorem phaselessPatch_hyp_nonempty (k : ℝ) :
    ∃ (X : Set R3) (hX : MeasurableSet X) (ρ : ℝ) (hρ : 0 < ρ)
      (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : LInfR3 X) (Rs : ℝ) (U : Set R3),
      η ≠ 0 ∧
      IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub (lInfToSupportedL2 hX hρ hXsub η)) ∧
      3 * ρ < Rs ∧ IsOpen U ∧ (∃ x ∈ U, ‖x‖ = Rs) ∧ U ≠ univ ∧
      (∀ x θ : R3, x ∈ U → ‖x‖ = Rs → ‖θ‖ = 1 →
        ‖sphereField k hX hρ hXsub η θ x‖ ^ 2 = ‖sphereField k hX hρ hXsub η θ x‖ ^ 2) := by
  obtain ⟨X, hX, ρ, hρ, hXsub, η, Rs, hη0, hηu, hRs, -⟩ := phaselessSphere_hyp_nonempty k
  set b : R3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hRs0 : 0 < Rs := by linarith
  refine ⟨X, hX, ρ, hρ, hXsub, η, Rs, ball (Rs • b) 1, hη0, hηu, hRs, isOpen_ball,
    ⟨Rs • b, mem_ball_self one_pos, by rw [norm_smul, hb, Real.norm_eq_abs, abs_of_pos hRs0,
      mul_one]⟩, ?_, fun _ _ _ _ _ => rfl⟩
  intro h
  have h0 : (Rs + 2) • b ∈ ball (Rs • b) 1 := h ▸ mem_univ _
  rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, hb, mul_one, Real.norm_eq_abs] at h0
  norm_num at h0

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
