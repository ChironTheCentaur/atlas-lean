/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D

/-!
# `HabA2Frame` at `Rb = 1` is empty (Finding 4 of `a2/d5c/D5C_A24_PLAN.md`)

`not_habA2Frame_one`: no amplitudes satisfy `HabA2Frame … 1`. So `HabA2Block … 1 mA` forces the bad
set to hold every frame, and an export at `Rb = 1` with `mA → 0` (`HabA2RateIn`, `HabA2RateInR`)
cannot be proved. Any `Rb` with `3/4 < Rb < 1` avoids this (the A1 block takes any `rq < Rq ≤ 2`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2FrameRbOne3D

/-- **`HabA2Frame` with `Rb = 1` has no instance.** Its amplitude product `a₁ a₂ = e^{−iΦ} jKer`
on the open unit ball does not vanish, so by continuity `a₁ ≠ 0` on the unit sphere; but
`b₁ = a₁` on the open ball with `b₁` differentiable and supported in the closed ball forces
`a₁ = b₁ = 0` there. -/
theorem not_habA2Frame_one (P₁ P₂ : MagPot) (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) (N τ : ℝ) (U : Rot)
    (r SA M K : ℝ) : ¬ HabA2Frame P₁ P₂ θ ψ N τ U r SA M K 1 := by
  rintro ⟨a₁, a₂, b₁, b₂, -, -, hb₁, -, he₁, -, -, -, -, -, -, -, -, -, -, -, hgs, hgc, -, hprod⟩
  set gs : R3 → ℂ := fun x => ψ x * ∑ j, rotFrameZ U j *
      ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
    ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ) with hgs_def
  have hbc : Continuous b₁ := hb₁.2.1.continuous
  have hsupp : Function.support b₁ ⊆ closedBall 0 1 := hb₁.2.2.2.2.1
  have hgcont : Continuous fun x => Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) *
      jKer r U x :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (contDiff_cauchyPhase (isUnitCR_rotFrameZ U) hgs hgc).continuous)).mul
      (UnboundedMagneticA2AmpNorms3D.contDiff_jKer r U).continuous
  -- the boundary point
  set x₀ : R3 := EuclideanSpace.single 0 1
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  have hcl : closure (ball (0 : R3) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  -- `a₁ = b₁` and the product identity extend to the closed ball
  have e1 : EqOn (⇑a₁) b₁ (closedBall 0 1) := by
    rw [← hcl]; exact Set.EqOn.closure (fun x hx => he₁ x hx) a₁.continuous hbc
  have e2 : EqOn (fun x => a₁ x * a₂ x) (fun x => Complex.exp (-Complex.I *
      cauchyPhase (rotFrameZ U) gs x) * jKer r U x) (closedBall 0 1) := by
    rw [← hcl]; exact Set.EqOn.closure (fun x hx => hprod x hx)
      (a₁.continuous.mul a₂.continuous) hgcont
  -- `b₁ = 0` on the closure of the outside of the closed ball
  have e3 : EqOn b₁ 0 (closure (closedBall (0 : R3) 1)ᶜ) := by
    refine Set.EqOn.closure (fun x hx => ?_) hbc continuous_const
    by_contra h; exact hx (hsupp h)
  have hx₀c : x₀ ∈ closure (closedBall (0 : R3) 1)ᶜ := by
    rw [closure_compl, interior_closedBall 0 one_ne_zero]
    simp [hx₀]
  have hx₀b : x₀ ∈ closedBall (0 : R3) 1 := by simp [hx₀]
  have h0 := e2 hx₀b
  simp only at h0
  rw [e1 hx₀b, e3 hx₀c, Pi.zero_apply, zero_mul] at h0
  have hj : jKer r U x₀ ≠ 0 := by
    intro h; have := UnboundedMagneticJIdentity3D.norm_jKer r U x₀; rw [h, norm_zero] at this
    exact zero_ne_one this
  exact mul_ne_zero (Complex.exp_ne_zero _) hj h0.symm

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2FrameRbOne3D
