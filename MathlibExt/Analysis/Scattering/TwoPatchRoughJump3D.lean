/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.JumpConstantRecovery3D
public import MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D

/-!
# AH105b: rough background, unknown inclusion and unknown jump constant from two tiny patches

Joins two groups of results on the cube `Q_L = (-L/2, L/2]³`:

* `TwoOpenPatchCubeCollar3D` (extending `AH88` #1043 and `AH90b` #1046): with a known layer
  `γ = 1` near `∂Q_L`, sources on one open patch and receivers on another determine the full weak
  DtN map;
* `JumpConstantRecovery3D` (`AH102a-K`, #1201) and `BackgroundTransfer3D` (`AH97b`, #1154): the
  full weak DtN map determines the rough `W^{1,3}` background, the inclusion, the jump constant
  and the rough conductivity inside the inclusion.

## Results

* `rough_jump_calderon_3D_of_two_open_patch`: `D₁ = D₂` and `β₁ = β₂` a.e.;
* `rough_jump_calderon_3D_off_of_two_open_patch`: `γ₁ = γ₂` a.e. off the inclusion;
* `rough_jump_constant_calderon_3D_of_two_open_patch`: `k₁ = k₂`, `D₁ = D₂`, `γ₁ = γ₂` a.e.;
* `rough_jump_constant_calderon_3D_of_two_discs`: the same from two balls `B(pD, ρ)`, `B(pN, ρ)`
  centred at any two boundary points, any `ρ > 0`. They are disjoint once `2ρ ≤ |pD - pN|`.

## What is assumed (read before quoting)

* **The known layer is an added hypothesis**, `closure D_j ⊆` the open cube. It is NOT part of
  #1201: there `γ_j = 1` holds off `B(0, R) ∪ D_j`, and `D_j` may touch `∂Q_L`.
* All hypotheses of #1201 other than the data are kept. In particular, inside `D_j` the
  conductivity is `k_j b_j` with `b_j = 1` off a ball `B(c, r₁)`, `B(c, r₂) ⊆ D₁` (a constant
  layer inside `D`), connecting sets `W` and `V'` and a collar ball `B(z, 4s)`; the inclusions
  stay away from the rough core `B(0, R₂)`, have connected exteriors, and satisfy the jump and
  corkscrew conditions. `rough_jump_calderon_3D_of_two_open_patch` needs none of the interior
  model.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.TwoPatchRoughJump3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.BackgroundTransfer3D
open MathlibExt.Analysis.Scattering.RungeAcrossJump3D
open MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D
open MathlibExt.Analysis.Scattering.JumpConstantRecovery3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D

section Collar

variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- Rough background `β` equal to `1` off `B(0, R)` and `D` inside a centred cube: `γ = 1` off
every centred cube containing both. -/
theorem isoMat3_eq_one_off_centredCube3 {γ β : R3 → ℝ} {dβ : R3 → R3} {c' C' R R₁ ρ : ℝ}
    {D : Set R3} (hβ : HabConductivityW13 β dβ c' C' R) (hRR₁ : R < R₁) (hρ : R₁ ≤ ρ)
    (hγβ : ∀ x, x ∉ D → γ x = β x) (hDρ : D ⊆ centredCube3 ρ) {x : R3}
    (hx : x ∉ centredCube3 ρ) : isoMat3 γ x = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, ρ < |x k| := by
    by_contra h
    push Not at h
    exact hx h
  have hn : |x k| ≤ ‖x‖ := PiLp.norm_apply_le x k
  change γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1
  rw [hγβ x fun hD => hx (hDρ hD), hβ.out x (by linarith), one_smul]

/-- **Two-patch data give full data for a rough background plus compactly contained
inclusions.** -/
theorem fullData_of_two_open_patch {L c_min C_max R₁ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hR₁ : 0 < R₁) (hRR₁ : R < R₁) (hR₁L : R₁ < L / 2) {D₁ D₂ : Set R3}
    (hγβ₁ : ∀ x, x ∉ D₁ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, x ∉ D₂ → γ₂ x = β₂ x)
    (hcc₁ : closure D₁ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    (hcc₂ : closure D₂ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    (hUDb : (UD ∩ bdryCube3 L).Nonempty) (hUNb : (UN ∩ bdryCube3 L).Nonempty)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ := by
  obtain ⟨ρ₁, -, hρ₁L, hD₁⟩ := exists_centredCube3_of_closure_subset hL hcc₁
  obtain ⟨ρ₂, -, hρ₂L, hD₂⟩ := exists_centredCube3_of_closure_subset hL hcc₂
  set ρ := max R₁ (max ρ₁ ρ₂) with hρdef
  have h1 : R₁ ≤ ρ := le_max_left _ _
  have h2 : ρ₁ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : ρ₂ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  have hρL : ρ < L / 2 := max_lt hR₁L (max_lt (by linarith) (by linarith))
  exact hasEqualWeakH1MeasurableAnisoDtN_of_two_open_patch_cube_collar hL (hR₁.le.trans h1)
    (by linarith) hc_min hUD hUN hUDb hUNb hE₁ hE₂
    (.of_forall fun x hx => isoMat3_eq_one_off_centredCube3 hβ₁ hRR₁ h1 hγβ₁
      (hD₁.trans fun y hy k => (hy k).trans h2) hx)
    (.of_forall fun x hx => isoMat3_eq_one_off_centredCube3 hβ₂ hRR₁ h1 hγβ₂
      (hD₂.trans fun y hy k => (hy k).trans h3) hx) hpatch

end Collar

section Background

variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **AH105b, background form: rough background and unknown inclusion from two tiny patches.**
The hypotheses of `rough_jump_calderon_3D` (#1154), with full data replaced by data for sources
on `UD` and receivers on `UN` (open, each containing a boundary point, possibly disjoint), and
the ADDED hypothesis that both inclusions are compactly contained in the open cube. -/
theorem rough_jump_calderon_3D_of_two_open_patch
    {L c_min C_max R₁ R₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hR₁ : 0 < R₁) (hRR₁ : R < R₁) (hR₁₂ : R₁ < R₂) (hR₂L : R₂ < L / 2)
    {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₂ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hsep₁ : Disjoint (closure D₁) (ball 0 R₂)) (hsep₂ : Disjoint (closure D₂) (ball 0 R₂))
    (hconn₁ : IsPreconnected (Ω \ (closure D₁ ∪ closedBall 0 R₁)))
    (hconn₂ : IsPreconnected (Ω \ (closure D₂ ∪ closedBall 0 R₁)))
    (hpR₁ : R₁ < ‖p‖) (hpR₂ : ‖p‖ < R₂)
    (hγβ₁ : ∀ x, x ∉ D₁ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, x ∉ D₂ → γ₂ x = β₂ x)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    -- the inclusions are compactly contained in the open cube
    (hcc₁ : closure D₁ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    (hcc₂ : closure D₂ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    -- two open patches, each containing a point of the boundary of the cube
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    (hUDb : (UD ∩ bdryCube3 L).Nonempty) (hUNb : (UN ∩ bdryCube3 L).Nonempty)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    D₁ = D₂ ∧ β₁ =ᵐ[volume] β₂ :=
  rough_jump_calderon_3D hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁ hR₁₂ hR₂L hΩ hΩbox
  hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁ hconn₂ hpR₁ hpR₂ hγβ₁ hγβ₂ hjump₁ hjump₂
  hcork₁ hcork₂ hVout
    (fullData_of_two_open_patch hL hc_min hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁ (hR₁₂.trans hR₂L) hγβ₁ hγβ₂
      hcc₁ hcc₂ hUD hUN hUDb hUNb hpatch)

/-- **AH105b, conductivity form**: `γ₁ = γ₂` a.e. off the common inclusion. -/
theorem rough_jump_calderon_3D_off_of_two_open_patch
    {L c_min C_max R₁ R₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hR₁ : 0 < R₁) (hRR₁ : R < R₁) (hR₁₂ : R₁ < R₂) (hR₂L : R₂ < L / 2)
    {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₂ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hsep₁ : Disjoint (closure D₁) (ball 0 R₂)) (hsep₂ : Disjoint (closure D₂) (ball 0 R₂))
    (hconn₁ : IsPreconnected (Ω \ (closure D₁ ∪ closedBall 0 R₁)))
    (hconn₂ : IsPreconnected (Ω \ (closure D₂ ∪ closedBall 0 R₁)))
    (hpR₁ : R₁ < ‖p‖) (hpR₂ : ‖p‖ < R₂)
    (hγβ₁ : ∀ x, x ∉ D₁ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, x ∉ D₂ → γ₂ x = β₂ x)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    -- the inclusions are compactly contained in the open cube
    (hcc₁ : closure D₁ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    (hcc₂ : closure D₂ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    -- two open patches, each containing a point of the boundary of the cube
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    (hUDb : (UD ∩ bdryCube3 L).Nonempty) (hUNb : (UN ∩ bdryCube3 L).Nonempty)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    ∀ᵐ x ∂volume, x ∉ D₁ → γ₁ x = γ₂ x :=
  rough_jump_calderon_3D_off hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁ hR₁₂ hR₂L hΩ hΩbox
  hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁ hconn₂ hpR₁ hpR₂ hγβ₁ hγβ₂ hjump₁ hjump₂
  hcork₁ hcork₂ hVout
    (fullData_of_two_open_patch hL hc_min hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁ (hR₁₂.trans hR₂L) hγβ₁ hγβ₂
      hcc₁ hcc₂ hUD hUN hUDb hUNb hpatch)

end Background

section Fused

variable {c : R3} {r₁ r₂ : ℝ}
variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
variable {b₁ b₂ : R3 → ℝ} {db₁ db₂ : R3 → R3} {c₃ C₃ c₄ C₄ R' : ℝ}

/-- **AH105b: rough background, unknown inclusion, unknown jump constant and the rough
conductivity inside the inclusion, from two tiny patches; no named hypotheses.** The hypotheses
of `rough_jump_constant_calderon_3D` (#1201), with full data replaced by data for sources on `UD`
and receivers on `UN` (open, each containing a boundary point, possibly disjoint, on any faces),
and the ADDED hypothesis that both inclusions are compactly contained in the open cube. -/
theorem rough_jump_constant_calderon_3D_of_two_open_patch
    {L c_min C_max R₁ R₂ k₁ k₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hR₁ : 0 < R₁) (hRR₁ : R < R₁) (hR₁₂ : R₁ < R₂) (hR₂L : R₂ < L / 2)
    {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₂ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hsep₁ : Disjoint (closure D₁) (ball 0 R₂)) (hsep₂ : Disjoint (closure D₂) (ball 0 R₂))
    (hconn₁ : IsPreconnected (Ω \ (closure D₁ ∪ closedBall 0 R₁)))
    (hconn₂ : IsPreconnected (Ω \ (closure D₂ ∪ closedBall 0 R₁)))
    (hpR₁ : R₁ < ‖p‖) (hpR₂ : ‖p‖ < R₂)
    (hγβ₁ : ∀ x, x ∉ D₁ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, x ∉ D₂ → γ₂ x = β₂ x)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    -- the interior model, with two unknown constants
    (hb₁W : HabConductivityW13 b₁ db₁ c₃ C₃ R') (hb₂W : HabConductivityW13 b₂ db₂ c₄ C₄ R')
    (hR'L : R' < L / 2) (hk₁ : 0 < k₁) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcL : ‖c‖ + r₂ ≤ L / 2) (hcD : ball c r₂ ⊆ D₁)
    (hin₁ : ∀ x ∈ D₁, γ₁ x = k₁ * b₁ x) (hin₂ : ∀ x ∈ D₂, γ₂ x = k₂ * b₂ x)
    (hb₁c : ∀ x, r₁ ≤ dist x c → b₁ x = 1) (hb₂c : ∀ x, r₁ ≤ dist x c → b₂ x = 1)
    -- the connecting set of AH102a
    {W : Set R3} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWshell : ball c r₂ \ closedBall c r₁ ⊆ W)
    (hWcore : (W ∩ coreRegion D₁ D₂ R₁ p).Nonempty)
    (hWD : ∀ᵐ x ∂volume, x ∈ W → x ∉ coreRegion D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    -- the collar ball and its connecting set (for the constant)
    {V' : Set R3} (hV' : IsOpen V') (hV'c : IsPreconnected V')
    (hV'core : (V' ∩ coreRegion D₁ D₂ R₁ p).Nonempty)
    (hV'D : ∀ᵐ x ∂volume, x ∈ V' → x ∉ coreRegion D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    {z : R3} {s : ℝ} (hs : 0 < s) (hzD : ball z (4 * s) ⊆ D₁)
    (hzc : ∀ x ∈ ball z (4 * s), r₁ ≤ dist x c)
    (hann : ball z (4 * s) \ closedBall z s ⊆ V') (hhole : Disjoint (ball z s) V')
    -- the inclusions are compactly contained in the open cube
    (hcc₁ : closure D₁ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    (hcc₂ : closure D₂ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    -- two open patches, each containing a point of the boundary of the cube
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    (hUDb : (UD ∩ bdryCube3 L).Nonempty) (hUNb : (UN ∩ bdryCube3 L).Nonempty)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    k₁ = k₂ ∧ D₁ = D₂ ∧ γ₁ =ᵐ[volume] γ₂ :=
  rough_jump_constant_calderon_3D hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁ hR₁₂ hR₂L hΩ
  hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁ hconn₂ hpR₁ hpR₂ hγβ₁ hγβ₂ hjump₁
  hjump₂ hcork₁ hcork₂ hVout hb₁W hb₂W hR'L hk₁ hr₁ hr₁₂ hcL hcD hin₁ hin₂ hb₁c hb₂c hW hWc
  hWshell hWcore hWD hV' hV'c hV'core hV'D hs hzD hzc hann hhole
    (fullData_of_two_open_patch hL hc_min hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁ (hR₁₂.trans hR₂L) hγβ₁ hγβ₂
      hcc₁ hcc₂ hUD hUN hUDb hUNb hpatch)

/-- **AH105b with two discs.** Sources on `B(pD, ρ)`, receivers on `B(pN, ρ)`, for any two points
`pD, pN` of the boundary of the cube and any radius `ρ > 0`. -/
theorem rough_jump_constant_calderon_3D_of_two_discs
    {L c_min C_max R₁ R₂ k₁ k₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hR₁ : 0 < R₁) (hRR₁ : R < R₁) (hR₁₂ : R₁ < R₂) (hR₂L : R₂ < L / 2)
    {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₂ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hsep₁ : Disjoint (closure D₁) (ball 0 R₂)) (hsep₂ : Disjoint (closure D₂) (ball 0 R₂))
    (hconn₁ : IsPreconnected (Ω \ (closure D₁ ∪ closedBall 0 R₁)))
    (hconn₂ : IsPreconnected (Ω \ (closure D₂ ∪ closedBall 0 R₁)))
    (hpR₁ : R₁ < ‖p‖) (hpR₂ : ‖p‖ < R₂)
    (hγβ₁ : ∀ x, x ∉ D₁ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, x ∉ D₂ → γ₂ x = β₂ x)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    -- the interior model, with two unknown constants
    (hb₁W : HabConductivityW13 b₁ db₁ c₃ C₃ R') (hb₂W : HabConductivityW13 b₂ db₂ c₄ C₄ R')
    (hR'L : R' < L / 2) (hk₁ : 0 < k₁) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcL : ‖c‖ + r₂ ≤ L / 2) (hcD : ball c r₂ ⊆ D₁)
    (hin₁ : ∀ x ∈ D₁, γ₁ x = k₁ * b₁ x) (hin₂ : ∀ x ∈ D₂, γ₂ x = k₂ * b₂ x)
    (hb₁c : ∀ x, r₁ ≤ dist x c → b₁ x = 1) (hb₂c : ∀ x, r₁ ≤ dist x c → b₂ x = 1)
    -- the connecting set of AH102a
    {W : Set R3} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWshell : ball c r₂ \ closedBall c r₁ ⊆ W)
    (hWcore : (W ∩ coreRegion D₁ D₂ R₁ p).Nonempty)
    (hWD : ∀ᵐ x ∂volume, x ∈ W → x ∉ coreRegion D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    -- the collar ball and its connecting set (for the constant)
    {V' : Set R3} (hV' : IsOpen V') (hV'c : IsPreconnected V')
    (hV'core : (V' ∩ coreRegion D₁ D₂ R₁ p).Nonempty)
    (hV'D : ∀ᵐ x ∂volume, x ∈ V' → x ∉ coreRegion D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    {z : R3} {s : ℝ} (hs : 0 < s) (hzD : ball z (4 * s) ⊆ D₁)
    (hzc : ∀ x ∈ ball z (4 * s), r₁ ≤ dist x c)
    (hann : ball z (4 * s) \ closedBall z s ⊆ V') (hhole : Disjoint (ball z s) V')
    -- the inclusions are compactly contained in the open cube
    (hcc₁ : closure D₁ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    (hcc₂ : closure D₂ ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2})
    -- two boundary points and one radius, as small as we like
    {pD pN : R3} (hpD : pD ∈ bdryCube3 L) (hpN : pN ∈ bdryCube3 L) {ρ : ℝ} (hρ : 0 < ρ)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min (ball pD ρ) (ball pN ρ) hE₁ hE₂) :
    k₁ = k₂ ∧ D₁ = D₂ ∧ γ₁ =ᵐ[volume] γ₂ :=
  rough_jump_constant_calderon_3D_of_two_open_patch hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hβ₁ hβ₂ hR₁
  hRR₁ hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁ hconn₂ hpR₁ hpR₂
  hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hb₁W hb₂W hR'L hk₁ hr₁ hr₁₂ hcL hcD hin₁ hin₂ hb₁c
  hb₂c hW hWc hWshell hWcore hWD hV' hV'c hV'core hV'D hs hzD hzc hann hhole
    hcc₁ hcc₂ isOpen_ball isOpen_ball ⟨pD, mem_ball_self hρ, hpD⟩ ⟨pN, mem_ball_self hρ, hpN⟩
    hpatch

end Fused

end MathlibExt.Analysis.Scattering.TwoPatchRoughJump3D
