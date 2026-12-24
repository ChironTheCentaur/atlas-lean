/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D
public import MathlibExt.Analysis.Scattering.JumpConstantRecovery3D

/-!
# The recovery steps of the rough jump theorem from data on one boundary patch

Four steps of the full-data proof (`RoughJumpInclusionCalderon3D`, `BackgroundTransfer3D`,
`RoughJumpInteriorCalderon3D`, `JumpConstantRecovery3D`), with the pairings known only for boundary
values vanishing on `∂Q_L \ U`. In each step the excluded region `V` is open and preconnected,
reaches outside the closed cube, and meets `∂Q_L` only inside `U`.

1. `jump_inclusion_eq_patch`: `D₁ = D₂` over an unknown core `B(0, R₁)`.
2. `backgroundTransfer3D_patch`: the box Alessandrini identity for the two backgrounds.
3. `interiorTransfer3D_patch`: the same for the two conductivities inside the inclusion.
4. `jump_const_le_patch`: `k₁ ≤ k₂` for the two jump constants.

The full-data proofs apply Runge approximation to functions that already have zero trace in steps
2-4, so only the approximants change; step 1 uses the zero-trace singular solution of
`IsakovPatchExclusion3D`. No clearance between the inclusions and `∂Q_L` is assumed.

## Attribution

As in the four files above; the patch versions and the Lean proofs are ours.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PatchJumpRecovery3D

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

open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.JumpConstantRecovery3D
open MathlibExt.Analysis.Scattering.IsakovTopology3D (outerComp outerComp_comm)
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
  (openBox3 isOpen_openBox3 openBox3_subset)
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D
open MathlibExt.Analysis.Scattering.PatchRungeApprox3D
open MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Section 1: the inclusion -/

section Inclusion

variable {R₁ : ℝ}

/-- One direction of the exposed-point step: an exposed point of `D₁ ∪ B(0,R₁)` outside
`D̄₂ ∪ B̄(0,R₁)` contradicts equal patch data (exposed point inside `Ω`). -/
theorem not_exposed_withCore_patch {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ U V : Set R3} {p : R3} (hR₁ : 0 < R₁) (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ openBox3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₁ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hone₁ : ∀ x, x ∉ D₁ → R₁ ≤ ‖x‖ → γ₁ x = 1) (hone₂ : ∀ x, x ∉ D₂ → R₁ ≤ ‖x‖ → γ₂ x = 1)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hVU : V ∩ bdryCube3 L ⊆ U)
    (hGV : outerComp Ω (withCore D₁ R₁) (withCore D₂ R₁) p ⊆ V)
    (hVD : Disjoint V (withCore D₁ R₁ ∪ withCore D₂ R₁))
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier (withCore D₁ R₁))
    (hx₀Ω : x₀ ∈ Ω)
    (hG : x₀ ∈ closure (outerComp Ω (withCore D₁ R₁) (withCore D₂ R₁) p)) :
    x₀ ∈ closure (withCore D₂ R₁) := by
  by_contra hn
  have hxB : x₀ ∉ closedBall (0 : R3) R₁ := fun h => hn (by
    rw [closure_withCore D₂ hR₁]; exact Or.inr h)
  have hxF : x₀ ∈ frontier D₁ := frontier_withCore_subset hR₁ hx₀ hxB
  obtain ⟨r, hr, δ, hδ, σ, hσ, hj⟩ := hjump₁ x₀ hxF
  obtain ⟨κ, r₀, hκ, hc⟩ := hcork₁ x₀ hxF
  have hxn : R₁ < ‖x₀‖ := by simpa [mem_closedBall, dist_zero_right] using hxB
  set r' := min r (‖x₀‖ - R₁) with hr'
  have hr'0 : 0 < r' := lt_min hr (by linarith)
  have hj' : ∀ x ∈ withCore D₁ R₁ ∩ ball x₀ r', δ ≤ σ * (γ₁ x - 1) := by
    rintro x ⟨hxD | hxb, hxr⟩
    · exact hj x ⟨hxD, ball_subset_ball (min_le_left _ _) hxr⟩
    · exfalso
      have h1 : ‖x‖ < R₁ := by simpa using hxb
      have h2 : dist x x₀ < ‖x₀‖ - R₁ := lt_of_lt_of_le (mem_ball.mp hxr) (min_le_right _ _)
      have h3 : ‖x₀‖ ≤ ‖x‖ + dist x x₀ := by
        rw [dist_eq_norm]
        calc ‖x₀‖ = ‖x - (x - x₀)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - x₀‖ := norm_sub_le _ _
      linarith
  have hone₁' : ∀ x, x ∉ withCore D₁ R₁ → γ₁ x = 1 := fun x hx =>
    hone₁ x (fun h => hx (Or.inl h)) (by
      have : x ∉ ball (0 : R3) R₁ := fun h => hx (Or.inr h)
      simpa using this)
  have hone₂' : ∀ x, x ∉ withCore D₂ R₁ → γ₂ x = 1 := fun x hx =>
    hone₂ x (fun h => hx (Or.inl h)) (by
      have : x ∉ ball (0 : R3) R₁ := fun h => hx (Or.inr h)
      simpa using this)
  have hrunge₂ := patchRungeApprox_of_one hL hc_min hE₂ hVU hVo hVc hVout
    (isoMat3_eq_one_on hone₂' (hVD.mono_right subset_union_right))
  exact isakov_not_exposed_patch hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hΩ
    (hΩbox.trans (openBox3_subset L))
    (union_subset hD₁Ω hBΩ) (union_subset hD₂Ω hBΩ) (hD₁m.union measurableSet_ball)
    (hD₂m.union measurableSet_ball) hone₁' hone₂' hGV hVD
    hrunge₂ hdtn hx₀ (hΩbox hx₀Ω) hG hn hκ (corkscrew_withCore hc) hr'0 hδ hσ hj'

/-- **`D₁ = D₂` from patch data, over an unknown background core.** The hypotheses of
`jump_inclusion_eq_of_background` with `Ω` in the open cube (the inclusions may touch `∂Q_L`), a
region `V` that contains the outer component, misses the inclusions and the core, reaches outside
the closed cube and meets `∂Q_L` only in `U`, and equal pairings for boundary values vanishing on
`∂Q_L \ U`. -/
theorem jump_inclusion_eq_patch {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ U V : Set R3} {p : R3} (hR₁ : 0 < R₁) (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ openBox3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₁ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hsep₁ : Disjoint (closure D₁) (closedBall 0 R₁))
    (hsep₂ : Disjoint (closure D₂) (closedBall 0 R₁))
    (hconn₁ : IsPreconnected (Ω \ (closure D₁ ∪ closedBall 0 R₁)))
    (hconn₂ : IsPreconnected (Ω \ (closure D₂ ∪ closedBall 0 R₁)))
    (hp : p ∈ Ω) (hpc : p ∉ closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁)
    (hone₁ : ∀ x, x ∉ D₁ → R₁ ≤ ‖x‖ → γ₁ x = 1) (hone₂ : ∀ x, x ∉ D₂ → R₁ ≤ ‖x‖ → γ₂ x = 1)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hVU : V ∩ bdryCube3 L ⊆ U)
    (hGV : outerComp Ω (withCore D₁ R₁) (withCore D₂ R₁) p ⊆ V)
    (hVD : Disjoint V (withCore D₁ R₁ ∪ withCore D₂ R₁))
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂) : D₁ = D₂ := by
  have hp' : p ∈ Ω \ (closure (withCore D₁ R₁) ∪ closure (withCore D₂ R₁)) := by
    refine ⟨hp, fun h => hpc ?_⟩
    rw [closure_withCore D₁ hR₁, closure_withCore D₂ hR₁] at h
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have heq : withCore D₁ R₁ = withCore D₂ R₁ := by
    refine isakov_eq_of_regular_mem hΩ (union_subset hD₁Ω hBΩ) (union_subset hD₂Ω hBΩ)
      (regular_withCore hR₁ hreg₁ hsep₁) (regular_withCore hR₁ hreg₂ hsep₂)
      (by rwa [closure_withCore D₁ hR₁]) (by rwa [closure_withCore D₂ hR₁]) hp' ?_ ?_
    · intro x₀ hx₀ hO hG
      exact not_exposed_withCore_patch hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hR₁ hΩ hΩbox hD₁Ω hD₂Ω hBΩ
        hD₁m hD₂m hone₁ hone₂ hjump₁ hcork₁ hVo hVc hVout hVU hGV hVD hdtn hx₀
        hO hG
    · intro x₀ hx₀ hO hG
      rw [outerComp_comm] at hG hGV
      exact not_exposed_withCore_patch hL hc_min hm₂ hm₁ hb₂ hb₁ hE₂ hE₁ hR₁ hΩ hΩbox hD₂Ω hD₁Ω hBΩ
        hD₂m hD₁m hone₂ hone₁ hjump₂ hcork₂ hVo hVc hVout hVU
        hGV (by rwa [union_comm]) (fun g h hg hh hgU hhU => (hdtn g h hg hh hgU hhU).symm)
        hx₀ hO hG
  ext x
  constructor
  · intro hx
    have h2 : x ∈ withCore D₂ R₁ := heq ▸ (Or.inl hx : x ∈ withCore D₁ R₁)
    rcases h2 with h | h
    · exact h
    · exact (disjoint_left.mp hsep₁ (subset_closure hx) (ball_subset_closedBall h)).elim
  · intro hx
    have h1 : x ∈ withCore D₁ R₁ := heq ▸ (Or.inl hx : x ∈ withCore D₂ R₁)
    rcases h1 with h | h
    · exact h
    · exact (disjoint_left.mp hsep₂ (subset_closure hx) (ball_subset_closedBall h)).elim

end Inclusion

/-! ## Section 2: the background -/

/-- Equal patch data give the Alessandrini identity for lifts of patch data. -/
theorem alessandrini_patch {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)) {U : Set R3}
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂)
    {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (h₁ : VanishesOnBdryOutside3D L U g₁) (h₂ : VanishesOnBdryOutside3D L U g₂) :
    h1AnisoBilin L (fun x => isoMat3 γ₁ x - isoMat3 γ₂ x)
      (weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL g₂ (hg₂.of_le (by norm_num))))
      (weakAnisoDirichletLiftMeas hL hc_min hE₁ (embH1 L hL g₁ (hg₁.of_le (by norm_num)))) = 0 := by
  rw [← weak_aniso_alessandrini_H1_meas, hdtn g₁ g₂ hg₁ hg₂ h₁ h₂, sub_self]

/-- **The background transfer from patch data** (`backgroundTransfer3D` with `V ∩ ∂Q_L ⊆ U` and
pairings known only for boundary values vanishing on `∂Q_L \ U`). -/
theorem backgroundTransfer3D_patch {L c_min C_max R R₁ R₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ β₁ β₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)) {U V : Set R3}
    (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂) (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hR₁0 : 0 < R₁) (hRR₁ : R < R₁) (hR₁₂ : R₁ < R₂) (hR₂L : R₂ < L / 2)
    (hγβ₁ : ∀ x, ‖x‖ < R₂ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, ‖x‖ < R₂ → γ₂ x = β₂ x)
    (hββ : ∀ x, R < ‖x‖ → β₁ x = β₂ x) (hVU : V ∩ bdryCube3 L ⊆ U)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hV₁ : ∀ x ∈ V, γ₁ x = 1) (hV₂ : ∀ x ∈ V, γ₂ x = 1)
    (hshell : ball 0 R₂ \ closedBall 0 R₁ ⊆ V)
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂) :
    HabermanBoxAlessandriniZero L hL β₁ β₂ := by
  intro v₁ v₂ hv₁ hv₂
  obtain ⟨M, hc⟩ := exists_isCut_shellBump hR₁0 hR₁₂
  set χ := shellBump hR₁0 hR₁₂ with hχ
  have hχb : VanishesBoxBdryR L χ := vanishes_shellBump hR₁0 hR₁₂ hR₂L
  have hgrad : ∀ x, x ∉ V → gradVec χ x = 0 := fun x hx =>
    gradVec_shellBump hR₁0 hR₁₂ fun hs => hx (hshell hs)
  have hχγ : ∀ {γ β : R3 → ℝ}, (∀ x, ‖x‖ < R₂ → γ x = β x) → ∀ x, χ x * γ x = χ x * β x := by
    intro γ β hγβ x
    by_cases hx : ‖x‖ < R₂
    · rw [hγβ x hx]
    · rw [hχ, shellBump_eq_zero hR₁0 hR₁₂ (not_lt.mp hx), zero_mul, zero_mul]
  have hw₁ : IsHarmonicOffSet hL (isoMat3 γ₁) V (cutH1 hc v₁) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₁ x) hv₁
  have hw₂ : IsHarmonicOffSet hL (isoMat3 γ₂) V (cutH1 hc v₂) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₂ x) hv₂
  have htr : ∀ v : H1Box3 L, cutH1 hc v ∈ H10Box3 L hL := fun v =>
    cutH1_mem_H10Box3_of_vanishes hc hL hχb v
  have hA : ∀ {γ : R3 → ℝ}, (∀ x ∈ V, γ x = 1) →
      ∀ᵐ x ∂(μBox3 L), x ∈ V → isoMat3 γ x = 1 := fun hγ =>
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hγ x hx, one_smul]
  have hRu₁ := patchRungeApprox_of_one hL hc_min hE₁ hVU hVo hVc hVout (hA hV₁)
  have hRu₂ := patchRungeApprox_of_one hL hc_min hE₂ hVU hVo hVc hVout (hA hV₂)
  have hbox : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  set T := boxSetND b3 L \ V with hTdef
  have hTsub : T ⊆ boxSetND b3 L := sdiff_subset
  have hTm : MeasurableSet T := hbox.diff hVo.measurableSet
  have hK : ∀ x, |γ₁ x - γ₂ x| ≤ C_max - c_min := fun x =>
    abs_sub_le_iff.mpr ⟨by linarith [(hb₁ x).2, (hb₂ x).1], by linarith [(hb₁ x).1, (hb₂ x).2]⟩
  -- the limit: `∫_T (γ₁ - γ₂) ∇w₂·∇w₁ = 0`
  have hlim : ∫ x in T, (γ₁ x - γ₂ x) *
      ⟪gradProjCLM ((cutH1 hc v₂ : H1Ambient L) x), gradProjCLM ((cutH1 hc v₁ : H1Ambient L) x)⟫ =
      0 := by
    refine integral_eq_zero_of_approx hTsub (hm₁.sub hm₂).aestronglyMeasurable hK _ _ ?_
    intro ε hε
    obtain ⟨g₂, hg₂, hgU₂, h₂⟩ := hRu₂ _ (htr v₂) hw₂ ε hε
    obtain ⟨g₁, hg₁, hgU₁, h₁⟩ := hRu₁ _ (htr v₁) hw₁ ε hε
    refine ⟨_, _, h₂, h₁, ?_⟩
    have hz := alessandrini_patch hL hc_min hE₁ hE₂ hdtn hg₁ hg₂ hgU₁ hgU₂
    rw [isoMat3_sub, h1AnisoBilin_isoMat3] at hz
    rw [← hz, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbox hTsub fun x hx => ?_]
    · refine setIntegral_congr_fun hTm fun x _ => ?_
      simp only [gradDot_eq_inner, Pi.sub_apply]
    · have hxV : x ∈ V := by
        by_contra h; exact hx.2 ⟨hx.1, h⟩
      simp [hV₁ x hxV, hV₂ x hxV]
  rw [isoMat3_sub, h1AnisoBilin_isoMat3,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbox hTsub fun x hx => ?_]
  · rw [← hlim]
    refine setIntegral_congr_ae hTm ?_
    filter_upwards [(ae_restrict_iff' hbox).mp (cutH1_ae hc v₁),
      (ae_restrict_iff' hbox).mp (cutH1_ae hc v₂)] with x h1 h2 hxT
    have hxV : x ∉ V := hxT.2
    rw [h1 hxT.1, h2 hxT.1, gradProj_cutVec (hgrad x hxV), gradProj_cutVec (hgrad x hxV),
      inner_smul_left, inner_smul_right, gradDot_eq_inner]
    by_cases hxR : ‖x‖ < R₂
    · have hxR₁ : ‖x‖ ≤ R₁ := by
        by_contra h
        exact hxV (hshell ⟨mem_ball_zero_iff.mpr hxR, fun hc' =>
          h (mem_closedBall_zero_iff.mp hc')⟩)
      rw [hχ, shellBump_eq_one hR₁0 hR₁₂ hxR₁, hγβ₁ x hxR, hγβ₂ x hxR]
      simp
    · rw [hχ, shellBump_eq_zero hR₁0 hR₁₂ (not_lt.mp hxR), hββ x (by linarith)]
      simp
  · have hxV : x ∈ V := by
      by_contra h; exact hx.2 ⟨hx.1, h⟩
    have : β₁ x = β₂ x := by
      by_cases hxR : ‖x‖ < R₂
      · rw [← hγβ₁ x hxR, ← hγβ₂ x hxR, hV₁ x hxV, hV₂ x hxV]
      · exact hββ x (by linarith)
    simp [this]

/-! ## Section 3: the interior -/

section Interior

variable {c : R3} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂)

include h0 h in
/-- **The interior transfer from patch data** (`interiorTransfer3D` with `V ∩ ∂Q_L ⊆ U` and
pairings known only for boundary values vanishing on `∂Q_L \ U`). -/
theorem interiorTransfer3D_patch {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ β₁ β₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)) {U V Vo : Set R3}
    (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hk : 0 < k) (hcL : ‖c‖ + r₂ ≤ L / 2)
    (hγβ₁ : ∀ x, dist x c < r₂ → γ₁ x = k * β₁ x) (hγβ₂ : ∀ x, dist x c < r₂ → γ₂ x = k * β₂ x)
    (hββ : ∀ x, r₁ ≤ dist x c → β₁ x = β₂ x)
    (hVU : V ∩ bdryCube3 L ⊆ U) (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hVo₁ : ∀ x ∈ Vo, γ₁ x = 1) (hVo₂ : ∀ x ∈ Vo, γ₂ x = 1)
    (hV₁ : ∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → γ₁ x = k)
    (hV₂ : ∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → γ₂ x = k)
    (hshell : ball c r₂ \ closedBall c r₁ ⊆ V)
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂) :
    HabermanBoxAlessandriniZero L hL β₁ β₂ := by
  intro v₁ v₂ hv₁ hv₂
  obtain ⟨M, hc⟩ := exists_isCut_ctrBump (c := c) h0 h
  set χ := ctrBump c h0 h with hχ
  have hχb : VanishesBoxBdryR L χ := vanishes_ctrBump h0 h hcL
  have hgrad : ∀ x, x ∉ V → gradVec χ x = 0 := fun x hx =>
    gradVec_ctrBump h0 h fun hs => hx (hshell hs)
  have hχγ : ∀ {γ β : R3 → ℝ}, (∀ x, dist x c < r₂ → γ x = k * β x) →
      ∀ x, χ x * γ x = χ x * (k * β x) := by
    intro γ β hγβ x
    by_cases hx : dist x c < r₂
    · rw [hγβ x hx]
    · rw [hχ, ctrBump_eq_zero h0 h (not_lt.mp hx), zero_mul, zero_mul]
  have hw₁ : IsHarmonicOffSet hL (isoMat3 γ₁) V (cutH1 hc v₁) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₁ x)
      (isWeakHarmonicMeas_const_mul hL k hv₁)
  have hw₂ : IsHarmonicOffSet hL (isoMat3 γ₂) V (cutH1 hc v₂) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₂ x)
      (isWeakHarmonicMeas_const_mul hL k hv₂)
  have htr : ∀ v : H1Box3 L, cutH1 hc v ∈ H10Box3 L hL := fun v =>
    cutH1_mem_H10Box3_of_vanishes hc hL hχb v
  have hAo : ∀ {γ : R3 → ℝ}, (∀ x ∈ Vo, γ x = 1) →
      ∀ᵐ x ∂(μBox3 L), x ∈ Vo → isoMat3 γ x = 1 := fun hγ =>
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hγ x hx, one_smul]
  have hAk : ∀ {γ : R3 → ℝ}, (∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → γ x = k) →
      ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → isoMat3 γ x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    fun hγ => (ae_restrict_of_ae hγ).mono fun x hx hxV hxo => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hx hxV hxo]
  have hRu₁ := patchRungeApprox_across hL hc_min hk.ne' hE₁ hVU hV hVc hVo hVoc hVoV hVout
    (hAo hVo₁) (hAk hV₁)
  have hRu₂ := patchRungeApprox_across hL hc_min hk.ne' hE₂ hVU hV hVc hVo hVoc hVoV hVout
    (hAo hVo₂) (hAk hV₂)
  have hbox : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  set T := boxSetND b3 L \ V with hTdef
  have hTsub : T ⊆ boxSetND b3 L := sdiff_subset
  have hTm : MeasurableSet T := hbox.diff hV.measurableSet
  have hK : ∀ x, |γ₁ x - γ₂ x| ≤ C_max - c_min := fun x =>
    abs_sub_le_iff.mpr ⟨by linarith [(hb₁ x).2, (hb₂ x).1], by linarith [(hb₁ x).1, (hb₂ x).2]⟩
  -- on `V`, `γ₁ = γ₂` a.e., hence `β₁ = β₂` a.e.
  have hγV : ∀ᵐ x ∂volume, x ∈ V → γ₁ x = γ₂ x := by
    filter_upwards [hV₁, hV₂] with x h1 h2 hxV
    by_cases hxo : x ∈ Vo
    · rw [hVo₁ x hxo, hVo₂ x hxo]
    · rw [h1 hxV hxo, h2 hxV hxo]
  have hβV : ∀ᵐ x ∂volume, x ∈ V → β₁ x = β₂ x := by
    filter_upwards [hγV] with x hx hxV
    by_cases hxc : dist x c < r₂
    · have := hx hxV
      rw [hγβ₁ x hxc, hγβ₂ x hxc] at this
      exact mul_left_cancel₀ hk.ne' this
    · exact hββ x (by linarith [not_lt.mp hxc])
  -- the limit: `∫_T (γ₁ - γ₂) ∇w₂·∇w₁ = 0`
  have hlim : ∫ x in T, (γ₁ x - γ₂ x) *
      ⟪gradProjCLM ((cutH1 hc v₂ : H1Ambient L) x), gradProjCLM ((cutH1 hc v₁ : H1Ambient L) x)⟫ =
      0 := by
    refine integral_eq_zero_of_approx hTsub (hm₁.sub hm₂).aestronglyMeasurable hK _ _ ?_
    intro ε hε
    obtain ⟨g₂, hg₂, hgU₂, h₂⟩ := hRu₂ _ (htr v₂) hw₂ ε hε
    obtain ⟨g₁, hg₁, hgU₁, h₁⟩ := hRu₁ _ (htr v₁) hw₁ ε hε
    refine ⟨_, _, h₂, h₁, ?_⟩
    have hz := alessandrini_patch hL hc_min hE₁ hE₂ hdtn hg₁ hg₂ hgU₁ hgU₂
    rw [isoMat3_sub, h1AnisoBilin_isoMat3] at hz
    rw [← hz, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hbox.nullMeasurableSet hTsub ?_]
    · refine setIntegral_congr_fun hTm fun x _ => ?_
      simp only [gradDot_eq_inner, Pi.sub_apply]
    · filter_upwards [hγV] with x hx hxd
      have hxV : x ∈ V := by
        by_contra h; exact hxd.2 ⟨hxd.1, h⟩
      simp [hx hxV]
  -- assembly: `k ∫_T (β₁ - β₂) ∇v₂·∇v₁ = ∫_T (γ₁ - γ₂) ∇w₂·∇w₁ = 0`
  have hT0 : ∫ x in T, (β₁ x - β₂ x) * gradDot v₂ v₁ x = 0 := by
    have hkT : k * ∫ x in T, (β₁ x - β₂ x) * gradDot v₂ v₁ x = 0 := by
      rw [← integral_const_mul, ← hlim]
      refine setIntegral_congr_ae hTm ?_
      filter_upwards [(ae_restrict_iff' hbox).mp (cutH1_ae hc v₁),
        (ae_restrict_iff' hbox).mp (cutH1_ae hc v₂)] with x h1 h2 hxT
      have hxV : x ∉ V := hxT.2
      rw [h1 hxT.1, h2 hxT.1, gradProj_cutVec (hgrad x hxV), gradProj_cutVec (hgrad x hxV),
        inner_smul_left, inner_smul_right, gradDot_eq_inner]
      by_cases hxR : dist x c < r₂
      · have hxR₁ : dist x c ≤ r₁ := by
          by_contra hn
          exact hxV (hshell ⟨mem_ball.mpr hxR, fun hc' => hn (mem_closedBall.mp hc')⟩)
        rw [hχ, ctrBump_eq_one h0 h hxR₁, hγβ₁ x hxR, hγβ₂ x hxR]
        simp only [RCLike.conj_to_real, one_mul]
        ring
      · rw [hχ, ctrBump_eq_zero h0 h (not_lt.mp hxR), hββ x (by linarith [not_lt.mp hxR])]
        simp
    exact (mul_eq_zero.mp hkT).resolve_left hk.ne'
  rw [isoMat3_sub, h1AnisoBilin_isoMat3,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hbox.nullMeasurableSet hTsub ?_]
  · exact hT0
  · filter_upwards [hβV] with x hx hxd
    have hxV : x ∈ V := by
      by_contra hn; exact hxd.2 ⟨hxd.1, hn⟩
    simp [hx hxV]

end Interior

/-! ## Section 4: the jump constant -/

/-- **The jump constant from patch data** (`jump_const_le` with `V ∩ ∂Q_L ⊆ U` and pairings known
only for boundary values vanishing on `∂Q_L \ U`). -/
theorem jump_const_le_patch {L c_min C_max k₁ k₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {U V Vo C : Set R3} (hVU : V ∩ bdryCube3 L ⊆ U) (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVo : IsOpen Vo) (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V)
    (hVout : (Vo \ closedBox3 L).Nonempty)
    (hVo1 : ∀ x ∈ Vo, γ₁ x = 1 ∧ γ₂ x = 1) (hC : ∀ x ∈ C, γ₁ x = k₁ ∧ γ₂ x = k₂)
    (hVC : ∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → x ∈ C)
    {z : R3} {s : ℝ} (hs : 0 < s) (hzC : ball z (4 * s) ⊆ C)
    (hzopen : ball z (4 * s) ⊆ openBox3 L) (hann : ball z (4 * s) \ closedBall z s ⊆ V)
    (hhole : Disjoint (ball z s) V)
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂) :
    k₁ ≤ k₂ := by
  have hzbox : ball z (4 * s) ⊆ boxSetND b3 L := hzopen.trans (openBox3_subset L)
  by_contra hlt
  push Not at hlt
  have hzz : z ∈ C := hzC (mem_ball_self (by positivity))
  have hk₁ : 0 < k₁ := (hC z hzz).1 ▸ hc_min.trans_le (hb₁ z).1
  have hk₂ : 0 < k₂ := (hC z hzz).2 ▸ hc_min.trans_le (hb₂ z).1
  have hBm : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  -- the localized potential
  set φ := locPot z hs with hφdef
  have hφ : ContDiff ℝ 2 φ := contDiff_locPot z hs
  set v := embH1 L hL φ (hφ.of_le (by norm_num)) with hvdef
  have htr : v ∈ H10Box3 L hL := by
    have hz : ∀ x ∈ bdryCube3 L, φ x = 0 := fun x hx => by
      have h1 : 4 * s ≤ dist x z := by
        by_contra hn
        exact not_mem_openBox3_of_bdry hx (hzopen (mem_ball.mpr (not_le.mp hn)))
      exact (locPot_eventuallyEq_zero z hs (by linarith)).eq_of_nhds
    exact embH1_mem_H10Box3 hL hφ fun j y hy =>
      ⟨hz _ (boxPoint_mem_bdryCube3 j (abs_of_pos (by linarith)) hy),
        hz _ (boxPoint_mem_bdryCube3 j (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]) hy)⟩
  have hjet : ∀ᵐ x ∂(μBox3 L), v.1 x = jet4 φ x := embH1_ae hL (hφ.of_le (by norm_num))
  have hjet' : ∀ᵐ x ∂volume, x ∈ boxSetND b3 L → v.1 x = jet4 φ x :=
    (ae_restrict_iff' hBm).mp hjet
  have hgfar : ∀ x, 4 * s ≤ dist x z → gradProjCLM (jet4 φ x) = 0 := fun x hx => by
    have h0 := gradVec_locPot_far z hs (x := x) (by linarith)
    ext i; rw [gradProjCLM_jet4, h0]; rfl
  have hin : ∀ x, x ∉ V → dist x z < 4 * s → dist x z ≤ s := fun x hxV hx => by
    by_contra h; push Not at h
    exact hxV (hann ⟨mem_ball.mpr hx, fun h' => by rw [mem_closedBall] at h'; linarith⟩)
  -- `v` is `γ₂`-harmonic off `V`
  have hharm : IsHarmonicOffSet hL (isoMat3 γ₂) V v := by
    intro e he he0
    have hk : h1AnisoBilin L (isoMat3 γ₂) v e = k₂ * h1AnisoBilin L (isoMat3 fun _ => 1) v e := by
      rw [h1AnisoBilin_isoMat3, h1AnisoBilin_isoMat3, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [he0, hjet] with x hx hxj
      by_cases hxV : x ∈ V
      · simp [gradDot_eq_inner, hx hxV]
      · by_cases hd : dist x z < 4 * s
        · have hxC : x ∈ C := hzC (mem_ball.mpr (by linarith [hin x hxV hd]))
          simp only [(hC x hxC).2]; ring
        · simp [gradDot_eq_inner, hxj, hgfar x (not_lt.mp hd)]
    rw [hk, h1AnisoBilin_embH1_eq_neg_div hL one_pos (contDiff_isoMat3 contDiff_const)
      (isAnisoElliptic_one le_rfl le_rfl) hφ he, neg_eq_zero.mpr, mul_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he0] with x hx
    by_cases hxV : x ∈ V
    · simp [hx hxV]
    · have hcase : dist x z < 2 * s ∨ 3 * s < dist x z := by
        by_cases hd : dist x z < 4 * s
        · exact Or.inl (by linarith [hin x hxV hd])
        · exact Or.inr (by linarith [not_lt.mp hd])
      simp [hφdef, divAnisoOpR_locPot z hs hcase]
  -- Runge across the jump on `V`
  have hAo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → isoMat3 γ₂ x = 1 :=
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, (hVo1 x hx).2, one_smul]
  have hAk : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo →
      isoMat3 γ₂ x = k₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    (ae_restrict_of_ae hVC).mono fun x hx hxV hxo => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, (hC x (hx hxV hxo)).2]
  have happ := patchRungeApprox_across hL hc_min hk₂.ne' hE₂ hVU hV hVc hVo hVoc hVoV hVout hAo hAk
    v htr hharm
  -- weights
  have hCpos : 0 < C_max := hc_min.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  have hdiffb : ∀ x, |γ₁ x - γ₂ x| ≤ C_max := fun x => by
    rw [abs_le]; constructor <;> linarith [hb₁ x, hb₂ x]
  have hratiob : ∀ x, |-(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))| ≤ C_max / c_min * C_max := fun x => by
    have hg1 : 0 < γ₁ x := hc_min.trans_le (hb₁ x).1
    rw [abs_neg, abs_mul, abs_of_pos (div_pos (hc_min.trans_le (hb₂ x).1) hg1)]
    refine mul_le_mul ?_ (hdiffb x) (abs_nonneg _) (by positivity)
    rw [div_le_div_iff₀ hg1 hc_min]
    nlinarith [hb₁ x, hb₂ x]
  have hratiob' : ∀ x, ‖γ₂ x / γ₁ x * (γ₁ x - γ₂ x)‖ ≤ C_max / c_min * C_max := fun x => by
    rw [Real.norm_eq_abs, ← abs_neg]; exact hratiob x
  have hWm : AEStronglyMeasurable (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) volume :=
    ((hm₂.div hm₁).mul (hm₁.sub hm₂)).aestronglyMeasurable
  set T := boxSetND b3 L \ V with hTdef
  have hTbox : T ⊆ boxSetND b3 L := sdiff_subset
  have hμT : volume.restrict T ≤ μBox3 L := Measure.restrict_mono hTbox le_rfl
  -- `w ≥ 0` on `V`
  have hWV : ∀ᵐ x ∂volume, x ∈ V → 0 ≤ γ₂ x / γ₁ x * (γ₁ x - γ₂ x) := by
    filter_upwards [hVC] with x hx hxV
    by_cases hxo : x ∈ Vo
    · rw [(hVo1 x hxo).1, (hVo1 x hxo).2]; simp
    · rw [(hC x (hx hxV hxo)).1, (hC x (hx hxV hxo)).2]
      exact mul_nonneg (div_pos hk₂ hk₁).le (sub_nonneg.mpr hlt.le)
  -- the monotonicity inequality off `V`, passed to `v`
  have hnn : 0 ≤ ∫ x in T, -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    refine nonneg_of_approx (w := fun x => -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))) hTbox subset_rfl
      hWm.neg.restrict hratiob v.1 fun ε hε => ?_
    obtain ⟨g, hg, hgU, hgε⟩ := happ ε hε
    refine ⟨_, hgε, ?_⟩
    beta_reduce
    set u := weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL g (hg.of_le (by norm_num)))
    have hneg := lift_mono_neg hL hc_min hE₁ hE₂ hm₁.aestronglyMeasurable
      hm₂.aestronglyMeasurable hb₁ hb₂ _ (hdtn g g hg hg hgU hgU)
    have hF : IntegrableOn (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (u.1 x)‖ ^ 2)
        (boxSetND b3 L) :=
      (integrable_norm_gradProj_sq u.1).bdd_mul hWm.restrict (Eventually.of_forall hratiob')
    have hsplit := integral_inter_add_sdiff hV.measurableSet hF
    have hVpos : 0 ≤ ∫ x in boxSetND b3 L ∩ V,
        γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (u.1 x)‖ ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (hBm.inter hV.measurableSet), ae_restrict_of_ae hWV]
        with x hx hxw
      exact mul_nonneg (hxw hx.2) (by positivity)
    simp only [neg_mul, integral_neg]
    linarith
  -- the energy of `v` off `V` is positive
  set c₀ := k₂ / k₁ * (k₁ - k₂) with hc₀
  have hc₀pos : 0 < c₀ := mul_pos (div_pos hk₂ hk₁) (sub_pos.mpr hlt)
  have hballT : ball z s ⊆ T := fun x hx =>
    ⟨hzbox (ball_subset_ball (by linarith) hx), Set.disjoint_left.mp hhole hx⟩
  have hGint : IntegrableOn (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2)
      T :=
    ((integrable_norm_gradProj_sq v.1).mono_measure hμT).bdd_mul hWm.restrict
      (Eventually.of_forall hratiob')
  have hG0 : 0 ≤ᵐ[volume.restrict T]
      fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (hBm.diff hV.measurableSet), ae_restrict_of_ae hjet']
      with x hx hxj
    by_cases hd : dist x z < 4 * s
    · have hxC : x ∈ C := hzC (mem_ball.mpr (by linarith [hin x hx.2 hd]))
      rw [Pi.zero_apply, (hC x hxC).1, (hC x hxC).2]
      exact mul_nonneg (mul_nonneg (div_pos hk₂ hk₁).le (sub_nonneg.mpr hlt.le)) (by positivity)
    · simp [hxj hx.1, hgfar x (not_lt.mp hd)]
  have hball_eq : ∫ x in ball z s, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 =
      ∫ x in ball z s, c₀ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [hjet'] with x hxj hx
    have hxC : x ∈ C := hzC (ball_subset_ball (by linarith) hx)
    have hd : dist x z < 2 * s := by rw [mem_ball] at hx; linarith
    rw [hxj (hballT hx).1, (hC x hxC).1, (hC x hxC).2, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    have hgv := gradVec_locPot_near z hs hd
    rw [← hφdef] at hgv
    simp only [gradProjCLM_jet4, hgv]
    simp [hc₀]
  have hvol : 0 < volume.real (ball z s) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hs).ne' measure_ball_lt_top.ne
  have hpos : 0 < ∫ x in T, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    calc (0 : ℝ) < volume.real (ball z s) * c₀ := mul_pos hvol hc₀pos
      _ = ∫ x in ball z s, c₀ := by rw [setIntegral_const, smul_eq_mul]
      _ = _ := hball_eq.symm
      _ ≤ _ := setIntegral_mono_set hGint hG0 (Eventually.of_forall hballT)
  simp only [neg_mul, integral_neg] at hnn
  linarith

end MathlibExt.Analysis.Scattering.PatchJumpRecovery3D
