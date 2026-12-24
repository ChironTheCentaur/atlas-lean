/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanW13Assembly3D
public import MathlibExt.Analysis.Scattering.IsakovJumpUniquenessOuter3D

/-!
# AH97b: a rough `W^{1,3}` background and an unknown jump inclusion, in 3D (rung 1)

Fusion of AH93 (`HabermanW13Assembly3D.haberman_w13_calderon_3D`, Haberman's `W^{1,3}` theorem,
#1120) and AH86 (`IsakovJumpUniqueness3D`, Isakov's jump-inclusion theorem, #1073).

## The model

On the cube `Q_L` the conductivity is `γ_j = β_j` off an inclusion `D_j`, where the background
`β_j` is a Haberman conductivity (`HabConductivityW13`: `W^{1,3}`, bounded above and below,
`β_j = 1` for `‖x‖ > R`), and `γ_j` jumps across `∂D_j` (fixed sign near every boundary point).
The inclusions stay away from the rough core: `D̄_j ∩ B(0, R₂) = ∅` with `R < R₁ < R₂ < L/2`.
Neither the backgrounds, nor the inclusions, nor the values of `γ_j` inside `D_j` are known.

## Results

1. **`jump_inclusion_eq_of_background` (no named hypotheses).** Equal weak `H¹` DtN maps force
   `D₁ = D₂`, for ANY bounded measurable backgrounds that equal `1` for `‖x‖ ≥ R₁` (the `W^{1,3}`
   condition is not needed for this step). Isakov's argument is run on `D_j' = D_j ∪ B(0, R₁)`:
   an exposed boundary point of `D₁'` outside `D̄₂'` lies on `∂D₁` away from the core, where
   `γ₂ = 1` and the jump of `γ₁` is felt by the singular solution of `γ₂`.
2. **`haberman_w13_calderon_3D_of_boxZero` (no named hypotheses).** Haberman's theorem from the
   box Alessandrini identity `HabermanBoxAlessandriniZero L β₁ β₂` in place of equal DtN data
   (the AH93 chain only used the DtN data to get that identity).
3. **`rough_jump_calderon_3D_of_transfer` (ONE named hypothesis).** `D₁ = D₂` and `β₁ = β₂` a.e.,
   hence `γ₁ = γ₂` a.e. off the inclusion, assuming `BackgroundTransfer3D`: equal DtN data of the
   full conductivities give the box Alessandrini identity for the backgrounds.

## The hypothesis `BackgroundTransfer3D` (proved in rung 2)

A general statement, not an assumption about the data at hand: for bounded measurable `γ_j`, if
`γ_j = β_j` on `B(0, R₂)`, `β₁ = β₂` for `‖x‖ > R`, `γ_j = 1` on an open preconnected `V` that
reaches outside the closed cube and contains the shell `B(0,R₂) \ B̄(0,R₁)`, then equal weak DtN
maps of `γ₁, γ₂` give `HabermanBoxAlessandriniZero L β₁ β₂`. It is PROVED in
`BackgroundTransfer3D.backgroundTransfer3D` (cut-off `χ`, Runge approximation on `Q_L \ V`,
limit), which also states the fused theorem with no named hypothesis
(`BackgroundTransfer3D.rough_jump_calderon_3D`). The inclusion contributes nothing because
`χ u_j = 0` there, so the inclusion values need not be equal or known.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D

open MeasureTheory Filter Topology Metric Set
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D (HabermanBoxAlessandriniZero)
open MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Assembly3D
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.IsakovTopology3D
  (outerComp outerComp_comm isakov_eq_of_regular isPreconnected_shell)
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Part 1: Haberman's theorem from the box Alessandrini identity -/

section Haberman

variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **Haberman's `W^{1,3}` uniqueness from the box Alessandrini identity (no named
hypotheses).** As `haberman_w13_calderon_3D`, with `HabermanBoxAlessandriniZero L β₁ β₂` (every
pair of weakly `β_j`-harmonic `u_j ∈ H¹(Q_L)` has `∫_Q (β₁ - β₂) ∇u₂ · ∇u₁ = 0`) in place of equal
DtN data. -/
theorem haberman_w13_calderon_3D_of_boxZero {L : ℝ} (hL : 0 < L) (hRL : R < L / 2)
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hZ : HabermanBoxAlessandriniZero L hL β₁ β₂) :
    β₁ =ᵐ[volume] β₂ := by
  have T := habermanLogRatioTest_of_W13 hβ₁ hβ₂
  obtain ⟨M, hM⟩ := T.hM
  have hK₁ : habK c₁ C₁ ≤ habKK c₁ C₁ c₂ C₂ := le_add_of_nonneg_right (habK_nonneg c₂ C₂)
  have hK₂ : habK c₂ C₂ ≤ habKK c₁ C₁ c₂ C₂ := le_add_of_nonneg_left (habK_nonneg c₁ C₁)
  have hG₁ := habCondK hβ₁ hK₁
  have hG₂ := habCondK hβ₂ hK₂
  have hZ' : HabermanBoxAlessandriniZero L hL
      (fun x => (1 + (Real.exp (habF β₁ x) - 1)) ^ 2)
      (fun x => (1 + (Real.exp (habF β₂ x) - 1)) ^ 2) := by
    rw [sq_one_add_exp_habF hβ₁, sq_one_add_exp_habF hβ₂]; exact hZ
  have hW := habermanCollarWronskianZero_of_boxZero hL hG₁ hG₂
    (isCompact_closedBall (0 : R3) R) (closedBall_subset_box hRL) (tsupport_habA_subset hβ₁)
    (tsupport_habA_subset hβ₂) (fun x hx => by
      have hx' : R < ‖x‖ := by simpa using hx
      simp [hβ₁.habF_out x hx', hβ₂.habF_out x hx']) hZ'
  have hS := HabermanCGOGap3D.habermanCGOSolutionsX_of_compact (hasCompactSupport_habA hβ₁)
    (hasCompactSupport_habA hβ₂) hβ₁.integrable_habA hβ₂.integrable_habA
    hβ₁.integrable_norm_habA_sq hβ₂.integrable_norm_habA_sq hβ₁.memLp_habA_three
    hβ₂.memLp_habA_three
  exact haberman_w13_calderon_3D_of_memLp_three_conditional (EqualData := True) trivial T.hγ₁
    T.hγ₂ T.hf₁ T.hf₂ T.hw₁ T.hw₂ T.ha₁ T.ha₁' T.ha₂ T.ha₂' T.hm₁ T.hm₂ T.ha₁3 T.ha₂3 T.hR₁ T.hR₂
    T.hGpos T.hi₁ T.hi₂ (fun _ => HabermanBrownWronskian3D.habermanCGOModel_of_wronskian hS hW)
    (habermanAlessandriniBridge_of_density T.ha₁ T.ha₁' T.ha₂ T.ha₂'
      (HabermanTestDensity3D.habermanTestDensity_of_weakGrad
        ((memLp_two_iff_integrable_sq_norm T.ha₁.aestronglyMeasurable).2 T.ha₁')
        ((memLp_two_iff_integrable_sq_norm T.ha₂.aestronglyMeasurable).2 T.ha₂') T.hwi hM T.hwc
        T.hdw T.hwg))

end Haberman

/-! ## Part 2: Isakov's step over an unknown background core -/

section Isakov

/-- For disjoint closed sets, the interior of the union is the union of the interiors. -/
theorem interior_union_of_disjoint_closed {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) : interior (A ∪ B) = interior A ∪ interior B := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (interior_mono subset_union_left)
    (interior_mono subset_union_right))
  by_cases hxB : x ∈ B
  · have hxA : x ∉ A := disjoint_right.mp hAB hxB
    refine Or.inr (interior_maximal (t := interior (A ∪ B) ∩ Aᶜ) (fun z hz => ?_)
      (isOpen_interior.inter hA.isOpen_compl) ⟨hx, hxA⟩)
    rcases interior_subset hz.1 with h | h
    · exact (hz.2 h).elim
    · exact h
  · refine Or.inl (interior_maximal (t := interior (A ∪ B) ∩ Bᶜ) (fun z hz => ?_)
      (isOpen_interior.inter hB.isOpen_compl) ⟨hx, hxB⟩)
    rcases interior_subset hz.1 with h | h
    · exact h
    · exact (hz.2 h).elim

variable {R₁ : ℝ}

/-- The inclusion with the background core adjoined. -/
def withCore (D : Set R3) (R₁ : ℝ) : Set R3 := D ∪ ball 0 R₁

theorem closure_withCore (D : Set R3) (hR₁ : 0 < R₁) :
    closure (withCore D R₁) = closure D ∪ closedBall 0 R₁ := by
  rw [withCore, closure_union, closure_ball 0 hR₁.ne']

theorem regular_withCore {D : Set R3} (hR₁ : 0 < R₁) (hreg : interior (closure D) = D)
    (hsep : Disjoint (closure D) (closedBall 0 R₁)) :
    interior (closure (withCore D R₁)) = withCore D R₁ := by
  rw [closure_withCore D hR₁, interior_union_of_disjoint_closed isClosed_closure
    isClosed_closedBall hsep, hreg, interior_closedBall 0 hR₁.ne', withCore]

theorem frontier_withCore_subset {D : Set R3} (hR₁ : 0 < R₁) {x : R3}
    (hx : x ∈ frontier (withCore D R₁)) (hxB : x ∉ closedBall 0 R₁) : x ∈ frontier D := by
  have h := frontier_union_subset D (ball (0 : R3) R₁) hx
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact h1
  · rw [frontier_ball 0 hR₁.ne'] at h1
    exact (hxB (sphere_subset_closedBall h1)).elim

theorem corkscrew_withCore {D : Set R3} {x₀ : R3} {κ r₀ : ℝ} (h : IsCorkscrewAt D x₀ κ r₀) :
    IsCorkscrewAt (withCore D R₁) x₀ κ r₀ := by
  obtain ⟨hκ, hr₀, hc⟩ := h
  refine ⟨hκ, hr₀, fun s hs hsr => ?_⟩
  obtain ⟨z, hz, hb⟩ := hc s hs hsr
  exact ⟨z, hz, hb.trans subset_union_left⟩

/-- The region where the poles live: the component of `ℝ³ \ (D̄₁ ∪ D̄₂ ∪ B̄(0, R₁))` through `p`. -/
def coreRegion (D₁ D₂ : Set R3) (R₁ : ℝ) (p : R3) : Set R3 :=
  connectedComponentIn (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁)ᶜ p

theorem isOpen_coreRegion (D₁ D₂ : Set R3) (R₁ : ℝ) (p : R3) :
    IsOpen (coreRegion D₁ D₂ R₁ p) :=
  (((isClosed_closure.union isClosed_closure).union
    isClosed_closedBall).isOpen_compl).connectedComponentIn

theorem coreRegion_subset (D₁ D₂ : Set R3) (R₁ : ℝ) (p : R3) :
    coreRegion D₁ D₂ R₁ p ⊆ (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁)ᶜ :=
  connectedComponentIn_subset _ _

theorem coreRegion_comm (D₁ D₂ : Set R3) (R₁ : ℝ) (p : R3) :
    coreRegion D₁ D₂ R₁ p = coreRegion D₂ D₁ R₁ p := by
  simp only [coreRegion, union_comm (closure D₁) (closure D₂)]

theorem disjoint_coreRegion (D₁ D₂ : Set R3) (p : R3) :
    Disjoint (coreRegion D₁ D₂ R₁ p) (withCore D₁ R₁ ∪ withCore D₂ R₁) := by
  refine disjoint_left.mpr fun x hx hD => coreRegion_subset D₁ D₂ R₁ p hx ?_
  rcases hD with (h | h) | (h | h)
  · exact Or.inl (Or.inl (subset_closure h))
  · exact Or.inr (ball_subset_closedBall h)
  · exact Or.inl (Or.inr (subset_closure h))
  · exact Or.inr (ball_subset_closedBall h)

theorem outerComp_withCore_subset (Ω D₁ D₂ : Set R3) (hR₁ : 0 < R₁) (p : R3) :
    outerComp Ω (withCore D₁ R₁) (withCore D₂ R₁) p ⊆ coreRegion D₁ D₂ R₁ p := by
  refine connectedComponentIn_mono p (fun x hx => ?_)
  rw [closure_withCore D₁ hR₁, closure_withCore D₂ hR₁] at hx
  intro h
  refine hx.2 ?_
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)

/-- One direction of the exposed-point step: an exposed point of `D₁ ∪ B(0,R₁)` outside
`D̄₂ ∪ B̄(0,R₁)` contradicts equal DtN data. -/
theorem not_exposed_withCore {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ : Set R3} {p : R3} (hR₁ : 0 < R₁) (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₁ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hone₁ : ∀ x, x ∉ D₁ → R₁ ≤ ‖x‖ → γ₁ x = 1) (hone₂ : ∀ x, x ∉ D₂ → R₁ ≤ ‖x‖ → γ₂ x = 1)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hVc : IsPreconnected (coreRegion D₁ D₂ R₁ p))
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier (withCore D₁ R₁))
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
  have hVD := disjoint_coreRegion D₁ D₂ (R₁ := R₁) p
  have hrunge₂ := rungeOuterApprox_of_outer hL hc_min hE₂ (isOpen_coreRegion D₁ D₂ R₁ p) hVc hVout
    (isoMat3_eq_one_on hone₂' (hVD.mono_right subset_union_right))
  exact isakov_not_exposed hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hΩ hΩbox
    (union_subset hD₁Ω hBΩ) (union_subset hD₂Ω hBΩ) (hD₁m.union measurableSet_ball)
    (hD₂m.union measurableSet_ball) hone₁' hone₂' (outerComp_withCore_subset Ω D₁ D₂ hR₁ p) hVD
    hrunge₂ hdtn hx₀ hG hn hκ (corkscrew_withCore hc) hr'0 hδ hσ hj'

/-- **Isakov's step over an unknown background core (3D, weak `H¹` DtN), no named hypotheses.**
Conductivities `γ_j` measurable with values in `[c, C]`, equal to `1` off `D_j ∪ B(0, R₁)` (the
core `B(0, R₁)` carries an arbitrary unknown background), with a fixed-sign jump across `∂D_j`
and `D_j` regular open and corkscrew. The inclusions avoid the closed core, `Ω` contains the core,
`Ω \ (D̄_j ∪ B̄(0,R₁))` is preconnected, and the component of `ℝ³ \ (D̄₁ ∪ D̄₂ ∪ B̄(0,R₁))` through
`p ∈ Ω` is preconnected and reaches outside the closed cube. Then equal weak DtN maps force
`D₁ = D₂`. -/
theorem jump_inclusion_eq_of_background {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ : Set R3} {p : R3} (hR₁ : 0 < R₁) (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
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
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) : D₁ = D₂ := by
  have hVc : IsPreconnected (coreRegion D₁ D₂ R₁ p) := isPreconnected_connectedComponentIn
  have hp' : p ∈ Ω \ (closure (withCore D₁ R₁) ∪ closure (withCore D₂ R₁)) := by
    refine ⟨hp, fun h => hpc ?_⟩
    rw [closure_withCore D₁ hR₁, closure_withCore D₂ hR₁] at h
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have heq : withCore D₁ R₁ = withCore D₂ R₁ := by
    refine isakov_eq_of_regular hΩ (union_subset hD₁Ω hBΩ) (union_subset hD₂Ω hBΩ)
      (regular_withCore hR₁ hreg₁ hsep₁) (regular_withCore hR₁ hreg₂ hsep₂)
      (by rwa [closure_withCore D₁ hR₁]) (by rwa [closure_withCore D₂ hR₁]) hp' ?_ ?_
    · intro x₀ hx₀ hG
      exact not_exposed_withCore hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hR₁ hΩ hΩbox hD₁Ω hD₂Ω hBΩ
        hD₁m hD₂m hone₁ hone₂ hjump₁ hcork₁ hVc hVout hdtn hx₀ hG
    · intro x₀ hx₀ hG
      rw [outerComp_comm] at hG
      rw [coreRegion_comm] at hVc hVout
      exact not_exposed_withCore hL hc_min hm₂ hm₁ hb₂ hb₁ hE₂ hE₁ hR₁ hΩ hΩbox hD₂Ω hD₁Ω hBΩ
        hD₂m hD₁m hone₂ hone₁ hjump₂ hcork₂ hVc hVout
        (hasEqualWeakH1MeasurableAnisoDtN_symm hL hc_min hdtn) hx₀ hG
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

end Isakov

/-! ## Part 3: the fused theorem, conditional on the background transfer -/

/-- **The background transfer** (proved: `BackgroundTransfer3D.backgroundTransfer3D`). For
bounded measurable `γ_j`: if `γ_j = β_j` on `B(0, R₂)`, `β₁ = β₂` for `‖x‖ > R`, and `γ_j = 1` on
an open preconnected `V` reaching outside the closed cube and containing the shell
`B(0,R₂) \ B̄(0,R₁)` (`0 < R₁`, `R < R₁ < R₂ < L/2`), then equal weak DtN maps of `γ₁, γ₂` give
the box Alessandrini identity for `β₁, β₂`. -/
def BackgroundTransfer3D : Prop :=
  ∀ {L c_min C_max R R₁ R₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ β₁ β₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)) {V : Set R3},
    Measurable γ₁ → Measurable γ₂ → (∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) →
    (∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) →
    0 < R₁ → R < R₁ → R₁ < R₂ → R₂ < L / 2 →
    (∀ x, ‖x‖ < R₂ → γ₁ x = β₁ x) → (∀ x, ‖x‖ < R₂ → γ₂ x = β₂ x) →
    (∀ x, R < ‖x‖ → β₁ x = β₂ x) →
    IsOpen V → IsPreconnected V → (V \ closedBox3 L).Nonempty →
    (∀ x ∈ V, γ₁ x = 1) → (∀ x ∈ V, γ₂ x = 1) → ball 0 R₂ \ closedBall 0 R₁ ⊆ V →
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ → HabermanBoxAlessandriniZero L hL β₁ β₂

section Fused

variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **AH97b: rough `W^{1,3}` background plus an unknown jump inclusion (3D), conditional on
`BackgroundTransfer3D` only.** On `Q_L`, `γ_j = β_j` off `D_j`, with `β_j` a Haberman
conductivity (`W^{1,3}`, `β_j = 1` for `‖x‖ > R`) and a fixed-sign jump of `γ_j` across `∂D_j`;
the inclusions avoid `B(0, R₂)`, `R < R₁ < R₂ < L/2`, and the geometric conditions of
`jump_inclusion_eq_of_background` hold with the reference point `p` in the shell
`R₁ < ‖p‖ < R₂`. Then equal weak DtN maps give `D₁ = D₂` and `β₁ = β₂` a.e. -/
theorem rough_jump_calderon_3D_of_transfer (hT : BackgroundTransfer3D)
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
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    D₁ = D₂ ∧ β₁ =ᵐ[volume] β₂ := by
  have hcB₁ : Disjoint (closure D₁) (closedBall 0 R₁) :=
    hsep₁.mono_right (closedBall_subset_ball hR₁₂)
  have hcB₂ : Disjoint (closure D₂) (closedBall 0 R₁) :=
    hsep₂.mono_right (closedBall_subset_ball hR₁₂)
  have hnD₁ : ∀ x : R3, ‖x‖ < R₂ → x ∉ D₁ := fun x hx hD =>
    disjoint_left.mp hsep₁ (subset_closure hD) (mem_ball_zero_iff.mpr hx)
  have hnD₂ : ∀ x : R3, ‖x‖ < R₂ → x ∉ D₂ := fun x hx hD =>
    disjoint_left.mp hsep₂ (subset_closure hD) (mem_ball_zero_iff.mpr hx)
  have hone₁ : ∀ x, x ∉ D₁ → R₁ ≤ ‖x‖ → γ₁ x = 1 := fun x hx hn => by
    rw [hγβ₁ x hx]; exact hβ₁.out x (by linarith)
  have hone₂ : ∀ x, x ∉ D₂ → R₁ ≤ ‖x‖ → γ₂ x = 1 := fun x hx hn => by
    rw [hγβ₂ x hx]; exact hβ₂.out x (by linarith)
  have hpB : p ∈ ball (0 : R3) R₂ := mem_ball_zero_iff.mpr hpR₂
  have hpc : p ∉ closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁ := by
    rintro ((h | h) | h)
    · exact disjoint_left.mp hsep₁ h hpB
    · exact disjoint_left.mp hsep₂ h hpB
    · have := mem_closedBall_zero_iff.mp h; linarith
  have hD : D₁ = D₂ := jump_inclusion_eq_of_background hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hR₁ hΩ
    hΩbox hD₁Ω hD₂Ω ((ball_subset_ball hR₁₂.le).trans hBΩ) hD₁m hD₂m hreg₁ hreg₂ hcB₁ hcB₂
    hconn₁ hconn₂ (hBΩ hpB) hpc hone₁ hone₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hdtn
  -- the region `V` of the transfer
  have hVsub := coreRegion_subset D₁ D₂ R₁ p
  have hV1 : ∀ x ∈ coreRegion D₁ D₂ R₁ p, γ₁ x = 1 ∧ γ₂ x = 1 := fun x hx => by
    have h := hVsub hx
    simp only [mem_compl_iff, mem_union, not_or, mem_closedBall_zero_iff, not_le] at h
    exact ⟨hone₁ x (fun hD => h.1.1 (subset_closure hD)) h.2.le,
      hone₂ x (fun hD => h.1.2 (subset_closure hD)) h.2.le⟩
  have hshell : ball (0 : R3) R₂ \ closedBall 0 R₁ ⊆ coreRegion D₁ D₂ R₁ p := by
    refine (isPreconnected_shell hR₁.le).subset_connectedComponentIn
      ⟨hpB, fun h => by have := mem_closedBall_zero_iff.mp h; linarith⟩ ?_
    rintro x ⟨hx, hxc⟩ ((h | h) | h)
    · exact disjoint_left.mp hsep₁ h hx
    · exact disjoint_left.mp hsep₂ h hx
    · exact hxc h
  have hZ : HabermanBoxAlessandriniZero L hL β₁ β₂ :=
    hT hL hc_min hE₁ hE₂ hm₁ hm₂ hb₁ hb₂ hR₁ hRR₁ hR₁₂ hR₂L
      (fun x hx => hγβ₁ x (hnD₁ x hx)) (fun x hx => hγβ₂ x (hnD₂ x hx))
      (fun x hx => by rw [hβ₁.out x hx, hβ₂.out x hx])
      (isOpen_coreRegion D₁ D₂ R₁ p) isPreconnected_connectedComponentIn hVout
      (fun x hx => (hV1 x hx).1) (fun x hx => (hV1 x hx).2) hshell hdtn
  exact ⟨hD, haberman_w13_calderon_3D_of_boxZero hL (by linarith) hβ₁ hβ₂ hZ⟩

/-- **Corollary: `γ₁ = γ₂` a.e. off the (common) inclusion**, under the hypotheses of
`rough_jump_calderon_3D_of_transfer`. -/
theorem rough_jump_calderon_3D_of_transfer_off (hT : BackgroundTransfer3D)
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
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    ∀ᵐ x ∂volume, x ∉ D₁ → γ₁ x = γ₂ x := by
  obtain ⟨hD, hβ⟩ := rough_jump_calderon_3D_of_transfer hT hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂
    hβ₁ hβ₂ hR₁ hRR₁ hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁
    hconn₂ hpR₁ hpR₂ hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hdtn
  filter_upwards [hβ] with x hx hxD
  rw [hγβ₁ x hxD, hγβ₂ x (hD ▸ hxD), hx]

end Fused

end MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
