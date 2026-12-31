/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ExitTimeCocycle3D

/-!
# The concrete chart curve stays in the region for small `δ` (W5b-4, piece B)

`ExitTimeCocycle3D.exitTime_flow_of_chart` gives SUV's flow property `τ(P s) = ℓ − s` along the
concrete chart curve `P s = chartInv e rc (flowAt hX e rc (p₀, s))` from two open inputs: `hℓ`
(the exit time `ℓ` of `P 0` is at most `t₁`) and `hreg` (every relaunch `P s`, `0 ≤ s < ℓ`, lies
in the hypothesis region). Both are proved here by a small-`δ` choice.

* `exitTime_le_of_suvRegion`: on SUV's region, `ℓ ≤ √δ · Tm κ` (`Tm κ = 4/κ + 1`), so
  `ℓ ≤ t₁ / 2` once `δ ≤ (sMax/2)²`.
* `eventually_inRegion` (tube lemma): a curve family continuous near `S × {0}`, `S` compact,
  starting strictly inside the region, stays in the region for `|s| < s₁`, uniformly on `S`.
* `continuousOn_chartCurve`: the concrete chart curve is continuous on `chartDom`.
* `exitTime_flow_of_chart_small`: there is `δ₁ > 0` such that for `δ ≤ δ₁` and every start
  `p₀ ∈ S` with `P 0` in SUV's region, `hℓ`, `hreg` and `τ(P s) = ℓ − s` all hold.

## Assumed (named hypotheses)

* The start set `S`: compact, inside `chartDom` at `t = 0`, inside the hypothesis region, and
  with `P 0` strictly inside it (`|x|, |λ| < r₀`, `q ∈ Uq`). The wiring picks `S` (for example the
  chart image of a compact set of SUV phase points).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchChartRegion3D

open Set Metric Filter Topology
open scoped ContDiff NNReal
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.ExitTimeChart3D
open MathlibExt.Analysis.Scattering.ExitTimeCocycle3D
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The exit time is `O(√δ)` on SUV's region -/

section ExitLe

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ}

/-- **The exit time is `O(√δ)`**: on SUV's region (`δ ≤ (sMax/2)²`), `τ(p) ≤ √δ · Tm κ`. -/
theorem exitTime_le_of_suvRegion (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {p : Coord Q}
    (hp : SUVRegion Kq Λ₀ δ p) :
    exitTime α δ p ≤ Real.sqrt δ * Tm κ := by
  obtain ⟨P, hP, rfl⟩ := suvRegion_eq_scale hδ.1 hp
  have hm := sMax_pos h hΛ
  set s := Real.sqrt δ with hsdef
  have hδs : δ = s ^ 2 := (Real.sq_sqrt hδ.1.le).symm
  have hs0 : 0 < s := Real.sqrt_pos.2 hδ.1
  have hs1 : s ≤ sMax r₀ t₁ κ Λ₀ / 2 := by
    have := Real.sqrt_le_sqrt hδ.2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hP' := boxClosed_subset hKU hP
  have hz : (s, P) ∈ exitDom Uq r₀ t₁ κ Λ₀ := ⟨⟨by linarith, by linarith⟩, hP'⟩
  obtain ⟨he, -, -⟩ := exitTime_scale h hΛ ⟨hs0, by linarith⟩ hP'
  rw [hδs, he]
  exact mul_le_mul_of_nonneg_left (rootE_spec h hΛ hz).1.2.le hs0.le

lemma sMax_le_t₁ (h : ExitTimeHyp α Uq r₀ t₁ κ) : sMax r₀ t₁ κ Λ₀ * Tm κ ≤ t₁ := by
  have hT := Tm_pos h.κ_pos
  have : sMax r₀ t₁ κ Λ₀ ≤ t₁ / Tm κ :=
    (min_le_right _ _).trans (min_le_left _ _)
  calc _ ≤ t₁ / Tm κ * Tm κ := mul_le_mul_of_nonneg_right this hT.le
    _ = t₁ := by field_simp

/-- **`hℓ`**: on SUV's region, the exit time is at most `t₁ / 2`. -/
theorem exitTime_le_t₁ (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {p : Coord Q}
    (hp : SUVRegion Kq Λ₀ δ p) :
    exitTime α δ p ≤ t₁ / 2 := by
  have hm := sMax_pos h hΛ
  have hT := Tm_pos h.κ_pos
  have hs1 : Real.sqrt δ ≤ sMax r₀ t₁ κ Λ₀ / 2 := by
    have := Real.sqrt_le_sqrt hδ.2
    rwa [Real.sqrt_sq (by positivity)] at this
  calc _ ≤ Real.sqrt δ * Tm κ := exitTime_le_of_suvRegion h hΛ hKU hδ hp
    _ ≤ sMax r₀ t₁ κ Λ₀ / 2 * Tm κ := mul_le_mul_of_nonneg_right hs1 hT.le
    _ ≤ t₁ / 2 := by linarith [sMax_le_t₁ (Λ₀ := Λ₀) h]

end ExitLe

/-! ## The tube lemma: relaunches stay in the region for short times -/

section Tube

variable {Q : Type*} [TopologicalSpace Q]

/-- The open core of the hypothesis region. -/
def regionCore (Uq : Set Q) (r₀ : ℝ) : Set (Coord Q) :=
  {c | |c.1| < r₀ ∧ c.2.1 ∈ Uq ∧ |c.2.2| < r₀}

lemma isOpen_regionCore {Uq : Set Q} (hU : IsOpen Uq) (r₀ : ℝ) : IsOpen (regionCore Uq r₀) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((hU.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const))

omit [TopologicalSpace Q] in
lemma inRegion_of_mem_regionCore {Uq : Set Q} {r₀ : ℝ} {c : Coord Q}
    (hc : c ∈ regionCore Uq r₀) : InRegion Uq r₀ c :=
  ⟨hc.1.le, hc.2.1, hc.2.2.le⟩

/-- **Tube lemma for the relaunches.** If `F` is continuous on an open `W ⊇ S × {0}`, `S`
compact, and every start `F (p, 0)` (`p ∈ S`) is strictly inside the region, then there is
`s₁ > 0` with `F (p, s)` in the region for every `p ∈ S` and `|s| < s₁`. -/
theorem eventually_inRegion {Uq : Set Q} (hU : IsOpen Uq) {r₀ : ℝ}
    {F : Coord Q × ℝ → Coord Q} {W : Set (Coord Q × ℝ)} (hW : IsOpen W) (hF : ContinuousOn F W)
    {S : Set (Coord Q)} (hS : IsCompact S) (hSW : ∀ p ∈ S, (p, (0 : ℝ)) ∈ W)
    (hS0 : ∀ p ∈ S, F (p, 0) ∈ regionCore Uq r₀) :
    ∃ s₁ > 0, ∀ p ∈ S, ∀ s : ℝ, |s| < s₁ → InRegion Uq r₀ (F (p, s)) := by
  have hA : IsOpen (W ∩ F ⁻¹' regionCore Uq r₀) :=
    hF.isOpen_inter_preimage hW (isOpen_regionCore hU r₀)
  have hsub : S ×ˢ ({0} : Set ℝ) ⊆ W ∩ F ⁻¹' regionCore Uq r₀ := by
    rintro ⟨p, s⟩ ⟨hp, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨hSW p hp, hS0 p hp⟩
  obtain ⟨u, v, -, hv, hSu, h0v, huv⟩ :=
    generalized_tube_lemma hS isCompact_singleton hA hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨ε, hε, fun p hp s hs => inRegion_of_mem_regionCore ?_⟩
  have hsv : s ∈ v := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hs)
  exact (huv ⟨hSu hp, hsv⟩).2

end Tube

/-! ## The concrete chart curve -/

section Chart

variable {g : Metric3} {rc ρ V η : ℝ} (h : NormalExpSetting g rc ρ V)
  {e : OpenPartialHomeomorph E3 E3} (hc : TubeChart g rc ρ V η e)
  {K : ℝ≥0} (hX : LipschitzWith K (cutField g rc ρ V))
include h hc

omit h hc in
lemma continuousOn_unitDir : ContinuousOn unitDir {y : E3 | y ≠ 0} := by
  intro y hy
  exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy)).smul
    continuousAt_id).continuousWithinAt

/-- The chart inverse is continuous on the tube's target. -/
theorem continuousOn_chartInv : ContinuousOn (chartInv e rc) {Z : E3 × E3 | Z.1 ∈ e.target} := by
  have hs : ContinuousOn (fun Z : E3 × E3 => e.symm Z.1) {Z | Z.1 ∈ e.target} :=
    hc.smooth_symm.continuousOn.comp continuous_fst.continuousOn fun Z hZ => hZ
  have hD : ContinuousOn (fun Z : E3 × E3 => fderiv ℝ e.symm Z.1 Z.2) {Z | Z.1 ∈ e.target} :=
    ((hc.smooth_symm.continuousOn_fderiv_of_isOpen e.open_target (by simp)).comp
      continuous_fst.continuousOn fun Z hZ => hZ).clm_apply continuous_snd.continuousOn
  have hn : ContinuousOn (fun Z : E3 × E3 => unitDir (e.symm Z.1)) {Z | Z.1 ∈ e.target} :=
    continuousOn_unitDir.comp hs fun Z hZ => hc.ne_zero h (e.map_target hZ)
  have hl : ContinuousOn (fun Z : E3 × E3 =>
      inner ℝ (unitDir (e.symm Z.1)) (fderiv ℝ e.symm Z.1 Z.2)) {Z | Z.1 ∈ e.target} :=
    hn.inner hD
  exact ((continuous_norm.comp_continuousOn hs).sub continuousOn_const).prodMk
    ((hs.prodMk (hD.sub (hl.smul hn))).prodMk hl)

/-- **The concrete chart curve** `z = (p, s) ↦ chartInv (flow at time s from p)` is continuous on
`chartDom`. -/
theorem continuousOn_chartCurve :
    ContinuousOn (fun z => chartInv e rc (flowAt hX e rc z)) (chartDom hX e rc η V) :=
  (continuousOn_chartInv h hc).comp
    ((contDiffOn_flowAt h hc hX).continuousOn.mono fun _ hz => ⟨hz.1, mem_univ _⟩)
    fun _ hz => hz.2.1

/-- **W5b-4 piece B: the small-`δ` region choice.** For the exit-time data of
`exists_exitTimeHyp` and a compact start set `S` (in `chartDom` at `t = 0`, in the hypothesis
region, with `P 0` strictly inside it), there is `δ₁ > 0` such that for every `δ ∈ (0, δ₁]` and
every `p₀ ∈ S` whose chart point `P 0` lies in SUV's region: `ℓ ≤ t₁` (`hℓ`), every relaunch
`P s`, `0 ≤ s < ℓ`, lies in the hypothesis region (`hreg`), and `τ(P s) = ℓ − s`. -/
theorem exitTime_flow_of_chart_small {α : Coord Q3 → ℝ → ℝ} {Uq : Set Q3} {r₀ t₁ κ Λ₀ : ℝ}
    (hE : ExitTimeHyp α Uq r₀ t₁ κ)
    (hgeo : ∀ p, InRegion Uq r₀ p → ∀ t ∈ Icc (-t₁) t₁,
      geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V)
    (hΛ : 0 ≤ Λ₀) {Kq : Set Q3} (hKU : Kq ⊆ Uq) {S : Set (Coord Q3)} (hS : IsCompact S)
    (hSD : ∀ p ∈ S, (p, (0 : ℝ)) ∈ chartDom hX e rc η V) (hSreg : ∀ p ∈ S, InRegion Uq r₀ p)
    (hS0 : ∀ p ∈ S, chartInv e rc (flowAt hX e rc (p, 0)) ∈ regionCore Uq r₀) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioc 0 δ₁, ∀ p₀ ∈ S,
      SUVRegion Kq Λ₀ δ (chartInv e rc (flowAt hX e rc (p₀, 0))) →
      exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0))) ≤ t₁ ∧
      (∀ s ∈ Ico 0 (exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0)))),
        InRegion Uq r₀ (chartInv e rc (flowAt hX e rc (p₀, s)))) ∧
      ∀ s ∈ Ico 0 (exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0)))),
        exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, s))) =
          exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0))) - s := by
  obtain ⟨s₁, hs₁, htube⟩ := eventually_inRegion hE.isOpen (isOpen_chartDom h hc hX)
    (continuousOn_chartCurve h hc hX) hS hSD hS0
  have hm := sMax_pos hE hΛ
  have hT := Tm_pos hE.κ_pos
  set δ₁ := min ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2) ((s₁ / (2 * Tm κ)) ^ 2) with hδ₁
  refine ⟨δ₁, by positivity, fun δ hδ p₀ hp₀ hp => ?_⟩
  have hδ' : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2) := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  set P0 := chartInv e rc (flowAt hX e rc (p₀, 0))
  have hℓ := exitTime_le_t₁ hE hΛ hKU hδ' hp
  have ht₁ := hE.t₁_pos
  have hℓs : exitTime α δ P0 < s₁ := by
    have h1 := exitTime_le_of_suvRegion hE hΛ hKU hδ' hp
    have h2 : Real.sqrt δ ≤ s₁ / (2 * Tm κ) := by
      have := Real.sqrt_le_sqrt (hδ.2.trans (min_le_right _ _))
      rwa [Real.sqrt_sq (by positivity)] at this
    calc _ ≤ Real.sqrt δ * Tm κ := h1
      _ ≤ s₁ / (2 * Tm κ) * Tm κ := mul_le_mul_of_nonneg_right h2 hT.le
      _ = s₁ / 2 := by field_simp
      _ < s₁ := by linarith
  have hreg : ∀ s ∈ Ico 0 (exitTime α δ P0),
      InRegion Uq r₀ (chartInv e rc (flowAt hX e rc (p₀, s))) := fun s hs =>
    htube p₀ hp₀ s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hℓs)
  refine ⟨by linarith, hreg, ?_⟩
  exact exitTime_flow_of_chart h hc hX hE hgeo hΛ hKU hδ' (hSreg p₀ hp₀) hp (by linarith) hreg

end Chart

end MathlibExt.Analysis.Scattering.LaunchChartRegion3D
