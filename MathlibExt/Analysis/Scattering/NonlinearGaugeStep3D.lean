/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The gauge step of nonlinear lens rigidity (BR-NL-2 part 3), piece G2

At a level `τ ∈ (r₀, R]` with a level map `Ψ`, the carried metric `G = carried g₁ g₂ Ψ` is smooth,
symmetric and coercive near the level sphere `S_τ`, equal to `g₁` on `‖z‖ ≥ τ`, and the inner side
of a thin annulus around `S_τ` lies in the source of `Ψ`. A smooth global metric `G'` equal to `G`
on that annulus exists, and both `g₁` and `G'` meet `NormalExpSetting` with the SAME cut-offs, so
the two normal exponential maps of `S_τ` agree on the outer half of a common tube
(`normalExp_eq_of_eqOn_outer`). This is the input of piece G3 (`E_{G'} ∘ E_{g₁}⁻¹`).

## Main results

* `carried_eq_of_le`: `G = g₁` on `‖z‖ ≥ τ`.
* `exists_nhd_carried`: an open `O ⊇ S_τ` inside `Ψ.source` where `G` is `C^∞` and coercive.
* `exists_gaugeSetting`: `ρ`, `V` and a smooth `G'` with `G' = G` on the annulus of width `4ρ`,
  `NormalExpSetting g₁ τ ρ V` and `NormalExpSetting G' τ ρ V`.

No novelty is claimed.
-/

set_option autoImplicit false

open Set Metric Filter Topology
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.LevelNormalField3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## Generic facts -/

/-- The pullback of a smooth metric by a map smooth on an open set is smooth there. -/
theorem contDiffOn_pull_of_contDiffOn {ψ : 𝔼 → 𝔼} {U : Set 𝔼} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) {G : Form3D} (hG : ContDiff ℝ ∞ G) :
    ContDiffOn ℝ ∞ (pull ψ G) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.fderiv_of_isOpen hU (by simp)
  have h1 : ContDiffOn ℝ ∞ (fun z => (G (ψ z)).comp (fderiv ℝ ψ z)) U :=
    (hG.comp_contDiffOn hψ).clm_comp hD
  have L1 : ContDiff ℝ ∞ (ContinuousLinearMap.flipₗᵢ ℝ 𝔼 𝔼 ℝ) := LinearIsometryEquiv.contDiff _
  have h2 : ContDiffOn ℝ ∞ (fun z => ((G (ψ z)).comp (fderiv ℝ ψ z)).flip) U :=
    (L1.comp_contDiffOn h1).congr fun z _ => rfl
  have h3 : ContDiffOn ℝ ∞ (fun z => ((G (ψ z)).comp (fderiv ℝ ψ z)).flip.comp (fderiv ℝ ψ z)) U :=
    h2.clm_comp hD
  exact (L1.comp_contDiffOn h3).congr fun z _ => rfl

section Coercive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shortcut instances (as in `FoliationMargin3D`): synthesis on `E →L E →L ℝ` fails without. -/
local instance instNACGBilin : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance instNSBilin : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- A form within `C/2` of a `C`-coercive one is `C/2`-coercive (as in `#1732`,
`NonlinearGaugeUniqueness3D.isCoercive_of_norm_sub_lt`). -/
theorem isCoercive_of_norm_sub_lt {B B' : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C)
    (hB : ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u) (hB' : ‖B' - B‖ < C / 2) : IsCoercive B' := by
  refine ⟨C / 2, by positivity, fun u => ?_⟩
  have h1 : |(B' - B) u u| ≤ ‖B' - B‖ * ‖u‖ * ‖u‖ := by
    rw [← Real.norm_eq_abs]; exact (B' - B).le_opNorm₂ u u
  have h2 : (B' - B) u u = B' u u - B u u := rfl
  have h3 := hB u
  have h4 : ‖B' - B‖ * ‖u‖ * ‖u‖ ≤ C / 2 * ‖u‖ * ‖u‖ := by gcongr
  have := neg_abs_le ((B' - B) u u)
  linarith

/-- Coercivity is an open condition along a field of forms continuous on an open set. -/
theorem isOpen_coercive {G : E → E →L[ℝ] E →L[ℝ] ℝ} {O : Set E} (hO : IsOpen O)
    (hG : ContinuousOn G O) : IsOpen {x | x ∈ O ∧ IsCoercive (G x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxO, C, hC, hB⟩
  have hc := hG.continuousAt (hO.mem_nhds hxO)
  have hn : ContinuousAt (fun y => ‖G y - G x‖) x := (hc.sub continuousAt_const).norm
  have h := hn.eventually_lt continuousAt_const (by rw [sub_self, norm_zero]; exact half_pos hC)
  filter_upwards [h, hO.mem_nhds hxO] with y hy hyO
  exact ⟨hyO, isCoercive_of_norm_sub_lt hC hB hy⟩

end Coercive

/-- A positive definite form on `ℝ³` is coercive (as in `#1732`, `isCoercive_of_pos`). -/
theorem isCoercive_of_pos {B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    IsCoercive B := by
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : 𝔼) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    ((B.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn)
  have hv₀' : v₀ ≠ 0 := by
    intro h; simp [h] at hv₀
  refine ⟨B v₀ v₀, hB v₀ hv₀', fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hs : ‖u‖⁻¹ • u ∈ sphere (0 : 𝔼) 1 := by
    simp [norm_smul, hn.ne']
  have : B v₀ v₀ ≤ B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := hmin hs
  simp only [map_smul, smul_apply, smul_eq_mul] at this
  have h2 : B u u = ‖u‖ ^ 2 * (‖u‖⁻¹ * (‖u‖⁻¹ * B u u)) := by field_simp
  rw [h2]; nlinarith [sq_nonneg ‖u‖]

/-! ## The carried metric near a level sphere -/

/-- Shortcut instances on the space of bilinear forms (synthesis fails without them). -/
local instance instNACGForm : NormedAddCommGroup (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) := inferInstance
local instance instNSForm : NormedSpace ℝ (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) := inferInstance

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R τ : ℝ}
  {ψ₀ : ShellEmbedding R R} {Ψ : ShellEmbedding τ R}

/-- On `‖z‖ ≥ τ` the carried metric is `g₁`. -/
theorem carried_eq_of_le (hL : IsLevelMap g₁ g₂ ψ₀ τ Ψ) {z : 𝔼} (hz : τ ≤ ‖z‖) :
    carried g₁ g₂ Ψ z = g₁ z := by
  rcases le_or_gt ‖z‖ R with hzR | hzR
  · rw [carried_eq_pull Ψ (Ψ.shell_subset ⟨hz, hzR⟩) hzR]; exact hL.2.1 z ⟨hz, hzR⟩
  · exact carried_eq_of_lt Ψ hzR

/-- The carried metric is symmetric. -/
theorem carried_symm (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) (z u w : 𝔼) :
    carried g₁ g₂ Ψ z u w = carried g₁ g₂ Ψ z w u := by
  unfold carried
  split_ifs
  · simp only [pull_apply]; exact H.metric₂.1 _ _ _
  · exact H.metric₁.1 _ _ _

/-- **Smooth and coercive near `S_τ`.** An open `O` with `S_τ ⊆ O ⊆ Ψ.source` on which the carried
metric is `C^∞` and coercive. -/
theorem exists_nhd_carried (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) (hτ : τ ∈ Ioc r₀ R)
    (hL : IsLevelMap g₁ g₂ ψ₀ τ Ψ) :
    ∃ O : Set 𝔼, IsOpen O ∧ sphere (0 : 𝔼) τ ⊆ O ∧ O ⊆ Ψ.source ∧
      ContDiffOn ℝ ∞ (carried g₁ g₂ Ψ) O ∧ ∀ x ∈ O, IsCoercive (carried g₁ g₂ Ψ x) := by
  obtain ⟨V, hVo, hSV, hGV⟩ := hL.2.2
  set O₀ := Ψ.source ∩ (ball (0 : 𝔼) R ∪ V) with hO₀
  have hO₀o : IsOpen O₀ := Ψ.isOpen_source.inter (isOpen_ball.union hVo)
  have hball : ContDiffOn ℝ ∞ (carried g₁ g₂ Ψ) (Ψ.source ∩ ball (0 : 𝔼) R) := by
    refine ((contDiffOn_pull_of_contDiffOn Ψ.isOpen_source Ψ.contDiffOn H.smooth₂).mono
      inter_subset_left).congr fun z hz => ?_
    exact carried_eq_pull Ψ hz.1 (by simpa using (mem_ball_zero_iff.1 hz.2).le)
  have hsm : ContDiffOn ℝ ∞ (carried g₁ g₂ Ψ) O₀ := by
    intro x hx
    rcases hx.2 with hxb | hxV
    · exact (hball.contDiffAt ((Ψ.isOpen_source.inter isOpen_ball).mem_nhds ⟨hx.1, hxb⟩)
        ).contDiffWithinAt
    · exact (hGV.contDiffAt (hVo.mem_nhds hxV)).contDiffWithinAt
  set O := {x | x ∈ O₀ ∧ IsCoercive (carried g₁ g₂ Ψ x)} with hO
  have hOo : IsOpen O := isOpen_coercive hO₀o hsm.continuousOn
  have hτ0 : 0 < τ := (H.nonneg.trans_lt hτ.1)
  refine ⟨O, hOo, fun p hp => ?_, fun x hx => hx.1.1, hsm.mono fun x hx => hx.1,
    fun x hx => hx.2⟩
  have hpn : ‖p‖ = τ := by simpa using hp
  have hps : p ∈ Ψ.source := Ψ.shell_subset ⟨hpn.ge, hpn ▸ hτ.2⟩
  refine ⟨⟨hps, ?_⟩, ?_⟩
  · rcases hτ.2.lt_or_eq with hlt | heq
    · exact Or.inl (mem_ball_zero_iff.2 (hpn ▸ hlt))
    · exact Or.inr (hSV (by simpa [heq] using hpn))
  · rw [carried_eq_of_le hL hpn.ge]
    exact isCoercive_of_pos fun v hv => H.metric₁.2 p (hpn ▸ hτ.2) v hv

/-- **The common setting of the gauge step.** Cut-offs `ρ, V` and a smooth metric `G'` with
`G' = G` (the carried metric) on the annulus of width `4ρ` around `S_τ`, that annulus inside
`Ψ.source`, `G' = g₁` on the outer collar `τ ≤ ‖x‖ ≤ τ + 3ρ`, and `NormalExpSetting` for both
`g₁` and `G'` with these cut-offs. -/
theorem exists_gaugeSetting (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) (hτ : τ ∈ Ioc r₀ R)
    (hL : IsLevelMap g₁ g₂ ψ₀ τ Ψ) :
    ∃ ρ V : ℝ, ∃ G' : Form3D, NormalExpSetting g₁ τ ρ V ∧ NormalExpSetting G' τ ρ V ∧
      (∀ x ∈ annulus τ (4 * ρ), G' x = carried g₁ g₂ Ψ x) ∧ annulus τ (4 * ρ) ⊆ Ψ.source ∧
      ∀ x : 𝔼, τ ≤ ‖x‖ → ‖x‖ ≤ τ + 3 * ρ → G' x = g₁ x := by
  have hτ0 : 0 < τ := H.nonneg.trans_lt hτ.1
  obtain ⟨O, hOo, hSO, hOs, hGO, hGc⟩ := exists_nhd_carried H hτ hL
  have hO₁o : IsOpen {x | x ∈ (univ : Set 𝔼) ∧ IsCoercive (g₁ x)} :=
    isOpen_coercive isOpen_univ H.smooth₁.continuous.continuousOn
  have hS₁ : sphere (0 : 𝔼) τ ⊆ O ∩ {x | x ∈ (univ : Set 𝔼) ∧ IsCoercive (g₁ x)} := by
    intro p hp
    have hpn : ‖p‖ = τ := by simpa using hp
    exact ⟨hSO hp, mem_univ _, isCoercive_of_pos fun v hv => H.metric₁.2 p (hpn ▸ hτ.2) v hv⟩
  obtain ⟨ε, hε, hεU⟩ := exists_annulus_subset hτ0 (hOo.inter hO₁o) hS₁
  set ρ := min ε τ / 5 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : 5 * ρ ≤ ε := by rw [hρ]; linarith [min_le_left ε τ]
  have hρτ : 5 * ρ ≤ τ := by rw [hρ]; linarith [min_le_right ε τ]
  have hsub : ∀ {a : ℝ}, a ≤ 5 * ρ → annulus τ a ⊆ annulus τ ε := fun ha z hz =>
    show |‖z‖ - τ| < ε from lt_of_lt_of_le (show |‖z‖ - τ| < _ from hz) (ha.trans hρε)
  -- the cut-off `χ`: `1` on the closed annulus `4ρ`, `0` off the open annulus `9ρ/2`
  have hcl₀ : IsClosed {x : 𝔼 | 9 * ρ / 2 ≤ |‖x‖ - τ|} :=
    isClosed_le continuous_const (continuous_norm.sub continuous_const).abs
  have hcl₁ : IsClosed (closedAnnulus τ (4 * ρ)) :=
    isClosed_le (continuous_norm.sub continuous_const).abs continuous_const
  have hdis : Disjoint {x : 𝔼 | 9 * ρ / 2 ≤ |‖x‖ - τ|} (closedAnnulus τ (4 * ρ)) := by
    rw [Set.disjoint_left]
    intro x h0 h1
    have : |‖x‖ - τ| ≤ 4 * ρ := h1
    have : 9 * ρ / 2 ≤ |‖x‖ - τ| := h0
    linarith
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) hcl₀ hcl₁ hdis
  set G' : Form3D := fun x => χ x • carried g₁ g₂ Ψ x with hG'
  have hG'eq : ∀ x ∈ annulus τ (4 * ρ), G' x = carried g₁ g₂ Ψ x := fun x hx => by
    have : χ x = 1 := (hχ1 x).1 (show |‖x‖ - τ| ≤ 4 * ρ from le_of_lt hx)
    simp only [hG', this, one_smul]
  have hG'sm : ContDiff ℝ ∞ G' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |‖x‖ - τ| < 5 * ρ
    · have hxO : x ∈ O := (hεU (hsub le_rfl hx)).1
      exact hχ.contDiffAt.smul (hGO.contDiffAt (hOo.mem_nhds hxO))
    · push Not at hx
      have hop : IsOpen {y : 𝔼 | 9 * ρ / 2 < |‖y‖ - τ|} :=
        isOpen_lt continuous_const (continuous_norm.sub continuous_const).abs
      refine (contDiffAt_const (c := (0 : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds (show 9 * ρ / 2 < |‖x‖ - τ| by linarith)] with y hy
      have : χ y = 0 := (hχ0 y).1 (show 9 * ρ / 2 ≤ |‖y‖ - τ| from le_of_lt hy)
      simp only [hG', this, zero_smul]
  have hW : closedAnnulus τ (3 * ρ) ⊆ annulus τ (4 * ρ) := fun x hx =>
    show |‖x‖ - τ| < 4 * ρ from lt_of_le_of_lt (show |‖x‖ - τ| ≤ 3 * ρ from hx) (by linarith)
  -- the speed bound `V`
  have hνc : ContinuousOn (inwardUnitMetricNormal3D g₁) (sphere (0 : 𝔼) τ) := fun p hp => by
    have hpn : ‖p‖ = τ := by simpa using hp
    have hp0 : p ≠ 0 := by rintro rfl; simp at hpn; linarith
    exact (contDiffAt_inwardUnitMetricNormal3D H.smooth₁ hp0 (hS₁ hp).2.2
      (H.metric₁.1 p)).continuousAt.continuousWithinAt
  obtain ⟨V, hV⟩ := (isCompact_sphere (0 : 𝔼) τ).exists_bound_of_continuousOn hνc
  have hρ3 : 3 * ρ < τ := by linarith
  refine ⟨ρ, V, G', ?_, ?_, hG'eq, fun x hx => hOs (hεU (hsub (by linarith) hx)).1, ?_⟩
  · exact
      { ρ_pos := hρ0
        three_ρ_lt := hρ3
        smooth := H.smooth₁
        nhd := ⟨annulus τ (4 * ρ), isOpen_annulus τ _, hW, fun x hx =>
          ⟨(hεU (hsub (by linarith) hx)).2.2, H.metric₁.1 x⟩⟩
        speed := hV }
  · refine
      { ρ_pos := hρ0
        three_ρ_lt := hρ3
        smooth := hG'sm
        nhd := ⟨annulus τ (4 * ρ), isOpen_annulus τ _, hW, fun x hx => ?_⟩
        speed := fun p hp => ?_ }
    · rw [hG'eq x hx]
      exact ⟨hGc x (hεU (hsub (by linarith) hx)).1, carried_symm H x⟩
    · have hpn : ‖p‖ = τ := by simpa using hp
      have hpA : p ∈ annulus τ (4 * ρ) := show |‖p‖ - τ| < 4 * ρ by
        rw [hpn, sub_self, abs_zero]; linarith
      rw [inwardUnitMetricNormal3D_congr (hG'eq p hpA), inwardUnitMetricNormal3D_congr
        (carried_eq_of_le hL hpn.ge)]
      exact hV p hp
  · intro x hx1 hx2
    have hxA : x ∈ annulus τ (4 * ρ) := show |‖x‖ - τ| < 4 * ρ by
      rw [abs_of_nonneg (by linarith)]; linarith
    rw [hG'eq x hxA, carried_eq_of_le hL hx1]

end MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D
