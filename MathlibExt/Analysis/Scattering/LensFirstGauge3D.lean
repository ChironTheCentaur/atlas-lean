/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
public import MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
public import MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D

/-!
# The first gauge `ψ₀ = E₂ ∘ E₁⁻¹` near the boundary sphere (`BR-NL` rung `A1a-3`)

For two metrics `g₁, g₂` smooth, symmetric and coercive near `S_R`, let `E₁, E₂` be their normal
exponential maps of `S_R` (`SphereNormalExpMap3D`, #1733) and `σ = E₁⁻¹` the thin-tube inverse of
`E₁`. The map `ψ₀ = E₂ ∘ σ` sends the `g₁`-normal geodesics from `S_R` to the `g₂`-normal
geodesics. On its source (an open set containing `S_R`, inside the tube of `E₂`) it is a
`ShellEmbedding R R`: smooth, injective, with injective derivative, mapping the ball side into
the ball. It fixes `S_R`, and on `S_R` its derivative is the identity on `T S_R` and sends the
inward unit `g₁`-normal `ν₁` to `ν₂`.

## Main results

* `firstGauge`: `ψ₀` as a `ShellEmbedding R R`; `firstGauge_fix`: it fixes `S_R`.
* `firstGauge_norm_lt` (`S1`): the open ball side of the source goes into the open ball.
* `fderiv_firstGauge_tangent`, `fderiv_firstGauge_normal`: `Dψ₀ = id` on `T S_R`, `Dψ₀ ν₁ = ν₂`.
* `inner_fderiv_firstGauge_pos` (RULING 28): `0 < ⟪Dψ₀(p) p, p⟫` on `S_R`.
* `pull_firstGauge_eq` : if `g₂ = g₁` on `T S_R × T S_R`, then `ψ₀^* g₂ = g₁` on `S_R` (full
  tensors).

No novelty is claimed: this is the standard normal-gauge map of Stefanov–Uhlmann–Vasy,
Ann. of Math. 194 (2021), §2.
-/

set_option autoImplicit false

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensFirstGauge3D

open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.LevelNormalField3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Derivatives of local inverses -/

/-- A map with a differentiable local left inverse has an injective derivative. -/
theorem injective_fderiv_of_leftInverse {f k : E3 → E3} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hk : DifferentiableAt ℝ k (f y)) (h : k ∘ f =ᶠ[𝓝 y] id) :
    Function.Injective (fderiv ℝ f y) := by
  have hc : (fderiv ℝ k (f y)).comp (fderiv ℝ f y) = ContinuousLinearMap.id ℝ E3 := by
    rw [← fderiv_comp y hk hf, h.fderiv_eq, fderiv_id]
  intro a b hab
  have := congrArg (fderiv ℝ k (f y)) hab
  simpa [← ContinuousLinearMap.comp_apply, hc] using this

/-- The derivative of a local left inverse undoes the derivative. -/
theorem fderiv_leftInverse_apply {f k : E3 → E3} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hk : DifferentiableAt ℝ k (f y)) (h : k ∘ f =ᶠ[𝓝 y] id) (v : E3) :
    fderiv ℝ k (f y) (fderiv ℝ f y v) = v := by
  have hc : (fderiv ℝ k (f y)).comp (fderiv ℝ f y) = ContinuousLinearMap.id ℝ E3 := by
    rw [← fderiv_comp y hk hf, h.fderiv_eq, fderiv_id]
  simpa using congrArg (fun L : E3 →L[ℝ] E3 => L v) hc

/-! ## The data of the first gauge -/

/-- The data of `ψ₀ = E₂ ∘ E₁⁻¹`: both normal exponential maps of `S_R`, their tubes, and the
local inverses (`exists_normalExp_inverse`). -/
structure GaugeData (g₁ g₂ : Metric3) (R : ℝ) where
  /-- Cut-off constants of `E₁`. -/
  ρ₁ : ℝ
  /-- Speed bound of `E₁`. -/
  V₁ : ℝ
  /-- Cut-off constants of `E₂`. -/
  ρ₂ : ℝ
  /-- Speed bound of `E₂`. -/
  V₂ : ℝ
  /-- Tube width of `E₁`. -/
  η₁ : ℝ
  /-- Tube width of `E₂`. -/
  η₂ : ℝ
  set₁ : NormalExpSetting g₁ R ρ₁ V₁
  set₂ : NormalExpSetting g₂ R ρ₂ V₂
  tube₁ : IsNormalTube g₁ R ρ₁ V₁ η₁
  tube₂ : IsNormalTube g₂ R ρ₂ V₂ η₂
  /-- `E₁` as a local homeomorphism of the tube. -/
  e₁ : OpenPartialHomeomorph E3 E3
  /-- `E₂` as a local homeomorphism of the tube. -/
  e₂ : OpenPartialHomeomorph E3 E3
  e₁_source : e₁.source = annulus R η₁
  e₂_source : e₂.source = annulus R η₂
  e₁_eq : EqOn e₁ (normalExp g₁ R ρ₁ V₁) e₁.source
  e₂_eq : EqOn e₂ (normalExp g₂ R ρ₂ V₂) e₂.source
  e₁_smooth : ContDiffOn ℝ ∞ e₁ e₁.source
  e₁_symm_smooth : ContDiffOn ℝ ∞ e₁.symm e₁.target
  e₂_smooth : ContDiffOn ℝ ∞ e₂ e₂.source
  e₂_symm_smooth : ContDiffOn ℝ ∞ e₂.symm e₂.target
  e₁_target : ∃ ε, 0 < ε ∧ annulus R ε ⊆ e₁.target

/-- The data exist for every pair of metrics in the setting of #1733. -/
theorem exists_gaugeData {g₁ g₂ : Metric3} {R ρ₁ V₁ ρ₂ V₂ : ℝ}
    (h₁ : NormalExpSetting g₁ R ρ₁ V₁) (h₂ : NormalExpSetting g₂ R ρ₂ V₂) :
    Nonempty (GaugeData g₁ g₂ R) := by
  obtain ⟨η₁, t₁, e₁, hs₁, he₁, hc₁, hc₁', ht₁⟩ := exists_normalExp_inverse h₁
  obtain ⟨η₂, t₂, e₂, hs₂, he₂, hc₂, hc₂', -⟩ := exists_normalExp_inverse h₂
  exact ⟨⟨ρ₁, V₁, ρ₂, V₂, η₁, η₂, h₁, h₂, t₁, t₂, e₁, e₂, hs₁, hs₂, he₁, he₂, hc₁, hc₁', hc₂,
    hc₂', ht₁⟩⟩

/-! ## The setting from the hypotheses of the end theorem -/

/-- A smooth metric of the closed ball `‖z‖ ≤ R` has a normal-exponential setting at every level
sphere `S_τ`, `0 < τ ≤ R` (RULING 35's G1-N1 shape). -/
theorem exists_normalExpSetting_le {g : Metric3} {τ R : ℝ} (hτ : 0 < τ) (hτR : τ ≤ R)
    (hg : ContDiff ℝ ∞ g) (hm : IsMetricOnBall g R) : ∃ ρ V : ℝ, NormalExpSetting g τ ρ V := by
  have hO : IsOpen {x | x ∈ (univ : Set E3) ∧ IsCoercive (g x)} :=
    MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D.isOpen_coercive isOpen_univ
      hg.continuous.continuousOn
  have hS : sphere (0 : E3) τ ⊆ {x | x ∈ (univ : Set E3) ∧ IsCoercive (g x)} := by
    intro p hp
    have hpn : ‖p‖ = τ := by simpa using hp
    exact ⟨mem_univ _, MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D.isCoercive_of_pos
      fun v hv => hm.2 p (hpn ▸ hτR) v hv⟩
  obtain ⟨ε, hε, hεU⟩ := exists_annulus_subset hτ hO hS
  set ρ := min ε τ / 5 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : 4 * ρ < ε := by rw [hρ]; linarith [min_le_left ε τ]
  have hρR : 3 * ρ < τ := by rw [hρ]; linarith [min_le_right ε τ]
  have hW : closedAnnulus τ (3 * ρ) ⊆ annulus τ ε := fun x hx =>
    show |‖x‖ - τ| < ε from lt_of_le_of_lt (show |‖x‖ - τ| ≤ 3 * ρ from hx) (by linarith)
  have hνc : ContinuousOn (inwardUnitMetricNormal3D g) (sphere (0 : E3) τ) := fun p hp => by
    have hpn : ‖p‖ = τ := by simpa using hp
    have hp0 : p ≠ 0 := by rintro rfl; simp at hpn; linarith
    exact (contDiffAt_inwardUnitMetricNormal3D hg hp0 (hS hp).2 (hm.1 p)).continuousAt
      |>.continuousWithinAt
  obtain ⟨V, hV⟩ := (isCompact_sphere (0 : E3) τ).exists_bound_of_continuousOn hνc
  exact ⟨ρ, V,
    { ρ_pos := hρ0
      three_ρ_lt := hρR
      smooth := hg
      nhd := ⟨annulus τ ε, isOpen_annulus τ ε, hW, fun x hx => ⟨(hεU hx).2, hm.1 x⟩⟩
      speed := hV }⟩

/-- The setting at `S_R` itself. -/
theorem exists_normalExpSetting {g : Metric3} {R : ℝ} (hR : 0 < R) (hg : ContDiff ℝ ∞ g)
    (hm : IsMetricOnBall g R) : ∃ ρ V : ℝ, NormalExpSetting g R ρ V :=
  exists_normalExpSetting_le hR le_rfl hg hm

/-- **The first gauge exists** for every pair of smooth metrics of the closed ball. -/
theorem exists_gaugeData_of_metric {g₁ g₂ : Metric3} {R : ℝ} (hR : 0 < R)
    (h₁ : ContDiff ℝ ∞ g₁) (hm₁ : IsMetricOnBall g₁ R) (h₂ : ContDiff ℝ ∞ g₂)
    (hm₂ : IsMetricOnBall g₂ R) : Nonempty (GaugeData g₁ g₂ R) := by
  obtain ⟨ρ₁, V₁, s₁⟩ := exists_normalExpSetting hR h₁ hm₁
  obtain ⟨ρ₂, V₂, s₂⟩ := exists_normalExpSetting hR h₂ hm₂
  exact exists_gaugeData s₁ s₂

namespace GaugeData

variable {g₁ g₂ : Metric3} {R : ℝ} (D : GaugeData g₁ g₂ R)

/-- `E₁`. -/
abbrev E₁ : E3 → E3 := normalExp g₁ R D.ρ₁ D.V₁

/-- `E₂`. -/
abbrev E₂ : E3 → E3 := normalExp g₂ R D.ρ₂ D.V₂

/-- `ψ₀ = E₂ ∘ E₁⁻¹`. -/
def ψ : E3 → E3 := fun x => D.E₂ (D.e₁.symm x)

/-- The source: where `E₁⁻¹` is defined and lands in the tube of `E₂`. -/
def src : Set E3 := D.e₁.target ∩ D.e₁.symm ⁻¹' annulus R D.η₂

include D in
theorem R_pos : 0 < R := D.set₁.rc_pos

theorem e₁_eq' {y : E3} (hy : y ∈ D.e₁.source) : D.e₁ y = D.E₁ y := D.e₁_eq hy

theorem e₂_eq' {y : E3} (hy : y ∈ D.e₂.source) : D.e₂ y = D.E₂ y := D.e₂_eq hy

theorem isOpen_src : IsOpen D.src :=
  D.e₁.isOpen_inter_preimage_symm (isOpen_annulus R D.η₂)

theorem mem_annulus_of_sphere {η : ℝ} (hη : 0 < η) {p : E3} (hp : ‖p‖ = R) :
    p ∈ annulus R η := by
  simp only [annulus, mem_ofPred_eq, hp, sub_self, abs_zero]; exact hη

theorem sphere_mem_source₁ {p : E3} (hp : ‖p‖ = R) : p ∈ D.e₁.source := by
  rw [D.e₁_source]; exact mem_annulus_of_sphere D.tube₁.pos hp

theorem e₁_sphere {p : E3} (hp : ‖p‖ = R) : D.e₁ p = p := by
  rw [D.e₁_eq (D.sphere_mem_source₁ hp)]
  exact normalExp_of_mem_sphere D.set₁ (by simpa using hp)

theorem sphere_mem_target₁ {p : E3} (hp : ‖p‖ = R) : p ∈ D.e₁.target := by
  have := D.e₁.map_source (D.sphere_mem_source₁ hp); rwa [D.e₁_sphere hp] at this

theorem e₁_symm_sphere {p : E3} (hp : ‖p‖ = R) : D.e₁.symm p = p := by
  have := D.e₁.left_inv (D.sphere_mem_source₁ hp); rwa [D.e₁_sphere hp] at this

theorem sphere_subset_src {p : E3} (hp : ‖p‖ = R) : p ∈ D.src :=
  ⟨D.sphere_mem_target₁ hp, by
    change D.e₁.symm p ∈ annulus R D.η₂
    rw [D.e₁_symm_sphere hp]; exact mem_annulus_of_sphere D.tube₂.pos hp⟩

theorem ψ_sphere {p : E3} (hp : ‖p‖ = R) : D.ψ p = p := by
  simp only [ψ, D.e₁_symm_sphere hp]
  exact normalExp_of_mem_sphere D.set₂ (by simpa using hp)

theorem symm_mem_source₁ {x : E3} (hx : x ∈ D.e₁.target) : D.e₁.symm x ∈ annulus R D.η₁ := by
  rw [← D.e₁_source]; exact D.e₁.map_target hx

/-- `E₁⁻¹` keeps the closed ball side. -/
theorem norm_symm_le {x : E3} (hx : x ∈ D.e₁.target) (hxR : ‖x‖ ≤ R) :
    ‖D.e₁.symm x‖ ≤ R := by
  by_contra h
  push Not at h
  have hy := D.symm_mem_source₁ hx
  have hout : R < ‖D.E₁ (D.e₁.symm x)‖ := D.tube₁.outside _ hy h
  have hE : D.E₁ (D.e₁.symm x) = x := by
    rw [← D.e₁_eq' (D.e₁.map_target hx)]; exact D.e₁.right_inv hx
  rw [hE] at hout; linarith

/-- `E₁⁻¹` keeps the open ball side. -/
theorem norm_symm_lt {x : E3} (hx : x ∈ D.e₁.target) (hxR : ‖x‖ < R) :
    ‖D.e₁.symm x‖ < R := by
  refine lt_of_le_of_ne (D.norm_symm_le hx hxR.le) fun h => ?_
  have hE : D.e₁ (D.e₁.symm x) = x := D.e₁.right_inv hx
  rw [D.e₁_sphere h] at hE
  rw [hE] at h; linarith

theorem norm_ψ_le {x : E3} (hx : x ∈ D.src) (hxR : ‖x‖ ≤ R) : ‖D.ψ x‖ ≤ R := by
  have hy := D.norm_symm_le hx.1 hxR
  rcases hy.lt_or_eq with h | h
  · exact (D.tube₂.inside _ hx.2 h).le
  · have hp : D.e₁.symm x ∈ sphere (0 : E3) R := by simpa using h
    simp only [ψ, normalExp_of_mem_sphere D.set₂ hp, h, le_refl]

/-- **S1**: the open ball side of the source goes into the open ball. -/
theorem norm_ψ_lt {x : E3} (hx : x ∈ D.src) (hxR : ‖x‖ < R) : ‖D.ψ x‖ < R :=
  D.tube₂.inside _ hx.2 (D.norm_symm_lt hx.1 hxR)

theorem contDiffOn_ψ : ContDiffOn ℝ ∞ D.ψ D.src := by
  have h2 : ContDiffOn ℝ ∞ D.E₂ (annulus R D.η₂) := D.tube₂.contDiffOn
  exact h2.comp (D.e₁_symm_smooth.mono inter_subset_left) fun x hx => hx.2

theorem injOn_ψ : InjOn D.ψ D.src := by
  intro x hx x' hx' h
  have h₂ : D.e₂ (D.e₁.symm x) = D.e₂ (D.e₁.symm x') := by
    rw [D.e₂_eq (by rw [D.e₂_source]; exact hx.2), D.e₂_eq (by rw [D.e₂_source]; exact hx'.2)]
    exact h
  have := D.e₂.injOn (by rw [D.e₂_source]; exact hx.2) (by rw [D.e₂_source]; exact hx'.2) h₂
  rw [← D.e₁.right_inv hx.1, ← D.e₁.right_inv hx'.1, this]

theorem differentiableAt_symm {x : E3} (hx : x ∈ D.e₁.target) :
    DifferentiableAt ℝ D.e₁.symm x :=
  (D.e₁_symm_smooth.contDiffAt (D.e₁.open_target.mem_nhds hx)).differentiableAt (by simp)

theorem differentiableAt_e₁ {y : E3} (hy : y ∈ D.e₁.source) : DifferentiableAt ℝ D.e₁ y :=
  (D.e₁_smooth.contDiffAt (D.e₁.open_source.mem_nhds hy)).differentiableAt (by simp)

theorem differentiableAt_E₂ {y : E3} (hy : y ∈ annulus R D.η₂) :
    DifferentiableAt ℝ D.E₂ y :=
  (D.tube₂.contDiffOn.contDiffAt ((isOpen_annulus R D.η₂).mem_nhds hy)).differentiableAt
    (by simp)

theorem differentiableAt_e₂_symm {y : E3} (hy : y ∈ annulus R D.η₂) :
    DifferentiableAt ℝ D.e₂.symm (D.E₂ y) := by
  have hs : y ∈ D.e₂.source := by rw [D.e₂_source]; exact hy
  rw [← D.e₂_eq' hs]
  exact (D.e₂_symm_smooth.contDiffAt (D.e₂.open_target.mem_nhds (D.e₂.map_source hs)))
    |>.differentiableAt (by simp)

theorem leftInv_E₂ {y : E3} (hy : y ∈ annulus R D.η₂) : D.e₂.symm ∘ D.E₂ =ᶠ[𝓝 y] id := by
  have hs : D.e₂.source ∈ 𝓝 y := D.e₂.open_source.mem_nhds (by rw [D.e₂_source]; exact hy)
  filter_upwards [hs] with z hz
  simp only [Function.comp_apply, id, ← D.e₂_eq' hz, D.e₂.left_inv hz]

theorem leftInv_symm {x : E3} (hx : x ∈ D.e₁.target) : D.e₁ ∘ D.e₁.symm =ᶠ[𝓝 x] id := by
  filter_upwards [D.e₁.open_target.mem_nhds hx] with z hz
  simp only [Function.comp_apply, id, D.e₁.right_inv hz]

theorem leftInv_e₁ {y : E3} (hy : y ∈ D.e₁.source) : D.e₁.symm ∘ D.e₁ =ᶠ[𝓝 y] id := by
  filter_upwards [D.e₁.open_source.mem_nhds hy] with z hz
  simp only [Function.comp_apply, id, D.e₁.left_inv hz]

theorem fderiv_ψ {x : E3} (hx : x ∈ D.src) :
    fderiv ℝ D.ψ x = (fderiv ℝ D.E₂ (D.e₁.symm x)).comp (fderiv ℝ D.e₁.symm x) :=
  fderiv_comp x (D.differentiableAt_E₂ hx.2) (D.differentiableAt_symm hx.1)

theorem fderiv_ψ_injective {x : E3} (hx : x ∈ D.src) :
    Function.Injective (fderiv ℝ D.ψ x) := by
  rw [D.fderiv_ψ hx, ContinuousLinearMap.coe_comp]
  refine Function.Injective.comp ?_ ?_
  · exact injective_fderiv_of_leftInverse (D.differentiableAt_E₂ hx.2)
      (D.differentiableAt_e₂_symm hx.2) (D.leftInv_E₂ hx.2)
  · have h := D.e₁.right_inv hx.1
    have hk : DifferentiableAt ℝ D.e₁ (D.e₁.symm x) := D.differentiableAt_e₁ (D.e₁.map_target hx.1)
    exact injective_fderiv_of_leftInverse (D.differentiableAt_symm hx.1) hk (D.leftInv_symm hx.1)

/-- **The first gauge** as a level map at `σ = R`. -/
def firstGauge : ShellEmbedding R R where
  toFun := D.ψ
  source := D.src
  isOpen_source := D.isOpen_src
  shell_subset := fun _ hz => D.sphere_subset_src (le_antisymm hz.2 hz.1)
  contDiffOn := D.contDiffOn_ψ
  injOn := D.injOn_ψ
  fderiv_injective := fun _ hz => D.fderiv_ψ_injective hz
  mapsTo_ball := fun _ hz hzR => D.norm_ψ_le hz hzR

theorem firstGauge_fix {p : E3} (hp : ‖p‖ = R) : D.firstGauge.toFun p = p := D.ψ_sphere hp

/-- **S1**: the first gauge maps the open ball side of its source into the open ball. -/
theorem firstGauge_norm_lt {x : E3} (hx : x ∈ D.firstGauge.source) (hxR : ‖x‖ < R) :
    ‖D.firstGauge.toFun x‖ < R := D.norm_ψ_lt hx hxR

/-! ## The derivative on `S_R` -/

theorem fderiv_E₁_sphere {p : E3} (hp : ‖p‖ = R) :
    fderiv ℝ D.E₁ p = sphereDeriv g₁ R p :=
  (hasFDerivAt_normalExp_sphere D.set₁ D.tube₁ (by simpa using hp)).fderiv

theorem fderiv_E₂_sphere {p : E3} (hp : ‖p‖ = R) :
    fderiv ℝ D.E₂ p = sphereDeriv g₂ R p :=
  (hasFDerivAt_normalExp_sphere D.set₂ D.tube₂ (by simpa using hp)).fderiv

theorem fderiv_e₁_sphere {p : E3} (hp : ‖p‖ = R) : fderiv ℝ D.e₁ p = sphereDeriv g₁ R p := by
  have hev : D.e₁ =ᶠ[𝓝 p] D.E₁ := by
    filter_upwards [D.e₁.open_source.mem_nhds (D.sphere_mem_source₁ hp)] with z hz
    exact D.e₁_eq' hz
  rw [hev.fderiv_eq, D.fderiv_E₁_sphere hp]

theorem sphereDeriv_tangent {g : Metric3} {p w : E3} (hw : inner ℝ p w = 0) :
    sphereDeriv g R p w = w := by
  simp [sphereDeriv_apply, hw]

theorem sphereDeriv_radial {g : Metric3} {p : E3} (hp : ‖p‖ = R) (hR : 0 < R) :
    sphereDeriv g R p p = -(R • inwardUnitMetricNormal3D g p) := by
  rw [sphereDeriv_apply, real_inner_self_eq_norm_sq, hp, smul_add, smul_smul]
  have h1 : R⁻¹ * R ^ 2 * R⁻¹ = 1 := by field_simp
  have h2 : R⁻¹ * R ^ 2 = R := by field_simp
  rw [h1, h2, one_smul]; abel

/-- `Dσ = (DE₁)⁻¹` on `S_R`, applied to `DE₁ v`. -/
theorem fderiv_symm_sphere_apply {p : E3} (hp : ‖p‖ = R) (v : E3) :
    fderiv ℝ D.e₁.symm p (sphereDeriv g₁ R p v) = v := by
  have hs := D.sphere_mem_source₁ hp
  have := fderiv_leftInverse_apply (D.differentiableAt_e₁ hs)
    (by rw [D.e₁_sphere hp]; exact D.differentiableAt_symm (D.sphere_mem_target₁ hp))
    (D.leftInv_e₁ hs) v
  rwa [D.e₁_sphere hp, D.fderiv_e₁_sphere hp] at this

theorem fderiv_ψ_sphere {p : E3} (hp : ‖p‖ = R) (v : E3) :
    fderiv ℝ D.ψ p v = sphereDeriv g₂ R p (fderiv ℝ D.e₁.symm p v) := by
  rw [D.fderiv_ψ (D.sphere_subset_src hp), ContinuousLinearMap.comp_apply, D.e₁_symm_sphere hp,
    D.fderiv_E₂_sphere hp]

/-- `Dψ₀ = id` on `T S_R`. -/
theorem fderiv_firstGauge_tangent {p w : E3} (hp : ‖p‖ = R) (hw : inner ℝ p w = 0) :
    fderiv ℝ D.firstGauge.toFun p w = w := by
  change fderiv ℝ D.ψ p w = w
  have h1 : fderiv ℝ D.e₁.symm p w = w := by
    have := D.fderiv_symm_sphere_apply hp w; rwa [sphereDeriv_tangent hw] at this
  rw [D.fderiv_ψ_sphere hp, h1, sphereDeriv_tangent hw]

/-- `Dψ₀ ν₁ = ν₂` on `S_R`. -/
theorem fderiv_firstGauge_normal {p : E3} (hp : ‖p‖ = R) :
    fderiv ℝ D.firstGauge.toFun p (inwardUnitMetricNormal3D g₁ p) =
      inwardUnitMetricNormal3D g₂ p := by
  change fderiv ℝ D.ψ p (inwardUnitMetricNormal3D g₁ p) = inwardUnitMetricNormal3D g₂ p
  have hR := D.R_pos
  have h1 : fderiv ℝ D.e₁.symm p (inwardUnitMetricNormal3D g₁ p) = -(R⁻¹ • p) := by
    have := D.fderiv_symm_sphere_apply hp (-(R⁻¹ • p))
    rw [map_neg, map_smul, sphereDeriv_radial hp hR, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ hR.ne', one_smul] at this
    exact this
  rw [D.fderiv_ψ_sphere hp, h1, map_neg, map_smul, sphereDeriv_radial hp hR, smul_neg, neg_neg,
    smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

include D in
/-- A point of `S_R` has `g₁` and `g₂` symmetric and coercive. -/
theorem coercive₁ {p : E3} (hp : ‖p‖ = R) :
    ∃ c₀, 0 < c₀ ∧ (∀ v : E3, c₀ * ‖v‖ ^ 2 ≤ g₁ p v v) ∧ ∀ u w : E3, g₁ p u w = g₁ p w u := by
  obtain ⟨W, -, hAW, hWc⟩ := D.set₁.nhd
  have hpW := D.set₁.sphere_subset hAW (by simpa using hp)
  obtain ⟨c₀, hc₀, hlo⟩ := exists_lower_of_isCoercive (hWc p hpW).1
  exact ⟨c₀, hc₀, hlo, (hWc p hpW).2⟩

include D in
theorem coercive₂ {p : E3} (hp : ‖p‖ = R) :
    ∃ c₀, 0 < c₀ ∧ (∀ v : E3, c₀ * ‖v‖ ^ 2 ≤ g₂ p v v) ∧ ∀ u w : E3, g₂ p u w = g₂ p w u := by
  obtain ⟨W, -, hAW, hWc⟩ := D.set₂.nhd
  have hpW := D.set₂.sphere_subset hAW (by simpa using hp)
  obtain ⟨c₀, hc₀, hlo⟩ := exists_lower_of_isCoercive (hWc p hpW).1
  exact ⟨c₀, hc₀, hlo, (hWc p hpW).2⟩

include D in
theorem p_ne_zero {p : E3} (hp : ‖p‖ = R) : p ≠ 0 := by
  rintro rfl; simp at hp; linarith [D.R_pos]

include D in
/-- Every vector is `a ν₁ + t` with `t ∈ T_p S_R`. -/
theorem decomp {p : E3} (hp : ‖p‖ = R) (v : E3) :
    ∃ a : ℝ, inner ℝ p (v - a • inwardUnitMetricNormal3D g₁ p) = 0 := by
  obtain ⟨c₀, hc₀, hlo, hs⟩ := D.coercive₁ hp
  have hin := inwardUnitMetricNormal3D_inward hc₀ hs hlo (D.p_ne_zero hp)
  refine ⟨inner ℝ p v / inner ℝ (inwardUnitMetricNormal3D g₁ p) p, ?_⟩
  rw [inner_sub_right, inner_smul_right, real_inner_comm (inwardUnitMetricNormal3D g₁ p) p]
  rw [div_mul_cancel₀ _ hin.ne, sub_self]

/-- **RULING 28**: `0 < ⟪Dψ₀(p) p, p⟫` on `S_R` (the radial direction stays outward). -/
theorem inner_fderiv_firstGauge_pos {p : E3} (hp : ‖p‖ = R) :
    0 < inner ℝ (fderiv ℝ D.firstGauge.toFun p p) p := by
  obtain ⟨c₁, hc₁, hlo₁, hs₁⟩ := D.coercive₁ hp
  obtain ⟨c₂, hc₂, hlo₂, hs₂⟩ := D.coercive₂ hp
  have hp0 := D.p_ne_zero hp
  have hin₁ := inwardUnitMetricNormal3D_inward hc₁ hs₁ hlo₁ hp0
  have hin₂ := inwardUnitMetricNormal3D_inward hc₂ hs₂ hlo₂ hp0
  obtain ⟨a, ha⟩ := D.decomp hp p
  have hsplit : p = a • inwardUnitMetricNormal3D g₁ p + (p - a • inwardUnitMetricNormal3D g₁ p) :=
    by abel
  have hD : fderiv ℝ D.firstGauge.toFun p
      (a • inwardUnitMetricNormal3D g₁ p + (p - a • inwardUnitMetricNormal3D g₁ p)) =
      a • inwardUnitMetricNormal3D g₂ p + (p - a • inwardUnitMetricNormal3D g₁ p) := by
    rw [map_add, map_smul, D.fderiv_firstGauge_normal hp, D.fderiv_firstGauge_tangent hp ha]
  rw [← hsplit] at hD
  have hpp : inner ℝ p p = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hp]
  have ha' : inner ℝ p p - a * inner ℝ (inwardUnitMetricNormal3D g₁ p) p = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_comm (inwardUnitMetricNormal3D g₁ p) p] at ha
    exact ha
  have hRpos := D.R_pos
  have hneg : a < 0 := by
    rw [hpp] at ha'
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h hin₁.le]
  have ha2 : inner ℝ (p - a • inwardUnitMetricNormal3D g₁ p) p = 0 := by
    rw [real_inner_comm]; exact ha
  rw [hD, inner_add_left, inner_smul_left, conj_trivial, ha2]
  nlinarith

/-- **`ψ₀^* g₂ = g₁` on `S_R`** when `g₂ = g₁` on tangent pairs (A1a-1's output). -/
theorem pull_firstGauge_eq
    (htan : ∀ z : E3, ‖z‖ = R → ∀ u w : E3, inner ℝ u z = 0 → inner ℝ w z = 0 →
      g₂ z u w = g₁ z u w) {p : E3} (hp : ‖p‖ = R) :
    pull D.firstGauge.toFun g₂ p = g₁ p := by
  obtain ⟨c₁, hc₁, hlo₁, hs₁⟩ := D.coercive₁ hp
  obtain ⟨c₂, hc₂, hlo₂, hs₂⟩ := D.coercive₂ hp
  have hp0 := D.p_ne_zero hp
  have hu₁ := inwardUnitMetricNormal3D_unit hc₁ hs₁ hlo₁ hp0
  have hu₂ := inwardUnitMetricNormal3D_unit hc₂ hs₂ hlo₂ hp0
  have ho₁ : ∀ t, inner ℝ t p = 0 → g₁ p (inwardUnitMetricNormal3D g₁ p) t = 0 := fun t ht =>
    inwardUnitMetricNormal3D_orth hc₁ hs₁ hlo₁ ht
  have ho₂ : ∀ t, inner ℝ t p = 0 → g₂ p (inwardUnitMetricNormal3D g₂ p) t = 0 := fun t ht =>
    inwardUnitMetricNormal3D_orth hc₂ hs₂ hlo₂ ht
  ext u w
  obtain ⟨a, ha⟩ := D.decomp hp u
  obtain ⟨b, hb⟩ := D.decomp hp w
  set t := u - a • inwardUnitMetricNormal3D g₁ p with ht
  set s := w - b • inwardUnitMetricNormal3D g₁ p with hs
  have ht' : inner ℝ t p = 0 := by rw [real_inner_comm]; exact ha
  have hs' : inner ℝ s p = 0 := by rw [real_inner_comm]; exact hb
  have hu : u = a • inwardUnitMetricNormal3D g₁ p + t := by rw [ht]; abel
  have hw : w = b • inwardUnitMetricNormal3D g₁ p + s := by rw [hs]; abel
  have hDu : fderiv ℝ D.firstGauge.toFun p u = a • inwardUnitMetricNormal3D g₂ p + t := by
    rw [hu, map_add, map_smul, D.fderiv_firstGauge_normal hp, D.fderiv_firstGauge_tangent hp ha]
  have hDw : fderiv ℝ D.firstGauge.toFun p w = b • inwardUnitMetricNormal3D g₂ p + s := by
    rw [hw, map_add, map_smul, D.fderiv_firstGauge_normal hp, D.fderiv_firstGauge_tangent hp hb]
  rw [pull_apply, D.firstGauge_fix hp, hDu, hDw, hu, hw]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  rw [hu₁, hu₂, ho₁ s hs', ho₂ s hs', hs₁ t, ho₁ t ht', hs₂ t, ho₂ t ht', htan p hp t s ht' hs']

/-! ## The normal gauge on a collar -/

/-- The inward `g₁`-normal field of the collar: the inward radial unit vector at `E₁⁻¹ x`,
pushed forward by `DE₁` (a `g₁`-unit vector by the Gauss lemma). -/
def normalPush (x : E3) : E3 :=
  -(fderiv ℝ D.E₁ (D.e₁.symm x) (‖D.e₁.symm x‖⁻¹ • D.e₁.symm x))

theorem fderiv_e₁_eq {y : E3} (hy : y ∈ D.e₁.source) : fderiv ℝ D.e₁ y = fderiv ℝ D.E₁ y := by
  have hev : D.e₁ =ᶠ[𝓝 y] D.E₁ := by
    filter_upwards [D.e₁.open_source.mem_nhds hy] with z hz
    exact D.e₁_eq' hz
  exact hev.fderiv_eq

/-- **Normal gauge**: on the whole source, `(ψ₀^* g₂ - g₁)(N, ·) = 0` for `N = normalPush`. -/
theorem pull_sub_normalPush {x : E3} (hx : x ∈ D.src) (w : E3) :
    (pull D.ψ g₂ x - g₁ x) (D.normalPush x) w = 0 := by
  set y := D.e₁.symm x with hy
  have hys : y ∈ D.e₁.source := D.e₁.map_target hx.1
  have hy₁ : y ∈ annulus R D.η₁ := by rw [← D.e₁_source]; exact hys
  have hy₂ : y ∈ annulus R D.η₂ := hx.2
  have hey : D.E₁ y = x := by rw [← D.e₁_eq' hys]; exact D.e₁.right_inv hx.1
  have hdk : DifferentiableAt ℝ D.e₁ y := D.differentiableAt_e₁ hys
  have hds : DifferentiableAt ℝ D.e₁.symm x := D.differentiableAt_symm hx.1
  -- `Dσ x ∘ DE₁ y = id` and `DE₁ y ∘ Dσ x = id`
  have hL : ∀ v, fderiv ℝ D.e₁.symm x (fderiv ℝ D.E₁ y v) = v := fun v => by
    have := fderiv_leftInverse_apply hdk (by rw [D.e₁.right_inv hx.1]; exact hds)
      (D.leftInv_e₁ hys) v
    rwa [D.e₁.right_inv hx.1, D.fderiv_e₁_eq hys] at this
  have hRi : ∀ v, fderiv ℝ D.E₁ y (fderiv ℝ D.e₁.symm x v) = v := fun v => by
    have := fderiv_leftInverse_apply hds hdk (D.leftInv_symm hx.1) v
    rwa [D.fderiv_e₁_eq hys] at this
  have hy0 : y ≠ 0 := ne_zero_of_mem_annulus (D.tube₁.le.trans D.set₁.ρ_lt.le) hy₁
  set n := ‖y‖⁻¹ • y with hn
  set v := fderiv ℝ D.e₁.symm x w with hv
  set l := inner ℝ n v with hl
  set t := v - l • n with ht
  have hnn : inner ℝ n n = 1 := by
    rw [hn, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hy0]
  have hyt : inner ℝ y t = 0 := by
    have : inner ℝ n t = 0 := by
      rw [ht, inner_sub_right, real_inner_smul_right, hnn, mul_one, hl, sub_self]
    rw [hn, real_inner_smul_left] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (inv_ne_zero (norm_ne_zero_iff.2 hy0))
    · exact h
  have hvsplit : v = l • n + t := by rw [ht]; abel
  obtain ⟨g1u, g1o⟩ := normalExp_gauss D.set₁ D.tube₁ hy₁
  obtain ⟨g2u, g2o⟩ := normalExp_gauss D.set₂ D.tube₂ hy₂
  have hN : fderiv ℝ D.e₁.symm x (D.normalPush x) = -n := by
    simp only [normalPush, ← hy, map_neg, hL]
    rfl
  -- the `g₂` side
  have h2 : pull D.ψ g₂ x (D.normalPush x) w = -l := by
    rw [pull_apply, D.fderiv_ψ hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hN, ← hv, hvsplit]
    simp only [ψ, ← hy, map_neg, map_add, map_smul, neg_apply, smul_eq_mul]
    rw [g2u, g2o t hyt]; ring
  -- the `g₁` side
  have hw : w = fderiv ℝ D.E₁ y v := (hRi w).symm
  have h1 : g₁ x (D.normalPush x) w = -l := by
    have hNP : D.normalPush x = -(fderiv ℝ D.E₁ y n) := rfl
    have g1u' : g₁ (D.E₁ y) (fderiv ℝ D.E₁ y n) (fderiv ℝ D.E₁ y n) = 1 := g1u
    have g1o' : g₁ (D.E₁ y) (fderiv ℝ D.E₁ y n) (fderiv ℝ D.E₁ y t) = 0 := g1o t hyt
    rw [hw, hvsplit, hNP, ← hey]
    simp only [map_neg, map_add, map_smul, neg_apply, smul_eq_mul]
    rw [g1u', g1o']; ring
  rw [sub_apply, sub_apply, h2, h1, sub_self]

/-- An open set containing `S_R` contains a collar `R - c ≤ ‖z‖ ≤ R`. -/
theorem exists_collar_subset {U : Set E3} (hU : IsOpen U) (hR : 0 < R)
    (hS : sphere (0 : E3) R ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ c < R ∧ outerShell3D (R - c) R ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : E3) R).exists_thickening_subset_open hU hS
  refine ⟨min (δ / 2) (R / 2), by positivity, by linarith [min_le_right (δ / 2) (R / 2)], ?_⟩
  intro z hz
  have hz1 : R - min (δ / 2) (R / 2) ≤ ‖z‖ := hz.1
  have hz2 : ‖z‖ ≤ R := hz.2
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hz1; linarith [min_le_right (δ / 2) (R / 2)]
  apply hsub
  rw [Metric.mem_thickening_iff]
  refine ⟨(R / ‖z‖) • z, ?_, ?_⟩
  · simp [norm_smul, abs_of_pos hR, norm_ne_zero_iff.2 hz0]
  · rw [dist_eq_norm]
    have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : z - (R / ‖z‖) • z = (1 - R / ‖z‖) • z := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    have he : |1 - R / ‖z‖| * ‖z‖ = R - ‖z‖ := by
      rw [show 1 - R / ‖z‖ = -((R - ‖z‖) / ‖z‖) by field_simp; ring, abs_neg,
        abs_div, abs_of_nonneg (by linarith), abs_of_pos hnz]
      field_simp
    rw [he]; linarith [min_le_left (δ / 2) (R / 2)]

/-- **The first gauge puts `ψ₀^* g₂` in the `g₁`-normal gauge on a collar**, for the field
`normalPush`. -/
theorem normalGauged_firstGauge :
    ∃ c : ℝ, 0 < c ∧ c < R ∧ outerShell3D (R - c) R ⊆ D.firstGauge.source ∧
      NormalGauged g₁ (pull D.firstGauge.toFun g₂) D.normalPush R (2 * c) := by
  obtain ⟨c, hc, hcR, hsub⟩ := exists_collar_subset D.isOpen_src D.R_pos
    fun p hp => D.sphere_subset_src (by simpa using hp)
  refine ⟨c, hc, hcR, hsub, fun z hz w => ?_⟩
  have hz' : z ∈ outerShell3D (R - c) R := by
    have : R - 2 * c / 2 = R - c := by ring
    rw [this] at hz; exact hz
  exact D.pull_sub_normalPush (hsub hz') w

/-- `e₁` is a good inverse in the sense of `LevelNormalField3D`. -/
theorem goodInverse : GoodInverse g₁ R D.ρ₁ D.V₁ D.e₁ :=
  ⟨D.set₁, D.η₁, D.tube₁, D.e₁_source, D.e₁_eq, D.e₁_target⟩

/-- **The first gauge puts `ψ₀^* g₂` in the `g₁`-normal gauge of the skeleton's field
`normalField g₁ R`** on a collar inside its source. -/
theorem normalGauged_normalField :
    ∃ c : ℝ, 0 < c ∧ c < R ∧ outerShell3D (R - c) R ⊆ D.firstGauge.source ∧
      NormalGauged g₁ (pull D.firstGauge.toFun g₂) (normalField g₁ R) R (2 * c) := by
  obtain ⟨ε, hε, hspec⟩ := normalField_spec D.goodInverse
  have hU : IsOpen (D.src ∩ annulus R ε) := D.isOpen_src.inter (isOpen_annulus R ε)
  obtain ⟨c, hc, hcR, hsub⟩ := exists_collar_subset hU D.R_pos fun p hp =>
    ⟨D.sphere_subset_src (by simpa using hp), mem_annulus_of_sphere hε (by simpa using hp)⟩
  refine ⟨c, hc, hcR, fun z hz => (hsub hz).1, fun z hz w => ?_⟩
  have hz' : z ∈ outerShell3D (R - c) R := by
    have : R - 2 * c / 2 = R - c := by ring
    rw [this] at hz; exact hz
  obtain ⟨hzs, hzA⟩ := hsub hz'
  obtain ⟨-, -, hN, -⟩ := hspec z hzA
  have hfield : normalField g₁ R z = -D.normalPush z := by
    rw [hN, normalPush, neg_neg]; rfl
  rw [hfield, map_neg, neg_apply, neg_eq_zero]
  exact D.pull_sub_normalPush hzs w

end GaugeData

end MathlibExt.Analysis.Scattering.LensFirstGauge3D
