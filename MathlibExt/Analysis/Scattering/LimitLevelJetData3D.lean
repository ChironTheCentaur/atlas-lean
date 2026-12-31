/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LimitLevelClosed3D
public import MathlibExt.Analysis.Scattering.IsometryJets3D

/-!
# The jet data of the limit level map (`BR-NL`, `L-B3c` from `L-B1`)

`LimitJetData` (`LimitLevelClosed3D`) is the analytic input of `closed_limit_of_jetData`: bounded
jets, an isometry carrying geodesic accelerations, and the jet equation with `C^∞` coefficients
near the gluing band, all for the common map `limMap τ Φ` of a coherent family of level maps on
the open shell `τ < ‖z‖ < R`. This file derives it from the isometry property of the family alone,
with `L-B1`'s jet lemmas (`IsometryJets3D`, #1741).

* `koszulForm_eq_koszulLin`: for the TRUE derivative field (`IsDerivField`), the Koszul form of
  the skeleton (`koszulForm Dg x v w = Dg x v w v - ½ Dg x v v w`) is `IsometryJets3D`'s
  `koszulLin g x v w` (the argument-order check of the handoff).
* `geod_of_isometry`: a `C²` isometry `g₁ → g₂` carries the `g₁`-geodesic acceleration `a` of `u`
  to the `g₂`-geodesic acceleration `D²Φ (u, u) + DΦ a` of `DΦ u` (Koszul form).
* `limitJetData_of_metrics`, `limitJetData_of_family`: `LimitJetData` with
  `A = √(C₁ / c₂)`, `B = isoJet2 c₁ c₂ C₁ M₁ M₂`, `Γᵢ = christoffelBil gᵢ` on `‖z‖ < R + δᵢ`
  (coercivity collars, `exists_coercive_collar`) and gluing width `s₀ = (R - τ) / 2`.
* `closed_limit_of_family`: the skeleton's `closed_limit` field from `PairHyp` and `0 < τ` only.

No mathematical novelty is claimed: an isometry maps the Levi-Civita connection of `g₁` to that of
`g₂` (do Carmo, *Riemannian Geometry*, Ch. 2).
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped ContDiff

@[expose] public section

noncomputable section

set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.LimitLevelJetData3D

open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
open MathlibExt.Analysis.Scattering.LimitLevelClosed3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D (pull pull_apply)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.IsometryJets3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance : CompleteSpace (𝔼 →L[ℝ] 𝔼) := FiniteDimensional.completeSpace ℝ _

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {R τ : ℝ}

/-! ### The two Koszul conventions agree for the true derivative field -/

/-- The true derivative field is `metricDeriv`. -/
theorem derivField_eq_metricDeriv {g : Form3D} {Dg : DForm3D} (hD : IsDerivField g Dg) {x : 𝔼}
    (hg : DifferentiableAt ℝ g x) (a b : 𝔼) : Dg x a b = metricDeriv g x a b :=
  (hD x a b).unique (hasFDerivAt_metric_apply hg a b)

/-- **Argument order check.** The skeleton's `koszulForm` of the true derivative field is
`IsometryJets3D`'s `koszulLin`. -/
theorem koszulForm_eq_koszulLin {g : Form3D} {Dg : DForm3D} (hD : IsDerivField g Dg) {x : 𝔼}
    (hg : DifferentiableAt ℝ g x) (v w : 𝔼) : koszulForm Dg x v w = koszulLin g x v w := by
  rw [koszulLin_apply]
  simp only [koszulForm, derivField_eq_metricDeriv hD hg]

/-! ### An isometry carries geodesic accelerations -/

/-- **Geodesics go to geodesics, at the level of accelerations.** If `a` is the
`g₁`-acceleration of `u` at `z` (`g₁ z a w + K₁(z, u) w = 0` for all `w`), then
`D²Φ z (u, u) + DΦ z a` is the `g₂`-acceleration of `DΦ z u` at `Φ z`. -/
theorem geod_of_isometry {Φ : 𝔼 → 𝔼} {U : Set 𝔼} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hiso : ∀ y ∈ U, ∀ a b, g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = g₁ y a b)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    {z : 𝔼} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ (Φ z))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hco₁ : ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hc₂ : 0 < c₂) (hco₂ : ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Φ z) w w)
    (hs₂ : ∀ a b, g₂ (Φ z) a b = g₂ (Φ z) b a) (u a : 𝔼)
    (ha : ∀ w, g₁ z a w + koszulForm Dg₁ z u w = 0) (w : 𝔼) :
    g₂ (Φ z) (fderiv ℝ (fderiv ℝ Φ) z u u + fderiv ℝ Φ z a) w +
      koszulForm Dg₂ (Φ z) (fderiv ℝ Φ z u) w = 0 := by
  have hae : a = christoffel g₁ (metricDeriv g₁) z u := by
    refine eq_of_coercive (g := g₁) hc₁ hco₁ fun w => ?_
    rw [metric_christoffel_apply (isCoercive_of_lower hc₁ hco₁), ← koszulForm_eq_koszulLin hD₁ hg₁]
    linarith [ha w]
  rw [isometry_fderiv2 hU hΦ hiso hz hg₁ hg₂ hc₁ hco₁ hc₂ hco₂ hs₂ u, hae, sub_add_cancel,
    metric_christoffel_apply (isCoercive_of_lower hc₂ hco₂), koszulForm_eq_koszulLin hD₂ hg₂]
  ring

/-! ### Coherence of derivatives follows from coherence of values -/

/-- Every point of the closed shell `σ ≤ ‖z‖ ≤ R` is a limit of the open shell. -/
theorem mem_closure_openShell_of_mem {σ : ℝ} (hσ : 0 < σ) (hσR : σ < R) {z : 𝔼}
    (hz : z ∈ outerShell3D σ R) : z ∈ closure (openShell σ R : Set 𝔼) := by
  rcases hz.1.eq_or_lt with h1 | h1
  · exact mem_closure_openShell hσ hσR h1.symm
  rcases hz.2.eq_or_lt with h2 | h2
  · have hR : 0 < R := hσ.trans hσR
    have hlt : σ / R < 1 := (div_lt_one hR).2 hσR
    refine mem_closure_of_tendsto (f := fun t : ℝ => t • z) (b := 𝓝[<] (1 : ℝ)) ?_ ?_
    · have : Tendsto (fun t : ℝ => t • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg hσ.le hR.le) ht.1
      have hn : ‖t • z‖ = t * R := by rw [norm_smul, Real.norm_of_nonneg ht0.le, h2]
      refine ⟨?_, ?_⟩
      · rw [hn]; exact (div_lt_iff₀ hR).1 ht.1
      · rw [hn]; nlinarith [ht.2]
  · exact subset_closure ⟨h1, h2⟩

/-- **Review N1.** Two maps `C¹` on open sets containing the closed shell `σ ≤ ‖z‖ ≤ R` that agree
on it have the same derivative on it (interior by germs, the two spheres by continuity). So the
derivative clause of the coherence hypothesis follows from the value clause. -/
theorem fderiv_eq_of_eqOn_shell {σ : ℝ} (hσ : 0 < σ) (hσR : σ < R) {f h : 𝔼 → 𝔼}
    {S T : Set 𝔼} (hS : IsOpen S) (hT : IsOpen T) (hf : ContDiffOn ℝ 1 f S)
    (hh : ContDiffOn ℝ 1 h T) (hsub : outerShell3D σ R ⊆ S ∩ T)
    (heq : ∀ z ∈ outerShell3D σ R, f z = h z) {z : 𝔼} (hz : z ∈ outerShell3D σ R) :
    fderiv ℝ f z = fderiv ℝ h z := by
  have hO : IsOpen (openShell σ R : Set 𝔼) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hint : ∀ y ∈ (openShell σ R : Set 𝔼), fderiv ℝ f y = fderiv ℝ h y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hO.mem_nhds hy)
      fun w hw => heq w ⟨hw.1.le, hw.2.le⟩)
  have := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_openShell_of_mem hσ hσR hz)
  have cf : ContinuousAt (fderiv ℝ f) z :=
    (hf.continuousOn_fderiv_of_isOpen hS le_rfl).continuousAt (hS.mem_nhds (hsub hz).1)
  have ch : ContinuousAt (fderiv ℝ h) z :=
    (hh.continuousOn_fderiv_of_isOpen hT le_rfl).continuousAt (hT.mem_nhds (hsub hz).2)
  exact tendsto_nhds_unique_of_eventuallyEq (cf.tendsto.mono_left nhdsWithin_le_nhds)
    (ch.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hint)

/-- The full coherence hypothesis of `closed_limit` from coherence of VALUES only (`0 < τ`). For
`σ' < R` the shell has interior (`fderiv_eq_of_eqOn_shell`); for `σ' = R` it is the sphere `S_R`,
where both maps have `ψ₀`'s derivative (`IsLevelMap`'s first clause). -/
theorem coh_of_values (hτ : 0 < τ) {ψ₀ : ShellEmbedding R R} {Φ : (σ : ℝ) → ShellEmbedding σ R}
    (hΦ : ∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ))
    (hval : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z) :
    ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z := by
  intro σ hσ σ' hσ' hle z hz
  refine ⟨hval σ hσ σ' hσ' hle z hz, ?_⟩
  rcases hσ'.2.lt_or_eq with hlt | heq
  · have h1 : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    exact fderiv_eq_of_eqOn_shell (hτ.trans hσ'.1) hlt (Φ σ).isOpen_source
      (Φ σ').isOpen_source ((Φ σ).contDiffOn.of_le h1) ((Φ σ').contDiffOn.of_le h1)
      (fun w hw => ⟨(Φ σ).shell_subset ⟨hle.trans hw.1, hw.2⟩, (Φ σ').shell_subset hw⟩)
      (hval σ hσ σ' hσ' hle) hz
  · have hzR : ‖z‖ = R := le_antisymm hz.2 (heq ▸ hz.1)
    rw [((hΦ σ hσ).1 z hzR).2, ((hΦ σ' hσ').1 z hzR).2]

/-! ### The jet data of the limit map -/

/-- **`LimitJetData` from the metric hypotheses.** For a coherent family of level maps on
`(τ, R]` between two smooth metrics on the ball with their true derivative fields, the common map
`limMap τ Φ` has `L-B1`'s jet data on the open shell `τ < ‖z‖ < R`. -/
theorem limitJetData_of_metrics (hτ : 0 < τ) (hτR : τ < R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hm₁ : IsMetricOnBall g₁ R)
    (hm₂ : IsMetricOnBall g₂ R) (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (ψ₀ : ShellEmbedding R R)
    (Φ : (σ : ℝ) → ShellEmbedding σ R) (hΦ : ∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ))
    (hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z) :
    LimitJetData g₁ g₂ Dg₁ Dg₂ τ R Φ := by
  set Ψ := limMap τ Φ with hΨ
  set O : Set 𝔼 := openShell τ R with hOdef
  have hOo : IsOpen O :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  -- step 1: locally one level map; smooth and an isometry on the open shell
  have hloc : ∀ z ∈ O, Ψ =ᶠ[𝓝 z] (Φ ((τ + ‖z‖) / 2)).toFun := fun z hz =>
    limMap_eventuallyEq hcoh hz
  have hsrc : ∀ z ∈ O, z ∈ (Φ ((τ + ‖z‖) / 2)).source := fun z hz =>
    (Φ _).shell_subset ⟨by linarith [hz.1], hz.2.le⟩
  have hsmooth : ContDiffOn ℝ ∞ Ψ O := fun z hz =>
    (((Φ _).contDiffOn.contDiffAt ((Φ _).isOpen_source.mem_nhds (hsrc z hz))).congr_of_eventuallyEq
      (hloc z hz)).contDiffWithinAt
  have hC2 : ContDiffOn ℝ 2 Ψ O := hsmooth.of_le h2
  have hiso : ∀ y ∈ O, ∀ a b, g₂ (Ψ y) (fderiv ℝ Ψ y a) (fderiv ℝ Ψ y b) = g₁ y a b := by
    intro y hy a b
    have e := (pull_congr (G := g₂) (hloc y hy)).trans
      ((hΦ _ (mid_mem hy)).2.1 y ⟨by linarith [hy.1], hy.2.le⟩)
    simpa only [pull_apply] using congrArg (fun F => F a b) e
  have himg : ∀ z ∈ O, ‖Ψ z‖ ≤ R := fun z hz => (Φ _).mapsTo_ball z (hsrc z hz) hz.2.le
  -- step 2: constants
  have hR0 : 0 ≤ R := (hτ.trans hτR).le
  obtain ⟨δ₁, hδ₁, c₁, hc₁, hco₁⟩ := exists_coercive_collar hR0 hg₁.continuous hm₁.2
  obtain ⟨δ₂, hδ₂, c₂, hc₂, hco₂⟩ := exists_coercive_collar hR0 hg₂.continuous hm₂.2
  have hK := isCompact_closedBall (0 : 𝔼) R
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hg₁.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hg₁.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (hg₂.continuous_fderiv (by simp)).continuousOn
  have hball : ∀ z ∈ O, z ∈ closedBall (0 : 𝔼) R := fun z hz => mem_closedBall_zero_iff.2 hz.2.le
  have hballΨ : ∀ z ∈ O, Ψ z ∈ closedBall (0 : 𝔼) R := fun z hz =>
    mem_closedBall_zero_iff.2 (himg z hz)
  have hco₁O : ∀ z ∈ O, ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w := fun z hz =>
    hco₁ z (by linarith [hz.2])
  have hco₂O : ∀ z ∈ O, ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Ψ z) w w := fun z hz =>
    hco₂ _ (by linarith [himg z hz])
  have hd₁ : ∀ x, DifferentiableAt ℝ g₁ x := fun x => (hg₁.differentiable (by simp)) x
  have hd₂ : ∀ x, DifferentiableAt ℝ g₂ x := fun x => (hg₂.differentiable (by simp)) x
  -- step 3: the jet bounds
  have J : ShellJets Ψ (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ)) τ R (Real.sqrt (C₁ / c₂))
      (isoJet2 c₁ c₂ C₁ M₁ M₂) :=
    { hτ := hτ
      hτρ := hτR
      d1 := fun z hz => ((hC2.contDiffAt (hOo.mem_nhds hz)).differentiableAt
        (by norm_num)).hasFDerivAt
      d2 := fun z hz => (((hC2.contDiffAt (hOo.mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      b1 := fun z hz => isometry_norm_fderiv_le (hiso z hz) hc₂ (hco₂O z hz) (hC₁ z (hball z hz))
      b2 := fun z hz => isometry_norm_fderiv2_le hOo hC2 hiso hz (hd₁ z) (hd₂ _) hc₁ (hco₁O z hz)
        hc₂ (hco₂O z hz) (hm₂.1 _) (hC₁ z (hball z hz)) (hM₁ z (hball z hz))
        (hM₂ _ (hballΨ z hz)) }
  -- step 5: geodesics
  have I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ)) τ R :=
    { iso := hiso
      geod := fun z hz u a ha w => geod_of_isometry hOo hC2 hiso hD₁ hD₂ hz (hd₁ z) (hd₂ _) hc₁
        (hco₁O z hz) hc₂ (hco₂O z hz) (hm₂.1 _) u a ha w }
  -- step 4: the jet equation with smooth Christoffel coefficients
  have hΓ : ∀ {g : Form3D} {δ c : ℝ}, ContDiff ℝ ∞ g →
      (∀ z : 𝔼, ‖z‖ < R + δ → ∀ v : 𝔼, c * ‖v‖ ^ 2 ≤ g z v v) → 0 < c →
      ContDiffOn ℝ ∞ (christoffelBil g) (ball (0 : 𝔼) (R + δ)) := fun hg hco hc =>
    contDiffOn_christoffelBil isOpen_ball (hg.of_le le_rfl).contDiffOn
      fun x hx => isCoercive_of_lower hc (hco x (mem_ball_zero_iff.1 hx))
  refine ⟨_, _, J, I, christoffelBil g₁, christoffelBil g₂, ball 0 (R + δ₁), ball 0 (R + δ₂),
    (R - τ) / 2, fun z hz u w => ?_, isOpen_ball, isOpen_ball, hΓ hg₁ hco₁ hc₁,
    hΓ hg₂ hco₂ hc₂, by linarith, by linarith, fun z _ hz => ?_, fun z hz₁ hz₂ => ?_⟩
  · exact isometry_fderiv2_bil hOo hC2 hiso hz (hd₁ z) (hd₂ _) hc₁ (hco₁O z hz) hc₂
      (hco₂O z hz) (hm₂.1 _) u w
  · exact mem_ball_zero_iff.2 (by linarith)
  · exact mem_ball_zero_iff.2 ((norm_shellExt_le J himg ⟨hz₁, by linarith⟩).trans_lt
      (by linarith))

/-- **`limitJetData_of_family`: `L-B1`'s data for the limit map, from `PairHyp`.** -/
theorem limitJetData_of_family {r₀ : ℝ} (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R)
    (ψ₀ : ShellEmbedding R R) (hτ : 0 < τ) (hτR : τ < R)
    (Φ : (σ : ℝ) → ShellEmbedding σ R) (hΦ : ∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ))
    (hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z) :
    LimitJetData g₁ g₂ Dg₁ Dg₂ τ R Φ :=
  limitJetData_of_metrics hτ hτR H.smooth₁ H.smooth₂ H.metric₁ H.metric₂ H.deriv₁ H.deriv₂ ψ₀ Φ
    hΦ hcoh

/-- **The skeleton's `closed_limit`, from `PairHyp` and `0 < τ` (RULING 29) alone.** -/
theorem closed_limit_of_family {r₀ : ℝ} (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R)
    (ψ₀ : ShellEmbedding R R) (hψ₀ : GoodFirstGauge g₁ g₂ ψ₀) (τ : ℝ) (hτI : τ ∈ Ico r₀ R)
    (hτ : 0 < τ)
    (Φ : (σ : ℝ) → ShellEmbedding σ R) (hΦ : ∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ))
    (hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z) :
    ∃ Ψ : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ :=
  closed_limit_of_jetData H ψ₀ hψ₀ τ hτI hτ Φ hΦ hcoh
    (limitJetData_of_family H ψ₀ hτ hτI.2 Φ hΦ hcoh)

/-- **The skeleton field `closed_limit`, verbatim** (`NonlinearRigidityInputs.closed_limit`):
`closed_limit_of_family` with `0 < τ` from `PairHyp.pos` (RULING 29) and `r₀ ≤ τ`. -/
theorem closed_limit_field {r₀ : ℝ} : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R,
    GoodFirstGauge g₁ g₂ ψ₀ → ∀ τ ∈ Ico r₀ R, ∀ Φ : (σ : ℝ) → ShellEmbedding σ R,
    (∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ)) →
    (∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z) →
    ∃ Ψ : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ :=
  fun H ψ₀ hψ₀ τ hτI Φ hΦ hcoh =>
    closed_limit_of_family H ψ₀ hψ₀ τ hτI (H.pos.trans_le hτI.1) Φ hΦ hcoh

end MathlibExt.Analysis.Scattering.LimitLevelJetData3D
