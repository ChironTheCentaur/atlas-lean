/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearIdentityField3D
public import MathlibExt.Analysis.Scattering.CollarLensLocalisation3D
public import MathlibExt.Analysis.Scattering.FoliationMargin3D
public import MathlibExt.Analysis.Scattering.LensCutoffMetric3D

/-!
# The collar-lens field of the nonlinear rigidity skeleton

The skeleton field `collar_lens` (rung `L-B5`, RULING 12) asks, for a level map `Ψ` at level
`τ ∈ (r₀, R]` defined near the shell `σ ≤ ‖z‖ ≤ R`, `σ < τ`, a collar width `c > 0` with
`σ ≤ τ - c`, a derivative field `DG` of the carried metric `G = carried g₁ g₂ Ψ` on that shell,
and lens data for `G` on the chords of `[max r₀ (τ - c), R]`.

It is `CollarLensLocalisation3D.collar_lens_data` (which takes `τ ≤ R`, so `τ = R` is included),
with every hypothesis supplied here:

* the margin `hM` from `FoliationMargin3D.quantMargin_of_tangentMargin` on `[max σ 0, R]`, the
  tangent margin on `[τ, R]` from `PairHyp.foliation₁` (there `G = g₁` and `DG = Dg₁`);
* the upper bound `hU` from coercivity and a derivative bound of `g₁` on the ball;
* the depth conditions by choosing `c` small;
* continuation `hE` and uniqueness `hUG` for `G` through its blend `Gb = blendMetric χ G`, which is
  `C²` on `E3` and equals `G` near the shell (Lipschitz bounds on the compact shell);
* uniqueness `hU₂` for `g₂` on the ball and the push-forward `hP` by `Ψ`;
* the lens hypothesis from `PairHyp.lens` (same clauses, smaller shell).

No novelty is claimed.
-/

set_option autoImplicit false

open Set Metric Filter Topology
open scoped ContDiff

@[expose] public section

noncomputable section

set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.NonlinearCollarLensField3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D (pull pull_apply)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (E3 Form3D CollarMetricBounds IsUnitShellGeodesic3D DerivLipschitz)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D (metricD metricD_apply)
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D (carried_symm)
open MathlibExt.Analysis.Scattering.NonlinearIdentityField3D
open MathlibExt.Analysis.Scattering.CollarLensLocalisation3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D (SameLensCovector CoerciveOnBall)
open MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D (SameLensDataIn)
open MathlibExt.Analysis.Scattering.FoliationMargin3D (quantMargin_of_tangentMargin
  norm_fderiv_apply_le)
open MathlibExt.Analysis.Scattering.LensCutoffMetric3D (exists_coerciveOnBall_of_continuousOn)

local instance instNACGForm : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
local instance instNSForm : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance

/-! ## Generic lemmas -/

/-- A derivative field of a form differentiable at `x` is read off its Fréchet derivative. -/
theorem derivField_apply_eq {G : Form3D} {DG : DForm3D} {x : E3} (hd : DifferentiableAt ℝ G x)
    (hD : ∀ a b : E3, HasFDerivAt (fun y => G y a b) (DG x a b) x) (a b d : E3) :
    DG x a b d = fderiv ℝ G x d a b := by
  have h2 : HasFDerivAt (fun y => G y a)
      ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).comp (fderiv ℝ G x)) x :=
    (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).hasFDerivAt.comp x hd.hasFDerivAt
  have h1 : HasFDerivAt (fun y => G y a b) (metricD G x a b) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h2
  rw [(hD a b).unique h1, metricD_apply]

/-- The Fréchet derivative field of a form differentiable at `x` is a derivative field there. -/
theorem hasFDerivAt_fderiv_apply {G : Form3D} {x : E3} (hd : DifferentiableAt ℝ G x) (a b : E3) :
    HasFDerivAt (fun y => G y a b) (fderiv ℝ (fun y => G y a b) x) x :=
  ((hd.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)).hasFDerivAt

/-- The derivative of a `C²` form is Lipschitz on a compact set, in the form used by
`DerivLipschitz` and `geodesicContinues_of_bounds`. -/
theorem exists_fderiv_lip {g : Form3D} (hg : ContDiff ℝ 2 g) {s : Set E3} (hs : IsCompact s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ a b d : E3,
      |fderiv ℝ g y d a b - fderiv ℝ g x d a b| ≤ K * ‖y - x‖ * ‖a‖ * ‖b‖ * ‖d‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨K, hK⟩ :=
    (h1.locallyLipschitz.locallyLipschitzOn (s := s)).exists_lipschitzOnWith_of_compact hs
  refine ⟨K, K.2, fun x hx y hy a b d => ?_⟩
  have hd : ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ K * ‖y - x‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hK.dist_le_mul y hy x hx
  have he : fderiv ℝ g y d a b - fderiv ℝ g x d a b = (fderiv ℝ g y - fderiv ℝ g x) d a b := by
    simp
  rw [he]
  calc |(fderiv ℝ g y - fderiv ℝ g x) d a b|
      ≤ ‖fderiv ℝ g y - fderiv ℝ g x‖ * ‖d‖ * ‖a‖ * ‖b‖ := norm_fderiv_apply_le _ d a b
    _ ≤ K * ‖y - x‖ * ‖d‖ * ‖a‖ * ‖b‖ := by gcongr
    _ = K * ‖y - x‖ * ‖a‖ * ‖b‖ * ‖d‖ := by ring

/-- `DerivLipschitz` for the true derivative field of a `C²` form on the closed ball. -/
theorem exists_derivLipschitz {g : Form3D} {Dg : DForm3D} {R : ℝ} (hg : ContDiff ℝ 2 g)
    (hD : IsDerivField g Dg) : ∃ K : ℝ, 0 ≤ K ∧ DerivLipschitz Dg R K := by
  obtain ⟨K, hK0, hK⟩ := exists_fderiv_lip hg (isCompact_closedBall (0 : E3) R)
  refine ⟨K, hK0, fun x hx y hy a b d => ?_⟩
  have hdo : Differentiable ℝ g := hg.differentiable (by norm_num)
  rw [derivField_apply_eq (hdo y) (hD y), derivField_apply_eq (hdo x) (hD x)]
  exact hK x hx y hy a b d

/-- **The upper bound `CollarUpper`** from a lower bound `c₀` and a derivative bound `M` on the
shell: `‖v‖² ≤ 1/c₀` for unit `v`, and the geodesic equation at `w = a` gives
`c₀ ‖a‖² ≤ (3/2) M ‖v‖² ‖a‖`. -/
theorem collarUpper_of_bounds {g : Form3D} {Dg : DForm3D} {ρ R c₀ M : ℝ} (hc₀ : 0 < c₀)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hlo : ∀ z : E3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ∀ w, c₀ * ‖w‖ ^ 2 ≤ g z w w)
    (hbd : ∀ z : E3, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ∀ u v w, |Dg z u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖) :
    CollarUpper g Dg ρ R (1 / c₀ + R * (3 / 2 * M / c₀ ^ 2) + 1) := by
  intro z v a hρ hzR hv ha
  have hv2 : ‖v‖ ^ 2 ≤ 1 / c₀ := by
    rw [le_div_iff₀ hc₀]; have := hlo z hρ hzR v; rw [hv] at this; linarith
  have hk : g z a a = -(Dg z v a v - 1 / 2 * Dg z v v a) := by
    have := ha a; simp only [koszulForm] at this; linarith
  have h1 := abs_le.mp (hbd z hρ hzR v a v)
  have h2 := abs_le.mp (hbd z hρ hzR v v a)
  have hlow := hlo z hρ hzR a
  have hA : c₀ * ‖a‖ ^ 2 ≤ 3 / 2 * M * ‖v‖ ^ 2 * ‖a‖ := by nlinarith
  have hna : ‖a‖ ≤ 3 / 2 * M / c₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    rcases (norm_nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0]; nlinarith
    · have h3 : c₀ * ‖a‖ ≤ 3 / 2 * M * ‖v‖ ^ 2 := by
        by_contra hc; push Not at hc; nlinarith
      have h4 : c₀ * ‖v‖ ^ 2 ≤ 1 := by rw [le_div_iff₀ hc₀] at hv2; linarith
      nlinarith
  have hin : inner ℝ z a ≤ R * (3 / 2 * M / c₀ ^ 2) :=
    (real_inner_le_norm z a).trans (mul_le_mul hzR hna (norm_nonneg a) hR)
  linarith

/-! ## The carried metric above the level -/

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}

/-- On `‖z‖ ≥ τ` the carried metric of a level map at `τ` is `g₁`. -/
theorem carried_eq_of_level {ψ₀ : ShellEmbedding R R} {τ σ : ℝ} {Ψ : ShellEmbedding σ R}
    (hL : IsLevelMap g₁ g₂ ψ₀ τ Ψ) (hστ : σ ≤ τ) {z : E3} (hz : τ ≤ ‖z‖) :
    carried g₁ g₂ Ψ z = g₁ z := by
  rcases le_or_gt ‖z‖ R with hzR | hzR
  · rw [carried_eq_pull Ψ (Ψ.shell_subset ⟨hστ.trans hz, hzR⟩) hzR]; exact hL.2.1 z ⟨hz, hzR⟩
  · exact carried_eq_of_lt Ψ hzR

/-- The lens relation on `[r₀, R]` gives `SameLensCovector` on any thinner shell `[r, R]`. -/
theorem sameLensCovector_of_relation (h : SameLensRelation g₁ g₂ Dg₁ Dg₂ r₀ R) {r : ℝ}
    (hr : r₀ ≤ r) : SameLensCovector g₁ g₂ Dg₁ Dg₂ r R := by
  intro γ γ' γ'' T hγ h1 h2
  obtain ⟨η, η', η'', hη, e1, c1, e2, c2⟩ := h γ γ' γ'' T (unitShellGeodesic_mono hγ hr) h1 h2
  exact ⟨η, η', η'', hη, e1, e2, c1, c2⟩

/-- **The collar width.** For `A, τ, κ > 0`, `B ≥ 0` and `0 ≤ ρ₁ < τ`, `r₀ < τ`, a width `c > 0`
below `(τ - r₀) / 2` and `(τ - ρ₁) / 2` meets both depth conditions of `collar_lens_data`. -/
theorem exists_collar_depth {A τ κ' B ρ₁ r₀ : ℝ} (hA : 0 < A) (hτ0 : 0 < τ) (hκ' : 0 < κ')
    (hB : 0 ≤ B) (hρ₁0 : 0 ≤ ρ₁) (hρ₁τ : ρ₁ < τ) (hr₀ : r₀ < τ) :
    ∃ c > 0, c ≤ (τ - r₀) / 2 ∧ c ≤ (τ - ρ₁) / 2 ∧ B * Real.sqrt (dipSq A τ c) ≤ κ' ∧
      dipSq A τ c < 2 * κ' * (τ ^ 2 - ρ₁ ^ 2) := by
  have hgap : 0 < τ ^ 2 - ρ₁ ^ 2 := by nlinarith
  set D := 8 * A * τ with hDdef
  have hD0 : 0 < D := by positivity
  set c := min (min ((τ - r₀) / 2) ((τ - ρ₁) / 2))
    (min (κ' ^ 2 / ((B + 1) ^ 2 * D)) (κ' * (τ ^ 2 - ρ₁ ^ 2) / D)) with hcdef
  have hB1 : 0 < B + 1 := by linarith
  have hc0 : 0 < c := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ (τ - r₀) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ (τ - ρ₁) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ κ' ^ 2 / ((B + 1) ^ 2 * D) := (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ κ' * (τ ^ 2 - ρ₁ ^ 2) / D := (min_le_right _ _).trans (min_le_right _ _)
  have hdip : dipSq A τ c ≤ D * c := by
    unfold dipSq; rw [hDdef]; nlinarith [mul_pos hA hc0, mul_pos hA (mul_pos hc0 hc0)]
  have hdepth' : dipSq A τ c < 2 * κ' * (τ ^ 2 - ρ₁ ^ 2) := by
    have := (le_div_iff₀ hD0).1 hc4
    nlinarith [mul_pos hκ' hgap]
  have hdepth : B * Real.sqrt (dipSq A τ c) ≤ κ' := by
    have h3 := (le_div_iff₀ (by positivity : 0 < (B + 1) ^ 2 * D)).1 hc3
    have hs : Real.sqrt (dipSq A τ c) ≤ κ' / (B + 1) := by
      rw [show κ' / (B + 1) = Real.sqrt ((κ' / (B + 1)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [div_pow, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hdip (sq_nonneg (B + 1))
      nlinarith
    calc B * Real.sqrt (dipSq A τ c) ≤ B * (κ' / (B + 1)) := mul_le_mul_of_nonneg_left hs hB
      _ ≤ κ' := by
        have hk : 0 ≤ κ' := hκ'.le
        have e : B * (κ' / (B + 1)) = κ' - κ' / (B + 1) := by field_simp; ring
        rw [e]; linarith [div_nonneg hk hB1.le]
  exact ⟨c, hc0, hc1, hc2, hdepth, hdepth'⟩

/-! ## The skeleton field -/

/-- **The skeleton field `collar_lens`** (`L-B5`), statement verbatim from
`NonlinearRigidityInputs.collar_lens`, for every level `τ ∈ (r₀, R]` (including `τ = R`). -/
theorem collar_lens_field : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R,
    GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ ∈ Ioc r₀ R, ∀ σ < τ, ∀ Ψ : ShellEmbedding σ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    ∃ c > 0, σ ≤ τ - c ∧ ∃ DG : DForm3D, IsDerivFieldOn (carried g₁ g₂ Ψ) DG (outerShell3D σ R) ∧
      CollarLensData g₁ (carried g₁ g₂ Ψ) Dg₁ DG (max r₀ (τ - c)) σ R := by
  intro H ψ₀ hψ₀ τ hτ σ hστ Ψ hL
  set G := carried g₁ g₂ Ψ with hGdef
  have hR : 0 < R := H.pos.trans H.lt
  have hτ0 : 0 < τ := H.pos.trans hτ.1
  have hσR : σ ≤ R := hστ.le.trans hτ.2
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  -- S1, S2: `G` smooth on an open `U ⊇ [σ, R]`, positive definite on `[σ, R]`
  obtain ⟨U, hU, hKU, hGU⟩ := exists_nhd_shell_carried H hL
  have hGdU : ∀ x ∈ U, DifferentiableAt ℝ G x := fun x hx =>
    (hGU.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  set DG : DForm3D := fun x a b => fderiv ℝ (fun y => G y a b) x with hDGdef
  have hDGU : ∀ x ∈ U, ∀ a b : E3, HasFDerivAt (fun y => G y a b) (DG x a b) x :=
    fun x hx a b => hasFDerivAt_fderiv_apply (hGdU x hx) a b
  have hDG : IsDerivFieldOn G DG (outerShell3D σ R) := fun x hx => hDGU x (hKU hx)
  have hG_out : ∀ z : E3, τ ≤ ‖z‖ → G z = g₁ z := fun z hz => carried_eq_of_level hL hστ.le hz
  -- the margin: quantMargin on `[max σ 0, R]`, tangent margin on `[τ, R]` from `foliation₁`
  obtain ⟨κ, hκ, hfol⟩ := H.foliation₁
  have hsub : ∀ z : E3, max σ 0 ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ outerShell3D σ R := fun z h1 h2 =>
    ⟨(le_max_left _ _).trans h1, h2⟩
  obtain ⟨ρ₁, hσρ₁, hρ₁τ, κ', hκ', B, hB, hmarg⟩ := quantMargin_of_tangentMargin (E := E3) hU hGU
    hDGU (ρ₀ := max σ 0) (max_lt hστ hτ0) (fun z hz => hKU (hsub z hz.1 hz.2))
    (fun z hz v hv => carried_pos H Ψ (hsub z hz.1 hz.2) hv) hκ
    (fun z v a hτz hzR hzv hv ha => by
      have hGz := hG_out z hτz
      have hDz : DG z = Dg₁ z := derivField_eq_of_out hτ0 hG_out
        (hDGU z (hKU ⟨hστ.le.trans hτz, hzR⟩)) H.deriv₁ hτz
      refine hfol ‖z‖ ⟨hτ.1.le.trans hτz, hzR⟩ (hτ0.trans_le hτz) z v a rfl hzv
        (by rw [← hGz]; exact hv) fun w => ?_
      have := ha w
      rw [← hGz]
      simp only [koszulForm, hDz] at this ⊢
      exact this)
  have hρ₁0 : 0 ≤ ρ₁ := (le_max_right _ _).trans hσρ₁
  have hσρ₁' : σ ≤ ρ₁ := (le_max_left _ _).trans hσρ₁
  have hρ₁R : ρ₁ < R := hρ₁τ.trans_le hτ.2
  have hsh : ∀ z ∈ outerShell3D ρ₁ R, z ∈ outerShell3D σ R := fun z hz =>
    ⟨hσρ₁'.trans hz.1, hz.2⟩
  -- coercivity and bounds of the known metrics on the ball
  obtain ⟨c₁, hc₁⟩ := exists_coerciveOnBall_of_continuousOn H.smooth₁.continuous.continuousOn
    fun z hz v hv => H.metric₁.2 z hz v hv
  obtain ⟨c₂, hc₂⟩ := exists_coerciveOnBall_of_continuousOn H.smooth₂.continuous.continuousOn
    fun z hz v hv => H.metric₂.2 z hz v hv
  obtain ⟨C₁, M₁, hM₁, hb₁⟩ := collarMetricBounds_of_smooth (σ := 0) (R := R)
    (H.smooth₁.of_le h2) H.metric₁.1 H.deriv₁ fun x hx w => hc₁.2 x hx.2 w
  obtain ⟨C₂, M₂, hM₂, hb₂⟩ := collarMetricBounds_of_smooth (σ := 0) (R := R)
    (H.smooth₂.of_le h2) H.metric₂.1 H.deriv₂ fun x hx w => hc₂.2 x hx.2 w
  -- the upper bound `A` of `g₁` and the choice of the collar width `c`
  have hc₁0 : 0 < c₁ := hc₁.1
  set A := 1 / c₁ + R * (3 / 2 * M₁ / c₁ ^ 2) + 1 with hAdef
  have hA : 0 < A := by positivity
  have hU₁ : ∀ ρ : ℝ, CollarUpper g₁ Dg₁ ρ R A := fun ρ =>
    collarUpper_of_bounds hc₁0 hM₁ hR.le (fun z _ hzR w => hc₁.2 z hzR w)
      fun z _ hzR u v w => hb₁.deriv_bd z ⟨norm_nonneg z, hzR⟩ u v w
  obtain ⟨c, hc0, hc1, hc2, hdepth, hdepth'⟩ := exists_collar_depth hA hτ0 hκ' hB hρ₁0 hρ₁τ hτ.1
  -- the remaining inputs of `collar_lens_data`
  have hlens : SameLensCovector g₁ g₂ Dg₁ Dg₂ (τ - c) R :=
    sameLensCovector_of_relation H.lens (by linarith)
  have hGd' : HasDerivFieldOn G DG (outerShell3D ρ₁ R) := fun x hx => hDG x (hsh x hx)
  have hfix : ∀ z : E3, ‖z‖ = R → Ψ.toFun z = z := fun z hz =>
    ((hL.1 z hz).1).trans (hψ₀.1 z hz)
  have hSR : ∀ z : E3, ‖z‖ = R → z ∈ Ψ.source := fun z hz =>
    Ψ.shell_subset ⟨by rw [hz]; exact hσR, hz.le⟩
  have hΨd : ∀ z : E3, ‖z‖ = R → DifferentiableAt ℝ Ψ.toFun z := fun z hz =>
    Ψ.differentiableAt (hSR z hz)
  have hpull : ∀ z : E3, ‖z‖ = R → pull Ψ.toFun g₂ z = G z := fun z hz =>
    (carried_eq_pull Ψ (hSR z hz) hz.le).symm
  have hinj : InjOn Ψ.toFun (outerShell3D ρ₁ R) :=
    Ψ.injOn.mono fun z hz => Ψ.shell_subset (hsh z hz)
  -- the blend `Gb` of `G`
  obtain ⟨cG, hcG, hnG⟩ := metricNearShell_of_pos hU hKU (hGU.of_le h2)
    fun x hx w hw => carried_pos H Ψ hx hw
  have hlG := MetricNearShell.lower_shell hnG
  obtain ⟨χ, -, -, hGb, hlGb, heGb⟩ := exists_blend_extension hnG
  set Gb := blendMetric χ G with hGbdef
  have hGe : ∀ x ∈ outerShell3D σ R, G x = Gb x := fun x hx => (heGb x hx).eq_of_nhds.symm
  have hDGe : ∀ x ∈ outerShell3D σ R, ∀ a b d : E3, DG x a b d = fderiv ℝ Gb x d a b :=
    fun x hx a b d => by
      rw [derivField_apply_eq (hGdU x (hKU hx)) (hDGU x (hKU hx)) a b d,
        (heGb x hx).fderiv_eq.symm]
  -- (E) continuation in the shell `[ρ₁, R]`
  obtain ⟨MG₀, hMG₀⟩ := (isCompact_outerShell3D ρ₁ R).exists_bound_of_continuousOn
    (hGb.continuous_fderiv (by simp)).continuousOn
  obtain ⟨Lg, hLg⟩ :=
    ((hGb.of_le (by norm_num) : ContDiff ℝ 1 Gb).locallyLipschitz.locallyLipschitzOn
    (s := outerShell3D ρ₁ R)).exists_lipschitzOnWith_of_compact (isCompact_outerShell3D ρ₁ R)
  obtain ⟨LD, hLD0, hLD⟩ := exists_fderiv_lip hGb (isCompact_outerShell3D ρ₁ R)
  have hE : GeodesicContinues G DG ρ₁ R := by
    refine geodesicContinues_of_bounds (M := max MG₀ 0) (Lg := Lg) (L := LD) hR hρ₁R hcG
      (le_max_right _ _) Lg.2 hLD0 (fun x _ u w => carried_symm H x u w)
      (hGU.continuousOn.mono fun x hx => hKU (hsh x hx)) hGd' (fun x hx => hlG x (hsh x hx))
      (fun x hx u v w => ?_) (fun x hx y hy => ?_) (fun x hx y hy u v w => ?_)
    · rw [hDGe x (hsh x hx)]
      calc |fderiv ℝ Gb x w u v| ≤ ‖fderiv ℝ Gb x‖ * ‖w‖ * ‖u‖ * ‖v‖ := norm_fderiv_apply_le _ w u v
        _ ≤ max MG₀ 0 * ‖w‖ * ‖u‖ * ‖v‖ := by
          gcongr; exact (hMG₀ x hx).trans (le_max_left _ _)
        _ = max MG₀ 0 * ‖u‖ * ‖v‖ * ‖w‖ := by ring
    · rw [hGe x (hsh x hx), hGe y (hsh y hy), ← dist_eq_norm, ← dist_eq_norm]
      exact hLg.dist_le_mul x hx y hy
    · rw [hDGe x (hsh x hx), hDGe y (hsh y hy)]
      exact hLD y hy x hx u v w
  -- (U) uniqueness in the shell, through `Gb`
  have hsymGb : IsSymmForm Gb := fun x a b => by
    simp only [hGbdef, blendMetric, add_apply, smul_apply, smul_eq_mul,
      OuterShellBoundaryRigidityConditional3D.euclid3D]
    rw [show (G x) a b = (G x) b a from carried_symm H x a b,
      show (innerSL ℝ a) b = (innerSL ℝ b) a from real_inner_comm b a]
  have hGbd : Differentiable ℝ Gb := hGb.differentiable (by norm_num)
  have hDGb : IsDerivField Gb (fun x a b => metricD Gb x a b) := fun x a b => by
    have h2' : HasFDerivAt (fun y => Gb y a)
        ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).comp (fderiv ℝ Gb x)) x :=
      (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).hasFDerivAt.comp x (hGbd x).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h2'
  obtain ⟨CG, MG, hMG, hbG⟩ := collarMetricBounds_of_smooth (σ := ρ₁) (R := R) hGb hsymGb hDGb
    fun x _ w => hlGb x w
  obtain ⟨KG, hKG0, hKG⟩ := exists_derivLipschitz (R := R) hGb hDGb
  have hUn := geodesicUniqueIn_shell hR (lt_min hcG one_pos) hMG hKG0 hbG hKG
  have hKz : ∀ x ∈ outerShell3D σ R, ∀ v w : E3,
      koszulForm (fun x a b => metricD Gb x a b) x v w = koszulForm DG x v w := by
    intro x hx v w
    simp only [koszulForm, metricD_apply, hDGe x hx]
  have hUG : GeodesicUniqueIn G DG (outerShell3D ρ₁ R) := by
    intro θ₁ θ₁' θ₁'' θ₂ θ₂' θ₂'' a b h₁ h₂ hS h0 h1
    refine hUn θ₁ θ₁' θ₁'' θ₂ θ₂' θ₂'' a b ⟨h₁.hasDeriv_γ, h₁.hasDeriv_γ', fun t ht w => ?_,
      fun t ht => ?_⟩ ⟨h₂.hasDeriv_γ, h₂.hasDeriv_γ', fun t ht w => ?_, fun t ht => ?_⟩ hS h0 h1
    · have hx := hsh _ (hS t ht).1
      rw [← hGe _ hx, hKz _ hx]; exact h₁.ode t ht w
    · rw [← hGe _ (hsh _ (hS t ht).1)]; exact h₁.unit t ht
    · have hx := hsh _ (hS t ht).2
      rw [← hGe _ hx, hKz _ hx]; exact h₂.ode t ht w
    · rw [← hGe _ (hsh _ (hS t ht).2)]; exact h₂.unit t ht
  -- (U₂) uniqueness for `g₂` in the ball
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_derivLipschitz (R := R) (H.smooth₂.of_le h2) H.deriv₂
  have hU₂ : GeodesicUniqueIn g₂ Dg₂ (closedBall 0 R) := by
    have := geodesicUniqueIn_shell hR hc₂.1 hM₂ hK₂0 hb₂ hK₂
    rwa [outerShell3D_zero] at this
  -- (P) push-forward by `Ψ`
  have hP : PushesGeodesics Ψ.toFun G DG g₂ Dg₂ ρ₁ R := by
    refine pushesGeodesics_of_local hR Ψ.isOpen_source (fun z hz => Ψ.shell_subset (hsh z hz))
      (Ψ.contDiffOn.of_le h2) (H.smooth₂.differentiable (by simp)) H.deriv₂ H.metric₂.1 hGd'
      (fun x h1 h2 => ?_) (fun x h1 h2 w => ?_) (fun x h1 h2 => ?_)
    · exact Filter.eventually_of_mem (inter_mem_nhdsWithin _
        (Ψ.isOpen_source.mem_nhds (Ψ.shell_subset (hsh x ⟨h1, h2⟩))))
        fun y hy => carried_eq_pull Ψ hy.2 (by simpa using hy.1)
    · have hi := Ψ.fderiv_injective x (Ψ.shell_subset (hsh x ⟨h1, h2⟩))
      exact (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ Ψ.toFun x : E3 →ₗ[ℝ] E3))).1 hi w
    · exact Ψ.mapsTo_ball x (Ψ.shell_subset (hsh x ⟨h1, h2⟩)) h2
  -- assemble
  have hIn := collar_lens_data (Ψ := Ψ.toFun) hτ0 hρ₁τ hτ.2 hc0.le (by linarith [hc2, hρ₁0])
    hG_out hGd'
    H.deriv₁ H.metric₁.1 hc₁ H.metric₂.1 hc₂ H.convex₁ H.convex₂ hmarg (hU₁ (τ - c)) hκ' hB hA
    hdepth hdepth' hfix hΨd hpull hinj hlens hE hUG hU₂ hP
  refine ⟨c, hc0, by linarith, DG, hDG, fun γ γ' γ'' T hγ e₁ e₂ => ?_⟩
  obtain ⟨η, η', η'', hη, e⟩ := hIn γ γ' γ'' T (unitShellGeodesic_mono hγ (le_max_right _ _)) e₁ e₂
  exact ⟨η, η', η'', unitShellGeodesic_mono hη hσρ₁', e⟩

end MathlibExt.Analysis.Scattering.NonlinearCollarLensField3D
