/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
public import MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D
public import MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D

/-!
# The identity field of the nonlinear rigidity skeleton

The skeleton field `identity` of `NonlinearRigidityInputs` asks, for a level map `Ψ` at level `τ`
defined near the shell `σ ≤ ‖z‖ ≤ R`, a true derivative field `DG` of the carried metric
`G = carried g₁ g₂ Ψ` on that shell, and collar lens data on the chords of `[a, R]`, for
`ChordIdentity g₁ Dg₁ G DG σ a R`: a flow package for the pair `(g₁, G)` on the shell and the
Stefanov–Uhlmann identity on every such chord.

The carried metric jumps inside the core (it is `Ψ^* g₂` on the ball side of `Ψ.source` and `g₁`
elsewhere), so `CollarMetricBounds G …`, which asks continuity and a derivative on the whole closed
ball, is false in general and #1721's `metricChordFlowOfNear` cannot take `G`. This file builds
the package with hypotheses on the shell only: `G` is replaced in the spray by its blend
`blendMetric χ G` (#1721's `exists_blend_extension`), which is `C²` on all of `E3` and equals `G`
near every shell point, and every field of the package reads the metric only at shell points.

## Main results

* `exists_uniform_lower_on_compact`: a form continuous on an open `U` and positive definite on a
  compact `K ⊆ U` has a uniform lower bound on an open `U' ⊇ K`.
* `metricNearShell_of_pos`: hence `MetricNearShell` from smoothness near the shell and positivity
  on it.
* `exists_nhd_shell_carried`, `carried_pos`: the carried metric is `C^∞` on an open set containing
  the closed shell and positive definite on the shell.
* `collarMetricBounds_of_smooth`: `CollarMetricBounds` for a `C²` symmetric metric with its true
  derivative field and a lower bound on the shell (upper bounds by compactness).
* `chordFlowOfNearOn`: the flow package from a lower bound and a derivative field of `g₂` on the
  shell only (in place of `CollarMetricBounds g₂ …`).
* `identity_field`: the skeleton field `identity`, statement verbatim.

No novelty is claimed.
-/

set_option autoImplicit false

open Set Metric Filter Topology
open scoped ContDiff

@[expose] public section

noncomputable section

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.NonlinearIdentityField3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D (pull pull_apply)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (E3 Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D (contDiffOn_pull_of_contDiffOn)
open MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D
  (biFlow_slice_of_nonneg contDiff_fderiv_biFlow contDiff_geoField_cutAccel_smooth)

/-- Shortcut instances on the space of bilinear forms (as in `NonlinearGaugeStep3D`). -/
local instance instNACGForm : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
local instance instNSForm : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance

/-! ## Uniform lower bounds near a compact set (S3) -/

/-- **Tube lemma for forms.** A form field continuous on an open `U`, positive definite at every
point of a compact `K ⊆ U`, has a uniform lower bound `c ‖w‖² ≤ g x w w` on an open `U'` with
`K ⊆ U' ⊆ U`. -/
theorem exists_uniform_lower_on_compact {g : Form3D} {K U : Set E3} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hg : ContinuousOn g U)
    (hpos : ∀ x ∈ K, ∀ w : E3, w ≠ 0 → 0 < g x w w) :
    ∃ c > 0, ∃ U' : Set E3, IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧
      ∀ x ∈ U', ∀ w : E3, c * ‖w‖ ^ 2 ≤ g x w w := by
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ K, ∀ w : E3, m * ‖w‖ ^ 2 ≤ g x w w := by
    by_cases hKe : K.Nonempty
    · have hne : (K ×ˢ sphere (0 : E3) 1).Nonempty :=
        hKe.prod (NormedSpace.sphere_nonempty.2 zero_le_one)
      have hgK : ContinuousOn g K := hg.mono hKU
      have hcont : ContinuousOn (fun p : E3 × E3 => g p.1 p.2 p.2) (K ×ˢ sphere (0 : E3) 1) :=
        ((hgK.comp continuousOn_fst
          fun (p : E3 × E3) (hp : p ∈ K ×ˢ sphere (0 : E3) 1) => hp.1).clm_apply
          continuousOn_snd).clm_apply
          continuousOn_snd
      obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod (isCompact_sphere (0 : E3) 1)).exists_isMinOn hne hcont
      have hp₀' : p₀.2 ≠ 0 := by
        intro h; have := hp₀.2; simp [h] at this
      refine ⟨g p₀.1 p₀.2 p₀.2, hpos _ hp₀.1 _ hp₀', fun x hx w => ?_⟩
      by_cases hw : w = 0
      · simp [hw]
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hs : (x, ‖w‖⁻¹ • w) ∈ K ×ˢ sphere (0 : E3) 1 :=
        ⟨hx, by simp [norm_smul, hn.ne']⟩
      have : g p₀.1 p₀.2 p₀.2 ≤ g x (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := hmin hs
      simp only [map_smul, smul_apply, smul_eq_mul] at this
      have h2 : g x w w = ‖w‖ ^ 2 * (‖w‖⁻¹ * (‖w‖⁻¹ * g x w w)) := by field_simp
      rw [h2]; nlinarith [sq_nonneg ‖w‖]
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hKe⟩
  set U' : Set E3 := ⋃ z ∈ K, U ∩ (fun y => ‖g y - g z‖) ⁻¹' Iio (m / 2) with hU'
  refine ⟨m / 2, half_pos hm, U', ?_, ?_, ?_, ?_⟩
  · exact isOpen_biUnion fun z _ =>
      (hg.sub continuousOn_const).norm.isOpen_inter_preimage hU isOpen_Iio
  · intro x hx
    exact mem_biUnion hx ⟨hKU hx, by simpa using half_pos hm⟩
  · exact iUnion₂_subset fun _ _ => inter_subset_left
  · intro y hy w
    obtain ⟨z, hz, -, hyz⟩ := mem_iUnion₂.1 hy
    have hyz' : ‖g y - g z‖ < m / 2 := hyz
    have h1 : |(g y - g z) w w| ≤ ‖g y - g z‖ * ‖w‖ * ‖w‖ := by
      rw [← Real.norm_eq_abs]; exact (g y - g z).le_opNorm₂ w w
    have h2 : (g y - g z) w w = g y w w - g z w w := rfl
    have h3 := hmK z hz w
    have h4 : ‖g y - g z‖ * ‖w‖ * ‖w‖ ≤ m / 2 * ‖w‖ * ‖w‖ := by gcongr
    have h5 := neg_abs_le ((g y - g z) w w)
    have hsq : ‖w‖ ^ 2 = ‖w‖ * ‖w‖ := sq _
    rw [hsq] at h3 ⊢
    nlinarith

/-- `MetricNearShell` from smoothness on an open neighbourhood of the shell and positive
definiteness on the shell. -/
theorem metricNearShell_of_pos {g : Form3D} {r₀ R : ℝ} {U : Set E3} {n : WithTop ℕ∞}
    (hU : IsOpen U) (hKU : outerShell3D r₀ R ⊆ U) (hg : ContDiffOn ℝ n g U)
    (hpos : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, w ≠ 0 → 0 < g x w w) :
    ∃ c > 0, MetricNearShell g r₀ R c n := by
  obtain ⟨c, hc, U', hU', hKU', hU'U, hl⟩ :=
    exists_uniform_lower_on_compact (isCompact_outerShell3D r₀ R) hU hKU hg.continuousOn hpos
  exact ⟨c, hc, U', hU', hKU', hg.mono hU'U, hl⟩

/-- The shell lower bound carried by `MetricNearShell`. -/
theorem MetricNearShell.lower_shell {g : Form3D} {r₀ R c : ℝ} {n : WithTop ℕ∞}
    (h : MetricNearShell g r₀ R c n) :
    ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c * ‖w‖ ^ 2 ≤ g x w w := by
  obtain ⟨U, -, hKU, -, hl⟩ := h
  exact fun x hx => hl x (hKU hx)

/-! ## The carried metric on the shell (S1, S2) -/

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}

/-- **The carried metric is `C^∞` near the closed shell** (S1): on `Ψ.source ∩ ball 0 R` it is
`Ψ^* g₂`, and near `S_R` it is smooth by the third clause of `IsLevelMap`. -/
theorem exists_nhd_shell_carried (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) {ψ₀ : ShellEmbedding R R}
    {τ σ : ℝ} {Ψ : ShellEmbedding σ R} (hL : IsLevelMap g₁ g₂ ψ₀ τ Ψ) :
    ∃ U : Set E3, IsOpen U ∧ outerShell3D σ R ⊆ U ∧ ContDiffOn ℝ ∞ (carried g₁ g₂ Ψ) U := by
  obtain ⟨V, hVo, hSV, hGV⟩ := hL.2.2
  have hball : ContDiffOn ℝ ∞ (carried g₁ g₂ Ψ) (Ψ.source ∩ ball (0 : E3) R) := by
    refine ((contDiffOn_pull_of_contDiffOn Ψ.isOpen_source Ψ.contDiffOn H.smooth₂).mono
      inter_subset_left).congr fun z hz => ?_
    exact carried_eq_pull Ψ hz.1 (by simpa using (mem_ball_zero_iff.1 hz.2).le)
  refine ⟨(Ψ.source ∩ ball (0 : E3) R) ∪ V, (Ψ.isOpen_source.inter isOpen_ball).union hVo,
    fun z hz => ?_, fun x hx => ?_⟩
  · rcases hz.2.lt_or_eq with hlt | heq
    · exact Or.inl ⟨Ψ.shell_subset hz, mem_ball_zero_iff.2 hlt⟩
    · exact Or.inr (hSV (by simpa using heq))
  · rcases hx with hxb | hxV
    · exact (hball.contDiffAt ((Ψ.isOpen_source.inter isOpen_ball).mem_nhds hxb)
        ).contDiffWithinAt
    · exact (hGV.contDiffAt (hVo.mem_nhds hxV)).contDiffWithinAt

/-- **The carried metric is positive definite on the shell** (S2):
`Ψ^* g₂ z w w = g₂ (Ψ z) (DΨ w) (DΨ w) > 0`, since `Ψ z` lies in the closed ball and `DΨ` is
injective. -/
theorem carried_pos (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) {σ : ℝ} (Ψ : ShellEmbedding σ R) {z : E3}
    (hz : z ∈ outerShell3D σ R) {w : E3} (hw : w ≠ 0) : 0 < carried g₁ g₂ Ψ z w w := by
  have hs := Ψ.shell_subset hz
  rw [carried_eq_pull Ψ hs hz.2, pull_apply]
  refine H.metric₂.2 _ (Ψ.mapsTo_ball z hs hz.2) _ fun h => hw ?_
  exact Ψ.fderiv_injective z hs (h.trans (map_zero _).symm)

/-! ## Collar bounds of the known metric (S4) -/

/-- **`CollarMetricBounds` for a `C²` metric** (S4): symmetry, continuity and the derivative
field on the closed ball from the hypotheses, the upper bound and the derivative bound by
compactness of the shell. -/
theorem collarMetricBounds_of_smooth {g : Form3D} {Dg : DForm3D} {σ c : ℝ}
    (hs : ContDiff ℝ 2 g) (hsymm : IsSymmForm g) (hD : IsDerivField g Dg)
    (hl : ∀ x ∈ outerShell3D σ R, ∀ w : E3, c * ‖w‖ ^ 2 ≤ g x w w) :
    ∃ C M : ℝ, 0 ≤ M ∧ CollarMetricBounds g Dg σ R c C M := by
  obtain ⟨C, hC⟩ := (isCompact_outerShell3D σ R).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_outerShell3D σ R).exists_bound_of_continuousOn
    (hs.continuous_fderiv (by simp)).continuousOn
  set M := max M₀ 0
  have hM : ∀ x ∈ outerShell3D σ R, ‖fderiv ℝ g x‖ ≤ M := fun x hx =>
    (hM₀ x hx).trans (le_max_left _ _)
  refine ⟨C, M, le_max_right _ _, fun x _ u w => hsymm x u w, hs.continuous.continuousOn,
    fun x _ a b => (hD x a b).hasFDerivWithinAt, hl, fun x hx w => ?_, fun x hx u v w => ?_⟩
  · have h1 : g x w w ≤ ‖g x‖ * ‖w‖ * ‖w‖ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (g x).le_opNorm₂ w w)
    have h2 : ‖g x‖ * ‖w‖ * ‖w‖ ≤ C * ‖w‖ * ‖w‖ := by gcongr; exact hC x hx
    rw [sq]; linarith
  · have hgd : DifferentiableAt ℝ g x := hs.differentiable (by simp) x
    have h2 : HasFDerivAt (fun y => g y u)
        ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) u).comp (fderiv ℝ g x)) x :=
      (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) u).hasFDerivAt.comp x hgd.hasFDerivAt
    have h1 : HasFDerivAt (fun y => g y u v) (metricD g x u v) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h2
    rw [(hD x u v).unique h1, metricD_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ g x w u v‖ ≤ ‖fderiv ℝ g x w‖ * ‖u‖ * ‖v‖ := (fderiv ℝ g x w).le_opNorm₂ u v
      _ ≤ ‖fderiv ℝ g x‖ * ‖w‖ * ‖u‖ * ‖v‖ := by gcongr; exact (fderiv ℝ g x).le_opNorm w
      _ ≤ M * ‖w‖ * ‖u‖ * ‖v‖ := by gcongr; exact hM x hx
      _ = M * ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-! ## The flow package from shell data of `g₂` (S5) -/

/-- A `g`-unit vector at a shell point has norm at most `chordV c₀ c₀'` when `c₀' ‖w‖² ≤ g x w w`
on the shell. -/
lemma norm_le_chordV_of_lower {c₀ c₀' : ℝ} (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') {g : Form3D}
    (hl : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c₀' * ‖w‖ ^ 2 ≤ g x w w) {x : E3}
    (hx : x ∈ outerShell3D r₀ R) {v : E3} (hv : g x v v = 1) : ‖v‖ ≤ chordV c₀ c₀' := by
  have h := hl x hx v
  rw [hv] at h
  have h0 : 0 < 1 / c₀ := by positivity
  have := norm_le_of_sq_le hc₀' h
  unfold chordV; linarith

/-- **Speed margin.** A vector with `g x v v ≤ 4` and `c₀ ‖v‖² ≤ g x v v` has norm at most
`chordV c₀ c₀'`, since `‖v‖² ≤ 4 / c₀ ≤ (1 + 1 / c₀)²`. -/
lemma norm_le_chordV_of_four {c₀ c₀' : ℝ} (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') {q : ℝ} {v : E3}
    (hl : c₀ * ‖v‖ ^ 2 ≤ q) (hq : q ≤ 4) : ‖v‖ ≤ chordV c₀ c₀' := by
  have ht : 0 < 1 / c₀ := by positivity
  have ht' : 0 < 1 / c₀' := by positivity
  have hsq : ‖v‖ ^ 2 ≤ 4 * (1 / c₀) := by
    rw [mul_one_div, le_div_iff₀ hc₀]; nlinarith
  have h1 : ‖v‖ ≤ 1 + 1 / c₀ := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (1 - 1 / c₀), norm_nonneg v]
  unfold chordV; linarith

/-- A vector whose pairing with everything vanishes is zero (lower bound on the shell only). -/
lemma eq_zero_of_lower {c : ℝ} (hc : 0 < c) {g : Form3D}
    (hl : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c * ‖w‖ ^ 2 ≤ g x w w) {x : E3}
    (hx : x ∈ outerShell3D r₀ R) {v : E3} (hv : ∀ w, g x v w = 0) : v = 0 := by
  have h := hl x hx v
  rw [hv v] at h
  have : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

/-- The cut-off acceleration of an extension `G` agreeing with `g` near `x` solves the geodesic
equation of `g` at `x`, for a `Dg` that is the true derivative of `g` AT `x` only (in place of
#1721's `cutAccel_spec_near`, which asks `CollarMetricBounds g …` on the whole ball). -/
theorem cutAccel_spec_nearOn {g G : Form3D} {Dg : DForm3D} {V : ℝ} {x : E3}
    (hD : ∀ a b : E3, HasFDerivAt (fun y => g y a b) (Dg x a b) x) (hG : ContDiff ℝ 2 G)
    (hco : PointwiseCoercive G) (hxR : ‖x‖ ≤ R) (hGx : G =ᶠ[nhds x] g) {v : E3} (hv : ‖v‖ ≤ V)
    (w : E3) : g x (cutAccel R V G x v) w + koszulForm Dg x v w = 0 := by
  have hGd : DifferentiableAt ℝ G x := (hG.differentiable (by norm_num)) x
  have hgd : DifferentiableAt ℝ g x := hGx.differentiableAt_iff.mp hGd
  have hf : fderiv ℝ G x = fderiv ℝ g x := hGx.fderiv_eq
  have hDm : ∀ a b, Dg x a b = metricD g x a b := fun a b => by
    have h2 : HasFDerivAt (fun y => g y a)
        ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).comp (fderiv ℝ g x)) x :=
      (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).hasFDerivAt.comp x hgd.hasFDerivAt
    have h1 : HasFDerivAt (fun y => g y a b) (metricD g x a b) x :=
      (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h2
    exact (hD a b).unique h1
  have hK : koszulForm Dg x v w = kz G x v w := by
    rw [kz_apply]
    simp only [koszulForm, hDm, metricD, hf]
  rw [cutAccel, cutBump_eq_one hxR hv, one_smul, ← hGx.eq_of_nhds, gamma_spec hco, hK]
  ring

/-- **The flow package from shell data of `g₂`.** As #1721's `metricChordFlowOfNear`, with
`CollarMetricBounds g₂ …` (whole closed ball) replaced by a lower bound and a true derivative field
of `g₂` on the shell only; `G₂` is any `C²` coercive metric agreeing with `g₂` near the shell
(the blend). For the carried metric, which jumps inside the core, this is the form that applies. -/
def chordFlowOfNearOn {c₀ C M c₀' R' V : ℝ} (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hRR' : R ≤ R') (hV : chordV c₀ c₀' ≤ V)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hD₁ : IsDerivFieldOn g₁ Dg₁ (outerShell3D r₀ R))
    (hl₂ : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c₀' * ‖w‖ ^ 2 ≤ g₂ x w w)
    (hD₂ : IsDerivFieldOn g₂ Dg₂ (outerShell3D r₀ R))
    {G₁ G₂ : Form3D} (hG₁ : ContDiff ℝ 2 G₁) (hG₂ : ContDiff ℝ 2 G₂)
    (hco₁ : PointwiseCoercive G₁) (hco₂ : PointwiseCoercive G₂)
    (he₁ : ∀ x ∈ outerShell3D r₀ R, G₁ =ᶠ[nhds x] g₁)
    (he₂ : ∀ x ∈ outerShell3D r₀ R, G₂ =ᶠ[nhds x] g₂) :
    ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R where
  a₁ := cutAccel R' V G₁
  a₂ := cutAccel R' V G₂
  Φ₂ := fwdFlow (exists_lipschitz_geoField_cutAccel (R := R') (V := V)
    hG₂ hco₂).choose_spec
  DΦ₂ := fun p τ => fderiv ℝ (fun q => fwdFlow (exists_lipschitz_geoField_cutAccel (R := R')
    (V := V) hG₂ hco₂).choose_spec q τ) p
  V := V
  speed := fun x hx v hv => (norm_le_chordV_of_unit hc₀ hc₀' (Or.inl rfl) hg₁ hx hv).trans hV
  accel₁ := fun x hx v hv w =>
    cutAccel_spec_nearOn (hD₁ x hx) hG₁ hco₁ (hx.2.trans hRR') (he₁ x hx) hv w
  accel₂ := fun x hx v hv w =>
    cutAccel_spec_nearOn (hD₂ x hx) hG₂ hco₂ (hx.2.trans hRR') (he₂ x hx) hv w
  cont_a₁ := (contDiff_cutAccel hG₁ hco₁).continuous
  cont_a₂ := (contDiff_cutAccel hG₂ hco₂).continuous
  semigroup := fun p s hs τ hτ => fwdFlow_add _ p hs hτ
  cont_Φ := continuousOn_fwdFlow_joint _
  cont_D := continuousOn_fderiv_fwdFlow _ (contDiff_geoField_cutAccel hG₂ hco₂)
  hasFDeriv := fun p τ hτ => hasFDerivAt_fwdFlow_joint _ (contDiff_geoField_cutAccel hG₂ hco₂) hτ
  transport := fun p τ hτ => transport_of_flow _ hτ.le (differentiableAt_fwdFlow _
    (contDiff_geoField_cutAccel hG₂ hco₂) p hτ.le).hasFDerivAt
  init := fun p => fwdFlow_zero _ p
  D_zero := fun p => by
    simp only [fwdFlow_zero]
    exact fderiv_fun_id
  traj := fun η η' η'' T hη s hs => by
    have hacc : ∀ t ∈ Icc (-T) T, η'' t = cutAccel R' V G₂ (η t) (η' t) := by
      intro t ht
      have hx := hη.in_shell t ht
      have hv := (norm_le_chordV_of_lower hc₀ hc₀' hl₂ hx (hη.unit t ht)).trans hV
      rw [← sub_eq_zero]
      refine eq_zero_of_lower hc₀' hl₂ hx fun u => ?_
      rw [map_sub, sub_apply]
      linear_combination hη.ode t ht u -
        cutAccel_spec_nearOn (hD₂ _ hx) hG₂ hco₂ (hx.2.trans hRR') (he₂ _ hx) hv u
    have hd : ∀ s ∈ Icc (0 : ℝ) (2 * T),
        HasDerivWithinAt (fun s => (η (s - T), η' (s - T)))
          (geoField (cutAccel R' V G₂) (η (s - T), η' (s - T)))
          (Icc 0 (2 * T)) s := by
      intro s hs
      have := (hasDerivWithinAt_shift hη.hasDeriv_γ s hs).prodMk
        (hasDerivWithinAt_shift hη.hasDeriv_γ' s hs)
      rw [hacc _ (shift_mapsTo hs)] at this
      exact this
    exact fwdFlow_eq_of_solution _ (α := fun s => (η (s - T), η' (s - T))) (by simp) hd hs

/-- A unit geodesic of the shell `a ≤ ‖x‖ ≤ R` is one of `σ ≤ ‖x‖ ≤ R` for `σ ≤ a`. -/
lemma unitShellGeodesic_mono {g : Form3D} {Dg : DForm3D} {γ γ' γ'' : ℝ → E3} {σ a T : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' a R T) (hσa : σ ≤ a) :
    IsUnitShellGeodesic3D g Dg γ γ' γ'' σ R T where
  hτ := hγ.hτ
  in_shell t ht := ⟨hσa.trans (hγ.in_shell t ht).1, (hγ.in_shell t ht).2⟩
  hasDeriv_γ := hγ.hasDeriv_γ
  hasDeriv_γ' := hγ.hasDeriv_γ'
  ode := hγ.ode
  unit := hγ.unit

/-- `‖w‖ ≤ 1 + q` from `‖w‖² ≤ q`. -/
lemma norm_le_one_add_of_sq_le {w : E3} {q : ℝ} (h : ‖w‖ ^ 2 ≤ q) : ‖w‖ ≤ 1 + q := by
  nlinarith [sq_nonneg (‖w‖ - 1 / 2)]

/-- **`g₁` just past `S_R`.** A pair's `g₁` has a uniform lower bound on an open set containing
the closed ball `‖x‖ ≤ R + δ`, for some `δ > 0`. -/
theorem exists_lower_beyond (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) :
    ∃ δ > 0, ∃ c > 0, ∃ W : Set E3, IsOpen W ∧ closedBall (0 : E3) (R + δ) ⊆ W ∧
      ∀ x ∈ W, ∀ w : E3, c * ‖w‖ ^ 2 ≤ g₁ x w w := by
  have hR : 0 < R := H.pos.trans H.lt
  obtain ⟨c, hc, W, hW, hKW, -, hl⟩ := exists_uniform_lower_on_compact
    (isCompact_closedBall (0 : E3) R) isOpen_univ (subset_univ _)
    H.smooth₁.continuous.continuousOn
    fun x hx w hw => H.metric₁.2 x (mem_closedBall_zero_iff.mp hx) w hw
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : E3) R).exists_cthickening_subset_open hW hKW
  refine ⟨δ, hδ, c, hc, W, hW, ?_, hl⟩
  rw [cthickening_closedBall hδ.le hR.le, add_comm] at hδW
  exact hδW

/-- **The carried metric near the shell `[σ, R + δ]`.** Past `S_R` it is `g₁`. -/
theorem metricNearShell_carried_beyond (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R)
    {ψ₀ : ShellEmbedding R R} {τ σ : ℝ} {Ψ : ShellEmbedding σ R} (hL : IsLevelMap g₁ g₂ ψ₀ τ Ψ)
    {δ c : ℝ} (hc : 0 < c) {W : Set E3} (hW : IsOpen W) (hBW : closedBall (0 : E3) (R + δ) ⊆ W)
    (hl : ∀ x ∈ W, ∀ w : E3, c * ‖w‖ ^ 2 ≤ g₁ x w w) :
    ∃ c' > 0, MetricNearShell (carried g₁ g₂ Ψ) σ (R + δ) c' ∞ := by
  obtain ⟨U, hU, hKU, hGU⟩ := exists_nhd_shell_carried H hL
  have hO : IsOpen {x : E3 | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  refine metricNearShell_of_pos (hU.union (hO.inter hW)) (fun x hx => ?_) ?_ ?_
  · by_cases h : ‖x‖ ≤ R
    · exact Or.inl (hKU ⟨hx.1, h⟩)
    · exact Or.inr ⟨not_le.mp h, hBW (mem_closedBall_zero_iff.mpr hx.2)⟩
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    rcases hx with hx | hx
    · exact ⟨U, hU, hx, hGU.mono inter_subset_right⟩
    · refine ⟨_, hO.inter hW, hx, ?_⟩
      exact H.smooth₁.contDiffOn.congr fun y hy => carried_eq_of_lt Ψ hy.2.1
  · intro x hx w hw
    by_cases h : ‖x‖ ≤ R
    · exact carried_pos H Ψ ⟨hx.1, h⟩ hw
    · rw [carried_eq_of_lt Ψ (not_le.mp h)]
      have := hl x (hBW (mem_closedBall_zero_iff.mpr hx.2)) w
      have : 0 < ‖w‖ := norm_pos_iff.mpr hw
      nlinarith [pow_pos this 2]

open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D) in
/-- **Extension of a metric known near the shell, any order `n : ℕ∞`** (W4). #1721's
`exists_blend_extension` is stated for `n : ℕ`; its cut-off `χ` is `C^∞`, so the same proof gives
`Cⁿ` for `n = ∞`. Same conclusions otherwise. -/
theorem exists_blend_extension_enat {g : Form3D} {r₀ R c : ℝ} {n : ℕ∞}
    (h : MetricNearShell g r₀ R c n) :
    ∃ χ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ContDiff ℝ n (blendMetric χ g) ∧
      (∀ x w, min c 1 * ‖w‖ ^ 2 ≤ blendMetric χ g x w w) ∧
      ∀ x ∈ outerShell3D r₀ R, blendMetric χ g =ᶠ[nhds x] g := by
  obtain ⟨U, hU, hKU, hgU, hlow⟩ := h
  set K := outerShell3D r₀ R
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_outerShell3D r₀ R).exists_cthickening_subset_open hU hKU
  have hd : Disjoint (Metric.thickening δ K)ᶜ (Metric.cthickening (δ / 2) K) := by
    rw [disjoint_compl_left_iff_subset]
    exact Metric.cthickening_subset_thickening' hδ (by linarith) K
  obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    (Metric.isOpen_thickening).isClosed_compl Metric.isClosed_cthickening hd
  have hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => hχr ⟨x, rfl⟩
  have hzero : ∀ x, x ∉ Metric.thickening δ K → χ x = 0 := fun x hx => (hχ0 x).1 hx
  have hthU : Metric.thickening δ K ⊆ U :=
    (Metric.thickening_subset_cthickening δ K).trans hδU
  have hχn : ContDiff ℝ n χ := hχ.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨χ, hχ, hχI, ?_, ?_, ?_⟩
  · have hE : ContDiff ℝ n (fun x : E3 => (1 - χ x) • euclid3D x) :=
      ((contDiff_const.sub hχn).smul (contDiff_const : ContDiff ℝ n fun _ : E3 => euclid3D 0))
    refine ContDiff.add ?_ hE
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχn.contDiffAt.smul (hgU.contDiffAt (hU.mem_nhds hx))
    · have hxc : x ∉ Metric.cthickening δ K := fun h' => hx (hδU h')
      have hev : (fun y => χ y • g y) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [(Metric.isClosed_cthickening.isOpen_compl).mem_nhds hxc] with y hy
        rw [hzero y fun h' => hy (Metric.thickening_subset_cthickening δ K h'), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro x w
    have hE : euclid3D x w w = ‖w‖ ^ 2 := by
      rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    simp only [blendMetric, add_apply, smul_apply, smul_eq_mul, hE]
    have hm1 : min c 1 ≤ 1 := min_le_right _ _
    have hmc : min c 1 ≤ c := min_le_left _ _
    have hw := sq_nonneg ‖w‖
    obtain ⟨h0, h1⟩ := hχI x
    by_cases hx : x ∈ Metric.thickening δ K
    · have hl := hlow x (hthU hx) w
      nlinarith [mul_le_mul_of_nonneg_left hl h0, mul_nonneg (mul_nonneg h0 (sub_nonneg.2 hmc)) hw,
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hm1)) hw]
    · rw [hzero x hx]
      nlinarith
  · intro x hx
    filter_upwards [Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening (half_pos hδ) K hx)] with y hy
    have h1 : χ y = 1 := (hχ1 y).1 (Metric.thickening_subset_cthickening _ K hy)
    simp [blendMetric, h1]

/-! ## The skeleton field -/

/-- **The skeleton field `identity`** (BR-NL-1, shell version), statement verbatim from
`NonlinearRigidityInputs.identity`. The package is `chordFlowOfNearOn` for `(g₁, G)`,
`G = carried g₁ g₂ Ψ`, with the blends of `g₁` and `G` as extensions; per chord, #1721's
`chord_su_defect` reduces the integral to the endpoint mismatch of the `G`-flow, which the collar
lens data and `F.traj` make zero. -/
theorem identity_field : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R,
    GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ ∈ Ioc r₀ R, ∀ σ a : ℝ, σ ≤ a → ∀ Ψ : ShellEmbedding σ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    ∀ DG : DForm3D, IsDerivFieldOn (carried g₁ g₂ Ψ) DG (outerShell3D σ R) →
    CollarLensData g₁ (carried g₁ g₂ Ψ) Dg₁ DG a σ R →
      ChordIdentity g₁ Dg₁ (carried g₁ g₂ Ψ) DG σ a R := by
  intro H ψ₀ _ τ _ σ a hσa Ψ hL DG hDG hlens
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨δ, hδ, cW, hcW, W, hW, hBW, hlW⟩ := exists_lower_beyond H
  have hsub : outerShell3D σ R ⊆ outerShell3D σ (R + δ) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨c₁, hc₁, hn₁⟩ := metricNearShell_of_pos (r₀ := σ) (R := R + δ) isOpen_univ
    (subset_univ _) (H.smooth₁.contDiffOn.of_le h2) fun x hx w hw => by
      have := hlW x (hBW (mem_closedBall_zero_iff.mpr hx.2)) w
      nlinarith [pow_pos (norm_pos_iff.mpr hw) 2]
  obtain ⟨c₂, hc₂, hn₂⟩ := metricNearShell_carried_beyond H hL hcW hW hBW hlW
  have hl₁' := MetricNearShell.lower_shell hn₁
  have hl₂' := MetricNearShell.lower_shell hn₂
  have hl₂ : ∀ x ∈ outerShell3D σ R, ∀ w : E3, c₂ * ‖w‖ ^ 2 ≤ carried g₁ g₂ Ψ x w w :=
    fun x hx => hl₂' x (hsub hx)
  obtain ⟨C, M, -, hg₁⟩ := collarMetricBounds_of_smooth (H.smooth₁.of_le h2) H.metric₁.1
    H.deriv₁ fun x hx => hl₁' x (hsub hx)
  obtain ⟨χ₁, -, -, hG₁, hlb₁, he₁⟩ := exists_blend_extension hn₁
  obtain ⟨χ₂, -, -, hG₂s, hlb₂, he₂⟩ := exists_blend_extension_enat (n := ⊤) hn₂
  have hG₂ : ContDiff ℝ 2 (blendMetric χ₂ (carried g₁ g₂ Ψ)) := hG₂s.of_le h2
  have hco : ∀ {c : ℝ} {G : Form3D}, 0 < c → (∀ x w, min c 1 * ‖w‖ ^ 2 ≤ G x w w) →
      PointwiseCoercive G := fun hc hl x => ⟨min _ 1, lt_min hc one_pos, hl x⟩
  -- an upper bound of the carried metric on the shell, for the `G`-speed margin
  obtain ⟨U, hU, hKU, hGU⟩ := exists_nhd_shell_carried H hL
  obtain ⟨CG, hCG⟩ := (isCompact_outerShell3D σ R).exists_bound_of_continuousOn
    (hGU.continuousOn.mono hKU)
  set C' := max CG 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hup : ∀ x ∈ outerShell3D σ R, ∀ v : E3, carried g₁ g₂ Ψ x v v ≤ C' * ‖v‖ ^ 2 := by
    intro x hx v
    have h1 := (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm₂ (carried g₁ g₂ Ψ x) v v))
    have h3 : ‖carried g₁ g₂ Ψ x‖ ≤ C' := (hCG x hx).trans (le_max_left _ _)
    nlinarith [norm_nonneg v,
      mul_le_mul_of_nonneg_right h3 (mul_nonneg (norm_nonneg v) (norm_nonneg v))]
  have hV : chordV c₁ c₂ ≤ chordV c₁ c₂ + C' / (c₁ * c₂) :=
    le_add_of_nonneg_right (by positivity)
  let F := chordFlowOfNearOn (V := chordV c₁ c₂ + C' / (c₁ * c₂)) (R' := R + δ) hc₁ hc₂
    (by linarith) hV hg₁ (fun x _ => H.deriv₁ x) hl₂ hDG hG₁ hG₂ (hco hc₁ hlb₁) (hco hc₂ hlb₂)
    (fun x hx => he₁ x (hsub hx)) fun x hx => he₂ x (hsub hx)
  have hO : IsOpen {x : E3 | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨F, fun x hx v hv => (norm_le_chordV_of_four hc₁ hc₂ (hg₁.lower x hx v) hv).trans hV,
    ⟨δ, hδ, fun x hx y hy v w hv hw => ?_, fun x hx hxR v hv w => ⟨?_, ?_⟩⟩, ?_,
    fun γ γ' γ'' T hγ e₁ e₂ => ?_⟩
  · -- `G`-speed margin
    have h1 := hg₁.lower x hx v
    rw [hv] at h1
    have h2' := (hl₂' y hy w).trans (hw.trans (hup x hx v))
    have hq : ‖w‖ ^ 2 ≤ C' / (c₁ * c₂) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hC'0, mul_le_mul_of_nonneg_left h2' hc₁.le]
    have h1V : 1 ≤ chordV c₁ c₂ := by
      unfold chordV
      have : 0 < 1 / c₁ := by positivity
      have : 0 < 1 / c₂ := by positivity
      linarith
    change ‖w‖ ≤ chordV c₁ c₂ + C' / (c₁ * c₂)
    exact (norm_le_one_add_of_sq_le hq).trans (by linarith)
  · exact cutAccel_spec_nearOn (fun a b => H.deriv₁ x a b) hG₁ (hco hc₁ hlb₁) hx.2 (he₁ x hx) hv w
  · have hev : carried g₁ g₂ Ψ =ᶠ[nhds x] g₁ := by
      filter_upwards [hO.mem_nhds hxR] with y hy using carried_eq_of_lt Ψ hy
    exact cutAccel_spec_nearOn (fun a b => H.deriv₁ x a b) hG₂ (hco hc₂ hlb₂) hx.2
      ((he₂ x hx).trans hev) hv w
  · -- (W4) the weight is `C^∞`: on `τ ≥ 0` the one-sided flow is the two-sided `biFlow` of
    -- #1757, smooth because the blend of the carried metric is `C^∞`
    have hX := (exists_lipschitz_geoField_cutAccel (R := R + δ)
      (V := chordV c₁ c₂ + C' / (c₁ * c₂)) hG₂ (hco hc₂ hlb₂)).choose_spec
    refine (contDiff_fderiv_biFlow hX
      (contDiff_geoField_cutAccel_smooth hG₂s (hco hc₂ hlb₂))).contDiffOn.congr fun z hz => ?_
    change fderiv ℝ (fun q => fwdFlow hX q z.2) z.1 = _
    rw [biFlow_slice_of_nonneg hX (mem_Ici.mp hz.2)]
  have hT := hγ.hτ
  change ∫ s in (0 : ℝ)..2 * T, suIntegrand F γ γ' T s = 0
  rw [chord_su_defect hc₁ hg₁ F (unitShellGeodesic_mono hγ hσa)]
  obtain ⟨η, η', η'', hη, k1, k2, k3, k4⟩ := hlens γ γ' γ'' T hγ e₁ e₂
  have := F.traj η η' η'' T hη (2 * T) ⟨by linarith, le_rfl⟩
  rw [k1, k2, this, show 2 * T - T = T by ring, k3, k4, sub_self]

end MathlibExt.Analysis.Scattering.NonlinearIdentityField3D
