/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
public import MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D
public import MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D

/-!
# The end theorem from the metric `g` (the convex-extension wrapper)

Agreed 22:20-22:30Z with the thread "Build convex metric extension": the headline takes the metric
`g` near the closed ball `‖z‖ ≤ R₀ + 3ε` (`C⁴`, lower bound `c`, symmetric) and `g`-convex spheres
for `τlo ≤ ‖z‖ ≤ R₀ + ε`; the chart radius `R` and the chart metric `G` stay internal.

* `ShellRest P ι B r₀ R G M f`: everything of `global_tensor_rigidity_true` past the metric (shell
  data with `M`, cap split, rung inputs). It is the open input `hrest` of the wrapper, asked for
  EVERY extension `G` that `exists_convex_extension_full` may return, with all its properties.
* `dsE_congr_ball`: `dsE G = dsE g` on an open ball where `G = g`.
* `global_tensor_rigidity_metric`: from `NullG (R₀ + ε/4) g f` (chord data of `g`) and `f = 0` off
  `M ⊆ closedBall 0 R₀`, `f = dsE g w` a.e. on the shell `r₀ ≤ ‖z‖ ≤ R₀`, with `w` in the
  boundary class of the extension's ball.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D)
open MathlibExt.Analysis.Scattering.UCOnTau3D (EField)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D

namespace MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D

/-- **Everything past the metric**: shell data with manifold `M`, a cap split and the rung inputs
of `global_tensor_rigidity_true` for the chart metric `G` on the ball of radius `R`.

The admissibility class of unique continuation is FIXED to `shellAdm Mset (ball 0 R)` (VACUITY_AUDIT
F4): with the bare `AdmE` the field `ucOnTau` is false at `σ ≥ R`; with `shellAdm` it is a theorem
(`ucOnTau_shellAdm`) and so is `admSub` (`shellBdry_shellAdm_sub`). The margins `marg`, the charts
`q` and the compact `S` are still the supplier's, but (VACUITY_AUDIT F7, CONSTANT_ORDER step 3)
every loop level must have a chart in `S`: `S`'s levels cover `[r₀, R_S]` for some `R_S > R₀`
(above `R₀` the layers are trivial once the depth is `≤ R_S − R₀`). With `tauPos` this forces the
margins' inner radius strictly below `r₀`, and the class's convexity needs it at least `τlo`; the
strict `hr₀ : τlo < r₀` of `global_tensor_rigidity_metric` makes both possible (flat instance:
`GlobalTensorRigidityFlat3D` in the test tree). -/
def ShellRest (P ι B : Type*) [TopologicalSpace B] (r₀ R : ℝ) (G : Form3D) (Mset : Set E3)
    (f : E3 → Sym6) : Prop :=
  ∃ (D : ShellData R G) (Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass)
    (Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m))
    (Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)) (Col : ℝ → Set E3) (marg : P → ι → ℝ)
    (q : ℝ × B → P) (S : Set (ℝ × B)),
    D.Mset = Mset ∧ (∃ RS, D.R₀ < RS ∧ ∀ σ ∈ Icc r₀ RS, ∃ p, (σ, p) ∈ S) ∧
    Nonempty (CapSplit D Kof Nt Col marg q S) ∧
    Nonempty (TensorRigidityInputs Kof Bx Nt volume (UCOnTau3D.shellXt R) D.ds D.bdry f D.nullS
      Col r₀ R marg q S (shellAdm Mset (Metric.ball 0 R)))

/-- `dsE` only sees the metric near the point: on an open ball where `G = g`, `dsE G = dsE g`. -/
theorem dsE_congr_ball {G g : Form3D} {ρ : ℝ} (h : ∀ z : E3, ‖z‖ < ρ → G z = g z)
    (w : E3 → EField) {z : E3} (hz : ‖z‖ < ρ) : dsE G w z = dsE g w z := by
  have hev : G =ᶠ[𝓝 z] g := by
    have hmem : Metric.ball (0 : E3) ρ ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by simpa using hz)
    filter_upwards [hmem] with y hy
    exact h y (by simpa using hy)
  simp only [dsE, UCOnTau3D.edsE, ShellConvexExtensionBuild3D.chrBil_congr hev]

variable {P ι B : Type*} [TopologicalSpace B] [Finite ι]

/-- **The end theorem from the metric `g`.** For `g` symmetric, `C⁴` and uniformly coercive
(`c ‖v‖² ≤ g z v v`) on a neighbourhood of the WHOLE closed ball `‖z‖ ≤ R₀ + 3ε` (`hg`, not only
the annulus from `τlo`), with `g`-convex spheres for `τlo ≤ ‖z‖ ≤ R₀ + ε` (`hconv`), X-ray data at
radius `R₀ + ε/4` (`NullG (R₀ + ε/4) g f`, REVIEW_1786 N4), `f` measurable and `L²` on `M`
(`hreg`, REVIEW_1725_METRIC_SECOND F1), `r₀ > τlo` (F3; STRICT by VACUITY_AUDIT F7: the class
charts of the loop's lowest levels need convexity a collar below `r₀`) and `f = 0` off
`M ⊆ closedBall 0 R₀`, given the rest of the rungs (`hrest`) for every convex extension, `f` is
`dsE g w` a.e. on the shell `r₀ ≤ ‖z‖ ≤ R₀`, with `w` in the boundary class of `M`.

On the data: `NullG` asks `∫ 1_M ⟪γ̇ ⊗ γ̇, f(γ)⟫ = 0` on EVERY chord, and Lean reads a
non-integrable chord integral as `0`. For `f ∈ L²(M)` the chord integrals exist for almost every
chord, so the hypothesis says: zero on every chord where the integrand is integrable (the
non-integrable ones are a null set of chords and carry no condition). `hreg` is what stops a
non-`L²` field from satisfying `NullG` through its non-integrable chords. `hrest` also receives
`G = δ` near `S_R` (F2).

`hMband` (REVIEW_HOLE, 2027-01-01; reported to Sky, revert this commit to take it back):
`M` contains the band `τlo ≤ ‖z‖ < R₀`. Without it `hrest` cannot be met when `M` has a hole in
the band (the
class `shellAdm M` asks `w = 0` off `M`, and a Killing field on the connected band forces it
nonzero on the hole): the theorem would be vacuous there. It matches the published theorem's
strictly convex boundary. For any `M ⊆ closedBall 0 R₀`, `global_tensor_rigidity_metric_fill`
applies this theorem to `M ∪ band` (weaker conclusion: `w = 0` off `M ∪ band`). The proof does not
read `hMband`: it is there so that `hrest` can be discharged

`hrest` may assume `r₀ ≤ (R₀ + R) / 2` (REVIEW_1804_SECOND N1: the cap split's `lowS` needs it);
the proof case-splits, and for `r₀ > R₀` the conclusion is vacuous. -/
theorem global_tensor_rigidity_metric {g : Form3D} {R₀ ε c τlo r₀ : ℝ} (hτ : 0 < τlo)
    (hR : τlo ≤ R₀) (hε : 0 < ε) (hc : 0 < c) (hsym : ∀ x u w, g x u w = g x w u)
    (hg : MetricChordFlowOfMetric3D.MetricNearShell g 0 (R₀ + 3 * ε) c 4)
    (hconv : ShellConvexExtension3D.SpheresConvexOn g τlo (R₀ + ε)) (hr₀ : τlo < r₀)
    {f : E3 → Sym6} {Mset : Set E3} (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hMband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀} ⊆ Mset)
    (hreg : ShellReg Mset f) (hsupp : ∀ z, z ∉ Mset → f z = 0)
    (hdata : ShellGlobalChart3D.NullG (R₀ + ε / 4) g f)
    (hrest : ∀ (R : ℝ) (G : Form3D), R₀ + 3 * ε < R → r₀ ≤ (R₀ + R) / 2 →
      ThinCapDefs3D.SmoothMetric G →
      ContDiff ℝ 4 G → (∀ z : E3, ‖z‖ < R₀ + ε / 2 → G z = g z) →
      (∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z) →
      ShellConvexExtension3D.SpheresConvexFrom G τlo →
      (∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ∀ v : E3, inner ℝ z v = 0 →
        κ * ‖v‖ ^ 2 ≤ ShellConvexExtension3D.sphereForm G z v) →
      (∃ κ > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R + 1 → ∀ v : E3,
        κ * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ ShellConvexExtension3D.sphereForm G z v) →
      ShellRest P ι B r₀ R G Mset f) :
    ∃ R > R₀ + 3 * ε, ∃ w : E3 → EField, shellBdry Mset (Metric.ball 0 R) w ∧
      ∀ᵐ z ∂volume, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R₀ → f z = dsE g w z := by
  obtain ⟨R, hR3, G, hGS, hG4, hin, hfar, hcv, htan, hfull⟩ :=
    ShellConvexExtensionBuild3D.exists_convex_extension_full hτ hR hε hc hsym hg hconv
  -- REVIEW_1804_SECOND N1: for `r₀ > R₀` the conclusion is vacuous (`w = 0`); otherwise
  -- `r₀ ≤ R₀ < (R₀ + R) / 2`, the premise `hrest` now asks for.
  by_cases hr₀R₀ : R₀ < r₀
  · exact ⟨R, hR3, 0, shellBdry_zero _ _, Filter.Eventually.of_forall fun z hz =>
      absurd (hz.1.trans hz.2) (not_le.2 hr₀R₀)⟩
  obtain ⟨D, Kof, Bx, Nt, Col, marg, q, S, hDM, -, ⟨Sp⟩, ⟨I⟩⟩ :=
    hrest R G hR3 (by linarith [not_lt.1 hr₀R₀]) hGS hG4 hin hfar hcv htan hfull
  have hnull : ShellGlobalChart3D.NullG R G f :=
    ShellConvexChordTransfer3D.nullG_of_innerChordData hGS hin hcv hR hε (by linarith) hM
      hsupp hdata
  obtain ⟨w, hw, hae⟩ := global_tensor_rigidity_true (hτ.le.trans hr₀.le) D Sp I
    (by rw [hDM]; exact hreg) hnull (by rw [hDM]; exact hsupp)
  refine ⟨R, hR3, w, by rw [← hDM]; exact hw, ?_⟩
  filter_upwards [hae] with z hz hz'
  have hzR₀ : ‖z‖ < R₀ + ε / 2 := by linarith [hz'.2]
  rw [hz ⟨hz'.1, by linarith [hz'.2]⟩]
  exact dsE_congr_ball hin w hzR₀

/-- **The end theorem for any `M ⊆ closedBall 0 R₀`** (REVIEW_HOLE ruling (B)): the theorem above
on `M̂ = M ∪ {τlo ≤ ‖z‖ < R₀}`, which meets `hMband`. `f = 0` on `M̂ \ M`, so `hreg` and `hsupp`
pass to `M̂`; `NullG` does not see `M`. The conclusion is for `M̂`: `w = 0` off `M̂`. -/
theorem global_tensor_rigidity_metric_fill {g : Form3D} {R₀ ε c τlo r₀ : ℝ} (hτ : 0 < τlo)
    (hR : τlo ≤ R₀) (hε : 0 < ε) (hc : 0 < c) (hsym : ∀ x u w, g x u w = g x w u)
    (hg : MetricChordFlowOfMetric3D.MetricNearShell g 0 (R₀ + 3 * ε) c 4)
    (hconv : ShellConvexExtension3D.SpheresConvexOn g τlo (R₀ + ε)) (hr₀ : τlo < r₀)
    {f : E3 → Sym6} {Mset : Set E3} (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hreg : ShellReg Mset f) (hsupp : ∀ z, z ∉ Mset → f z = 0)
    (hdata : ShellGlobalChart3D.NullG (R₀ + ε / 4) g f)
    (hrest : ∀ (R : ℝ) (G : Form3D), R₀ + 3 * ε < R → r₀ ≤ (R₀ + R) / 2 →
      ThinCapDefs3D.SmoothMetric G →
      ContDiff ℝ 4 G → (∀ z : E3, ‖z‖ < R₀ + ε / 2 → G z = g z) →
      (∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z) →
      ShellConvexExtension3D.SpheresConvexFrom G τlo →
      (∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ∀ v : E3, inner ℝ z v = 0 →
        κ * ‖v‖ ^ 2 ≤ ShellConvexExtension3D.sphereForm G z v) →
      (∃ κ > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R + 1 → ∀ v : E3,
        κ * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ ShellConvexExtension3D.sphereForm G z v) →
      ShellRest P ι B r₀ R G (Mset ∪ {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀}) f) :
    ∃ R > R₀ + 3 * ε, ∃ w : E3 → EField,
      shellBdry (Mset ∪ {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀}) (Metric.ball 0 R) w ∧
      ∀ᵐ z ∂volume, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R₀ → f z = dsE g w z := by
  set band : Set E3 := {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀}
  have hb : MeasurableSet band :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  set T := toMeasurable volume Mset
  have hT : volume.restrict T = volume.restrict Mset :=
    Measure.restrict_toMeasurable ((measure_mono hM).trans_lt measure_closedBall_lt_top).ne
  have hle : volume.restrict (Mset ∪ band) ≤ volume.restrict T + volume.restrict (band \ T) :=
    (Measure.restrict_mono (fun z hz => by
      by_cases hzT : z ∈ T
      · exact Or.inl hzT
      · exact hz.elim (fun h => (hzT (subset_toMeasurable _ _ h)).elim) fun h => Or.inr ⟨h, hzT⟩)
      le_rfl).trans (Measure.restrict_union_le _ _)
  have h0 : MemLp f 2 (volume.restrict (band \ T)) :=
    MemLp.zero.ae_eq (ae_restrict_of_forall_mem (hb.diff (measurableSet_toMeasurable _ _))
      fun z hz => (hsupp z fun h => hz.2 (subset_toMeasurable _ _ h)).symm)
  exact global_tensor_rigidity_metric hτ hR hε hc hsym hg hconv hr₀
    (union_subset hM fun z hz => Metric.mem_closedBall.2 (by simpa using hz.2.le))
    subset_union_right ⟨hreg.1, ((hT ▸ hreg.2).add_measure h0).mono_measure hle⟩
    (fun z hz => hsupp z fun h => hz (Or.inl h)) hdata hrest

/-- **Satisfiability control for the hypotheses on `g`, `f`, `M`** (REVIEW_1725_METRIC_SECOND):
every hypothesis of `global_tensor_rigidity_metric` EXCEPT `hrest` holds together on the flat
example `g = δ`, `f = 0`, `M = closedBall 0 2` (`R₀ = 2`, `ε = 1`, `τlo = 1/8 < r₀ = 1/4`,
`c = 1`; levels below `1`, so a unit-dependent margin like F6's would show here).

This says nothing about `hrest`, and `hrest` is where every vacuity found on 2027-01-01 lived
(VACUITY_AUDIT F1, F4, F6, F7). Its flat instance, field by field (proved, refuted by a named
lemma, or open with its owner), is the standing test `GlobalTensorRigidityFlat3D` in the test
tree; each new input gets its flat instance there. -/
theorem metric_hyps_flat :
    let g := OuterShellBoundaryRigidityConditional3D.euclid3D
    (1 / 8 : ℝ) < 1 / 4 ∧ (∀ x u w, g x u w = g x w u) ∧
      MetricChordFlowOfMetric3D.MetricNearShell g 0 (2 + 3 * 1) 1 4 ∧
      ShellConvexExtension3D.SpheresConvexOn g (1 / 8) (2 + 1) ∧
      ShellReg (Metric.closedBall (0 : E3) 2) (fun _ => 0) ∧
      (∀ z, z ∉ Metric.closedBall (0 : E3) 2 → (fun _ => (0 : Sym6)) z = 0) ∧
      ShellGlobalChart3D.NullG (2 + 1 / 4) g (fun _ => 0) := by
  intro g
  refine ⟨by norm_num, fun x u w => ?_, ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const, fun x _ w => ?_⟩,
    fun z _ _ v hv _ => ?_, ⟨aestronglyMeasurable_const, MemLp.zero⟩, fun _ _ => rfl,
    fun γ γ' a b _ => by simp [ShellGlobalChart3D.IgRay]⟩
  · simp only [g, ShellConvexExtensionBuild3D.euclid3D_apply, real_inner_comm]
  · simp only [g, ShellConvexExtensionBuild3D.euclid3D_apply, one_mul, real_inner_self_eq_norm_sq,
      le_refl]
  · rw [ShellConvexExtension3D.sphereForm,
      ShellConvexExtensionBuild3D.chrBil_of_eq_euclid (Filter.EventuallyEq.rfl)]
    simpa using pow_pos (norm_pos_iff.2 hv) 2

end MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D
