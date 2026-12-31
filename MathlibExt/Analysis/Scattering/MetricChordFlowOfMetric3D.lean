/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
public import MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D

/-!
# The chord-flow package for two general `C²` metrics (BR-NL-1, rung 2)

`ConformalChordFlowOfMetric3D` builds the flow package `ConformalChordFlow` for a conformal pair
`g₁, e^{2f} g₁`. Conformality is used there only to get `g₂` `C²` and coercive on all of `E3`.
This file states those two facts as hypotheses on `g₂` itself and builds the package for any pair,
then discharges the package in the Stefanov–Uhlmann identity of `NonlinearPseudoLin3D`.

## Main results

* `MetricC2Extension`: `g₁` and `g₂` are `C²` on all of `E3` with global lower bounds.
* `metricChordFlowOfMetric`: the package for the pair, from the extension hypotheses.
* `nonlinear_chord_identity_of_extension`: the identity with only `MetricC2Extension`,
  `CollarMetricBounds` for both metrics and `SameShellLensData` assumed.

## What is assumed, and why

* **`C²` on all of `E3` with a global lower bound**, for both metrics. A `C²` metric with bounds
  on a neighbourhood of the closed shell can be extended so; that extension step is not formalized.
* **`CollarMetricBounds` for both metrics.** Its derivative field makes `Dgⱼ` the true derivative
  of `gⱼ` on the closed ball (`koszulForm_eq_kz`), so the lens data in `SameShellLensData` are the
  geometric ones, and it gives continuity of `Dgⱼ` there.
* **The speed cut-off** is `chordV c₀ c₀' = 1 + 1/c₀ + 1/c₀'`: it covers unit vectors of BOTH
  metrics. Covering only `g₁`-unit speeds would break the `traj` field, for example for
  `g₂ = ¼ g₁`, whose unit vectors are twice as long.

## References

Standard ODE theory, as in `ConformalChordFlowOfMetric3D`; no novelty is claimed.
-/

@[expose] public section

open Set
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D shell_subset_ball uniqueDiff_ball)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D

noncomputable section

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D

/-- **Extension hypotheses for a general pair.** Both metrics are `C²` on all of `E3`, with global
lower bounds `c₀ ‖w‖² ≤ g₁ x w w` and `c₀' ‖w‖² ≤ g₂ x w w`. -/
structure MetricC2Extension (g₁ g₂ : Form3D) (c₀ c₀' : ℝ) : Prop where
  metric₁ : ContDiff ℝ 2 g₁
  metric₂ : ContDiff ℝ 2 g₂
  lower₁ : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w
  lower₂ : ∀ x w, c₀' * ‖w‖ ^ 2 ≤ g₂ x w w

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ R c₀ C M c₀' C' M' : ℝ}

lemma MetricC2Extension.coercive₁ (hE : MetricC2Extension g₁ g₂ c₀ c₀') (hc₀ : 0 < c₀) :
    PointwiseCoercive g₁ := fun x => ⟨c₀, hc₀, hE.lower₁ x⟩

lemma MetricC2Extension.coercive₂ (hE : MetricC2Extension g₁ g₂ c₀ c₀') (hc₀' : 0 < c₀') :
    PointwiseCoercive g₂ := fun x => ⟨c₀', hc₀', hE.lower₂ x⟩

/-- A `g`-unit vector at a shell point has norm at most `chordV c₀ c₀'`, given the lower bound
`c ‖w‖² ≤ g x w w` with `c ∈ {c₀, c₀'}`. -/
lemma norm_le_chordV_of_unit {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {c C₁ M₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') (hc : c = c₀ ∨ c = c₀')
    (hg : CollarMetricBounds g Dg r₀ R c C₁ M₁) {x : E3} (hx : x ∈ outerShell3D r₀ R) {v : E3}
    (hv : g x v v = 1) : ‖v‖ ≤ chordV c₀ c₀' := by
  have h := hg.lower x hx v
  rw [hv] at h
  have h0 : 0 < 1 / c₀ := by positivity
  have h1 : 0 < 1 / c₀' := by positivity
  rcases hc with rfl | rfl
  · have := norm_le_of_sq_le hc₀ h
    unfold chordV; linarith
  · have := norm_le_of_sq_le hc₀' h
    unfold chordV; linarith

/-- **The flow package of a general pair**, from the extension hypotheses. The fields are cut off
at speed `chordV c₀ c₀'` and outside a ball, and `Φ₂` is the forward flow of the cut-off spray of
`g₂`. -/
def metricChordFlowOfMetric (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hE : MetricC2Extension g₁ g₂ c₀ c₀') : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R where
  a₁ := cutAccel R (chordV c₀ c₀') g₁
  a₂ := cutAccel R (chordV c₀ c₀') g₂
  Φ₂ := fwdFlow (exists_lipschitz_geoField_cutAccel (R := R) (V := chordV c₀ c₀')
    hE.metric₂ (hE.coercive₂ hc₀')).choose_spec
  DΦ₂ := fun p τ => fderiv ℝ (fun q => fwdFlow (exists_lipschitz_geoField_cutAccel (R := R)
    (V := chordV c₀ c₀') hE.metric₂ (hE.coercive₂ hc₀')).choose_spec q τ) p
  V := chordV c₀ c₀'
  speed := fun x hx v hv => norm_le_chordV_of_unit hc₀ hc₀' (Or.inl rfl) hg₁ hx hv
  accel₁ := fun x hx v hv w => cutAccel_spec hR hg₁ hE.metric₁ (hE.coercive₁ hc₀) hx hv w
  accel₂ := fun x hx v hv w => cutAccel_spec hR hg₂ hE.metric₂ (hE.coercive₂ hc₀') hx hv w
  cont_a₁ := (contDiff_cutAccel hE.metric₁ (hE.coercive₁ hc₀)).continuous
  cont_a₂ := (contDiff_cutAccel hE.metric₂ (hE.coercive₂ hc₀')).continuous
  semigroup := fun p s hs τ hτ => fwdFlow_add _ p hs hτ
  cont_Φ := continuousOn_fwdFlow_joint _
  cont_D := continuousOn_fderiv_fwdFlow _ (contDiff_geoField_cutAccel hE.metric₂
    (hE.coercive₂ hc₀'))
  hasFDeriv := fun p τ hτ => hasFDerivAt_fwdFlow_joint _ (contDiff_geoField_cutAccel
    hE.metric₂ (hE.coercive₂ hc₀')) hτ
  transport := fun p τ hτ => transport_of_flow _ hτ.le (differentiableAt_fwdFlow _
    (contDiff_geoField_cutAccel hE.metric₂ (hE.coercive₂ hc₀')) p hτ.le).hasFDerivAt
  init := fun p => fwdFlow_zero _ p
  D_zero := fun p => by
    simp only [fwdFlow_zero]
    exact fderiv_fun_id
  traj := fun η η' η'' T hη s hs => by
    have hacc : ∀ t ∈ Icc (-T) T,
        η'' t = cutAccel R (chordV c₀ c₀') g₂ (η t) (η' t) := by
      intro t ht
      have hx := hη.in_shell t ht
      have hv := norm_le_chordV_of_unit hc₀ hc₀' (Or.inr rfl) hg₂ hx (hη.unit t ht)
      rw [← sub_eq_zero]
      refine metric_eq_zero_of_forall hg₂ hc₀' hx fun u => ?_
      rw [map_sub, sub_apply]
      linear_combination hη.ode t ht u -
        cutAccel_spec hR hg₂ hE.metric₂ (hE.coercive₂ hc₀') hx hv u
    have hd : ∀ s ∈ Icc (0 : ℝ) (2 * T),
        HasDerivWithinAt (fun s => (η (s - T), η' (s - T)))
          (geoField (cutAccel R (chordV c₀ c₀') g₂) (η (s - T), η' (s - T)))
          (Icc 0 (2 * T)) s := by
      intro s hs
      have := (hasDerivWithinAt_shift hη.hasDeriv_γ s hs).prodMk
        (hasDerivWithinAt_shift hη.hasDeriv_γ' s hs)
      rw [hacc _ (shift_mapsTo hs)] at this
      exact this
    exact fwdFlow_eq_of_solution _ (α := fun s => (η (s - T), η' (s - T))) (by simp) hd hs

/-- **The Stefanov–Uhlmann identity for two general metrics, flow package discharged.** If `g₁`
and `g₂` are `C²` on `E3` with global lower bounds, satisfy `CollarMetricBounds` on the shell, and
have the same lens data, then on every `g₁` unit shell chord with endpoints on `S_R` the
weighted integral of `(0, a₂ - a₁)` vanishes, with `a₂ - a₁` given through `h = g₂ - g₁` and
`Dh = Dg₂ - Dg₁` by `accel_sub_eq_koszul_diff`. -/
theorem nonlinear_chord_identity_of_extension (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hE : MetricC2Extension g₁ g₂ c₀ c₀') (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R) :
    ∫ s in (0 : ℝ)..2 * T,
      suIntegrand (metricChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE) γ γ' T s = 0 :=
  nonlinear_chord_identity hc₀ hg₁ _ hlens hγ h1 h2

/-! ## Hypotheses near the shell only: extension to all of `E3` -/

/-- **A metric known near the shell.** `g` is `Cⁿ` and has the lower bound `c ‖w‖² ≤ g x w w` on
some open set `U` containing the closed shell `outerShell3D r₀ R`. Nothing is asked elsewhere. -/
def MetricNearShell (g : Form3D) (r₀ R c : ℝ) (n : WithTop ℕ∞) : Prop :=
  ∃ U : Set E3, IsOpen U ∧ outerShell3D r₀ R ⊆ U ∧ ContDiffOn ℝ n g U ∧
    ∀ x ∈ U, ∀ w, c * ‖w‖ ^ 2 ≤ g x w w

lemma isCompact_outerShell3D (r₀ R : ℝ) : IsCompact (outerShell3D r₀ R) := by
  have : outerShell3D r₀ R = Metric.closedBall (0 : E3) R ∩ {z | r₀ ≤ ‖z‖} := by
    ext z
    simp [outerShell3D, Metric.mem_closedBall, dist_zero_right, and_comm]
  rw [this]
  exact (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)

/-- The blend `χ g + (1 - χ) ⟨·,·⟩` of a metric with the Euclidean one. -/
def blendMetric (χ : E3 → ℝ) (g : Form3D) : Form3D :=
  fun x => χ x • g x + (1 - χ x) • euclid3D x

/-- **Extension of a metric known near the shell.** If `g` is `Cⁿ` (`n : ℕ`) with lower bound
`c` on an open neighbourhood of the closed shell, there is a smooth cutoff `χ` with values in
`[0, 1]`, equal to `1` near the shell and `0` off a neighbourhood whose closure lies in `U`, such
that `blendMetric χ g` is `Cⁿ` on all of `E3`, has the global lower bound
`min c 1 ‖w‖² ≤ G x w w`, and agrees with `g` near every shell point. -/
theorem exists_blend_extension {g : Form3D} {r₀ R c : ℝ} {n : ℕ}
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
  refine ⟨χ, hχ, hχI, ?_, ?_, ?_⟩
  · -- smoothness: near `U` from `g`, outside the closed thickening `χ g` vanishes
    have hE : ContDiff ℝ n (fun x : E3 => (1 - χ x) • euclid3D x) :=
      ((contDiff_const.sub (hχ.of_le (WithTop.coe_le_coe.mpr le_top))).smul
        (contDiff_const : ContDiff ℝ n fun _ : E3 => euclid3D 0))
    refine ContDiff.add ?_ hE
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((hχ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).smul
        (hgU.contDiffAt (hU.mem_nhds hx))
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

/-- On the closed ball the given `Dg` is the Fréchet derivative, for `g` differentiable at `x`. -/
lemma metricD_eq_of_differentiableAt {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3} (hd : DifferentiableAt ℝ g x)
    (hx : x ∈ Metric.closedBall (0 : E3) R) (a b : E3) : Dg x a b = metricD g x a b := by
  have hg' : HasFDerivAt g (fderiv ℝ g x) x := hd.hasFDerivAt
  have h2 : HasFDerivAt (fun y => g y a)
      ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).comp (fderiv ℝ g x)) x :=
    (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).hasFDerivAt.comp x hg'
  have h1 : HasFDerivAt (fun y => g y a b) (metricD g x a b) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h2
  exact (uniqueDiff_ball hR hx).eq (hg.deriv x hx a b) h1.hasFDerivWithinAt

/-- The cut-off acceleration of an extension `G` that agrees with `g` near a shell point solves the
geodesic equation of `g` (with the given `Dg`) there. -/
theorem cutAccel_spec_near {g G : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {V : ℝ}
    (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hG : ContDiff ℝ 2 G)
    (hco : PointwiseCoercive G) {x : E3} (hx : x ∈ outerShell3D r₀ R)
    (hGx : G =ᶠ[nhds x] g) {v : E3} (hv : ‖v‖ ≤ V) (w : E3) :
    g x (cutAccel R V G x v) w + koszulForm Dg x v w = 0 := by
  have hb := shell_subset_ball hx
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hGd : DifferentiableAt ℝ G x := (hG.differentiable (by norm_num)) x
  have hgd : DifferentiableAt ℝ g x := hGx.differentiableAt_iff.mp hGd
  have hf : fderiv ℝ G x = fderiv ℝ g x := hGx.fderiv_eq
  have hK : koszulForm Dg x v w = kz G x v w := by
    rw [kz_apply]
    simp only [koszulForm, metricD_eq_of_differentiableAt hR hg hgd hb, metricD, hf]
  rw [cutAccel, cutBump_eq_one hxR hv, one_smul, ← hGx.eq_of_nhds, gamma_spec hco, hK]
  ring

/-- **The flow package from metrics known near the shell.** `G₁, G₂` are `C²` on `E3` with global
lower bounds `e₁, e₂ > 0` and agree with `g₁, g₂` near every shell point; the fields are cut off at
speed `chordV c₀ c₀'`, which covers unit vectors of both `g₁` and `g₂`. -/
def metricChordFlowOfNear (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    {G₁ G₂ : Form3D} (hG₁ : ContDiff ℝ 2 G₁) (hG₂ : ContDiff ℝ 2 G₂)
    (hco₁ : PointwiseCoercive G₁) (hco₂ : PointwiseCoercive G₂)
    (he₁ : ∀ x ∈ outerShell3D r₀ R, G₁ =ᶠ[nhds x] g₁)
    (he₂ : ∀ x ∈ outerShell3D r₀ R, G₂ =ᶠ[nhds x] g₂) :
    ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R where
  a₁ := cutAccel R (chordV c₀ c₀') G₁
  a₂ := cutAccel R (chordV c₀ c₀') G₂
  Φ₂ := fwdFlow (exists_lipschitz_geoField_cutAccel (R := R) (V := chordV c₀ c₀')
    hG₂ hco₂).choose_spec
  DΦ₂ := fun p τ => fderiv ℝ (fun q => fwdFlow (exists_lipschitz_geoField_cutAccel (R := R)
    (V := chordV c₀ c₀') hG₂ hco₂).choose_spec q τ) p
  V := chordV c₀ c₀'
  speed := fun x hx v hv => norm_le_chordV_of_unit hc₀ hc₀' (Or.inl rfl) hg₁ hx hv
  accel₁ := fun x hx v hv w => cutAccel_spec_near hR hg₁ hG₁ hco₁ hx (he₁ x hx) hv w
  accel₂ := fun x hx v hv w => cutAccel_spec_near hR hg₂ hG₂ hco₂ hx (he₂ x hx) hv w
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
    have hacc : ∀ t ∈ Icc (-T) T, η'' t = cutAccel R (chordV c₀ c₀') G₂ (η t) (η' t) := by
      intro t ht
      have hx := hη.in_shell t ht
      have hv := norm_le_chordV_of_unit hc₀ hc₀' (Or.inr rfl) hg₂ hx (hη.unit t ht)
      rw [← sub_eq_zero]
      refine metric_eq_zero_of_forall hg₂ hc₀' hx fun u => ?_
      rw [map_sub, sub_apply]
      linear_combination hη.ode t ht u - cutAccel_spec_near hR hg₂ hG₂ hco₂ hx (he₂ _ hx) hv u
    have hd : ∀ s ∈ Icc (0 : ℝ) (2 * T),
        HasDerivWithinAt (fun s => (η (s - T), η' (s - T)))
          (geoField (cutAccel R (chordV c₀ c₀') G₂) (η (s - T), η' (s - T)))
          (Icc 0 (2 * T)) s := by
      intro s hs
      have := (hasDerivWithinAt_shift hη.hasDeriv_γ s hs).prodMk
        (hasDerivWithinAt_shift hη.hasDeriv_γ' s hs)
      rw [hacc _ (shift_mapsTo hs)] at this
      exact this
    exact fwdFlow_eq_of_solution _ (α := fun s => (η (s - T), η' (s - T))) (by simp) hd hs

/-- **The Stefanov–Uhlmann identity with the `C²` and coercivity hypotheses near the shell only.**
Let `g₁, g₂` be `C²` with lower bounds `c₁, c₂ > 0` on an open neighbourhood of the closed shell,
satisfy `CollarMetricBounds`, and have the same lens data. (Main's `CollarMetricBounds` still asks
for symmetry, continuity and the derivative `Dgⱼ` on the whole closed ball `‖x‖ ≤ R`, core
included, so `gⱼ` must still be continuous and differentiable there.) Then there is a flow
package for the pair (the flow of the blended extensions `blendMetric χⱼ gⱼ`) such that on every
`g₁` unit shell chord with endpoints on `S_R`, `∫₀^{2T} DΦ₂(γ, γ'; 2T - s)(0, a₂ - a₁) ds = 0`. -/
theorem nonlinear_chord_identity_near (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hn₁ : MetricNearShell g₁ r₀ R c₁ 2) (hn₂ : MetricNearShell g₂ r₀ R c₂ 2)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) :
    ∃ F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R,
      ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
        ‖γ (-T)‖ = R → ‖γ T‖ = R → ∫ s in (0 : ℝ)..2 * T, suIntegrand F γ γ' T s = 0 := by
  obtain ⟨χ₁, -, -, hG₁, hl₁, he₁⟩ := exists_blend_extension hn₁
  obtain ⟨χ₂, -, -, hG₂, hl₂, he₂⟩ := exists_blend_extension hn₂
  have hco : ∀ {c : ℝ} {G : Form3D}, 0 < c → (∀ x w, min c 1 * ‖w‖ ^ 2 ≤ G x w w) →
      PointwiseCoercive G := fun hc hl x => ⟨min _ 1, lt_min hc one_pos, hl x⟩
  exact ⟨metricChordFlowOfNear hR hc₀ hc₀' hg₁ hg₂ hG₁ hG₂ (hco hc₁ hl₁) (hco hc₂ hl₂) he₁ he₂,
    fun γ γ' γ'' T hγ h1 h2 => nonlinear_chord_identity hc₀ hg₁ _ hlens hγ h1 h2⟩

/-! ## Lens data whose `g₂` geodesics live in the closed ball -/

/-- A unit geodesic in the shell `r ≤ ‖x‖ ≤ R` is one in the closed ball `0 ≤ ‖x‖ ≤ R`. -/
lemma unitShellGeodesic_to_ball {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → E3} {r T : ℝ} (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r R T) :
    IsUnitShellGeodesic3D g Dg γ γ' γ'' 0 R T where
  hτ := hγ.hτ
  in_shell t ht := ⟨norm_nonneg _, (hγ.in_shell t ht).2⟩
  hasDeriv_γ := hγ.hasDeriv_γ
  hasDeriv_γ' := hγ.hasDeriv_γ'
  ode := hγ.ode
  unit := hγ.unit

/-- **The identity when the matching `g₂` geodesic only stays in the closed ball.** The package is
built on the ball (`r₀ = 0`), so the `C²`, coercivity and collar hypotheses are asked on the ball
for both metrics. The lens hypothesis is per chord: the `g₁` chord may lie in any shell
`r ≤ ‖x‖ ≤ R`, and its matching unit `g₂` geodesic need only lie in the closed ball. -/
theorem nonlinear_chord_identity_ball (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hg₁ : CollarMetricBounds g₁ Dg₁ 0 R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ 0 R c₀' C' M')
    (hn₁ : MetricNearShell g₁ 0 R c₁ 2) (hn₂ : MetricNearShell g₂ 0 R c₂ 2) :
    ∃ F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ 0 R,
      ∀ (γ γ' γ'' : ℝ → E3) (r T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r R T →
        (∃ η η' η'' : ℝ → E3, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' 0 R T ∧
          γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T) →
        ∫ s in (0 : ℝ)..2 * T, suIntegrand F γ γ' T s = 0 := by
  obtain ⟨χ₁, -, -, hG₁, hl₁, he₁⟩ := exists_blend_extension hn₁
  obtain ⟨χ₂, -, -, hG₂, hl₂, he₂⟩ := exists_blend_extension hn₂
  have hco : ∀ {c : ℝ} {G : Form3D}, 0 < c → (∀ x w, min c 1 * ‖w‖ ^ 2 ≤ G x w w) →
      PointwiseCoercive G := fun hc hl x => ⟨min _ 1, lt_min hc one_pos, hl x⟩
  refine ⟨metricChordFlowOfNear hR hc₀ hc₀' hg₁ hg₂ hG₁ hG₂ (hco hc₁ hl₁) (hco hc₂ hl₂) he₁ he₂,
    fun γ γ' γ'' r T hγ hη => ?_⟩
  have hγ0 := unitShellGeodesic_to_ball hγ
  have hT := hγ.hτ
  rw [chord_su_defect hc₀ hg₁ _ hγ0]
  obtain ⟨η, η', η'', hη, e1, e2, e3, e4⟩ := hη
  have := (metricChordFlowOfNear hR hc₀ hc₀' hg₁ hg₂ hG₁ hG₂ (hco hc₁ hl₁) (hco hc₂ hl₂) he₁
    he₂).traj η η' η'' T hη (2 * T) ⟨by linarith, le_rfl⟩
  rw [e1, e2, this, show 2 * T - T = T by ring, e3, e4, sub_self]

end MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
