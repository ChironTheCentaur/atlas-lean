/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D
public import MathlibExt.Analysis.ODE.SmoothDependence

/-!
# The cut-off geodesic flow is smooth in time and launch data (W1c input 2)

`fwdFlow` (`ConformalChordFlowOfMetric3D`) is the forward flow of a globally Lipschitz field; its
values at negative times are junk, so it is not smooth on all of `E × ℝ`. This file builds the
two-sided flow and proves it is `Cⁿ` jointly in launch point and time when the field is `Cⁿ`.

* `biFlow`: `fwdFlow hX x t` for `t ≥ 0`, `fwdFlow` of `-X` at `-t` for `t < 0`.
  `biFlow_of_nonneg`, `biFlow_zero`, `hasDerivAt_biFlow` (an integral curve of `X` on all of `ℝ`).
* `contDiff_biFlow`: `Cⁿ` field (`1 ≤ n`, `n = ∞` allowed) ⇒ `(x, t) ↦ biFlow hX x t` is `Cⁿ`
  on `E × ℝ`, from `ODE.contDiffOn_solutions` (#1723) with `U = U₀ = J = univ`, `t₀ = 0`.
  `contDiff_fderiv_biFlow`: then `(x, t) ↦ D_x biFlow` is `C^∞` for a `C^∞` field.
* `contDiff_kz_of_le`, `contDiff_gamma_of_le`, `contDiff_cutAccel_of_le`,
  `contDiff_geoField_cutAccel_of_le`: a `C^{n+1}` coercive metric has a `Cⁿ` cut-off spray.
* `metricChordFlowOfMetricSmooth`: #1721's package with speed cap `V ≥ chordV c₀ c₀'` and
  `Φ₂ := biFlow`; it agrees with `metricChordFlowOfMetricV` at times `τ ≥ 0`
  (`metricChordFlowOfMetricSmooth_Φ₂`, `metricChordFlowOfMetricSmooth_DΦ₂`).
  `contDiff_Φ₂_smooth`, `contDiff_DΦ₂_smooth`: for `C^∞` `g₂` both are `C^∞` on `(E3 × E3) × ℝ`.
* `contDiff_legendreFlow_DΦ_smooth`: W1b's `hD` for the Legendre conjugate of this package, with
  the joint smoothness input of `contDiff_legendreFlow_DΦ` discharged.

## Assumed

Only the hypotheses stated: for the smoothness theorems, `g₂` is `C^∞` on `E3` (with the global
lower bound of `MetricC2Extension`). Nothing is local to the shell: the cut-off spray is globally
Lipschitz, so the flow and its smoothness are global.

## References

Smooth dependence of ODE solutions on initial data: P. Hartman, *Ordinary Differential
Equations*, Ch. V, Cor. 4.1. No novelty is claimed.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal ContDiff
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D
open MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D
open MathlibExt.Analysis.Scattering.LegendreHamFlow3D

noncomputable section

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D

/-! ## Part A: the two-sided flow of a globally Lipschitz field -/

section BiFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {K : ℝ≥0}

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `-X` is Lipschitz with the constant of `X`. -/
lemma lipschitzWith_neg_field (hX : LipschitzWith K X) : LipschitzWith K (fun y => -X y) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_neg_neg]; exact hX.dist_le_mul a b

/-- **The two-sided flow**: the forward flow of `X` for `t ≥ 0`, the forward flow of `-X` at time
`-t` for `t < 0`. -/
def biFlow (hX : LipschitzWith K X) (x : E) (t : ℝ) : E :=
  if 0 ≤ t then fwdFlow hX x t else fwdFlow (lipschitzWith_neg_field hX) x (-t)

variable (hX : LipschitzWith K X)

lemma biFlow_of_nonneg (x : E) {t : ℝ} (ht : 0 ≤ t) : biFlow hX x t = fwdFlow hX x t := by
  simp [biFlow, ht]

lemma biFlow_of_neg (x : E) {t : ℝ} (ht : t < 0) :
    biFlow hX x t = fwdFlow (lipschitzWith_neg_field hX) x (-t) := by
  simp [biFlow, not_le.mpr ht]

lemma biFlow_zero (x : E) : biFlow hX x 0 = x := by
  rw [biFlow_of_nonneg hX x le_rfl, fwdFlow_zero]

/-- On times `τ ≥ 0` the space slices of `biFlow` and `fwdFlow` are the same map. -/
lemma biFlow_slice_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    (fun q => biFlow hX q τ) = fun q => fwdFlow hX q τ :=
  funext fun q => biFlow_of_nonneg hX q hτ

lemma eventuallyEq_biFlow_fwdFlow {p : E} {τ : ℝ} (hτ : 0 < τ) :
    (fun z : E × ℝ => biFlow hX z.1 z.2) =ᶠ[𝓝 (p, τ)] fun z => fwdFlow hX z.1 z.2 := by
  have : ∀ᶠ z : E × ℝ in 𝓝 (p, τ), 0 < z.2 :=
    (continuous_snd.tendsto (p, τ)).eventually (lt_mem_nhds hτ)
  filter_upwards [this] with z hz
  exact biFlow_of_nonneg hX z.1 hz.le

/-- The forward flow has a one-sided derivative on `Ici t` at every `t ≥ 0`. -/
lemma hasDerivWithinAt_Ici_fwdFlow (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fwdFlow hX x) (X (fwdFlow hX x t)) (Ici t) t :=
  hasDerivWithinAt_Ici_of_Icc ⟨ht, by linarith⟩
    (hasDerivWithinAt_fwdFlow hX x (t + 1) t ⟨ht, by linarith⟩)

/-- The forward flow is differentiable at every `t > 0`. -/
lemma hasDerivAt_fwdFlow_of_pos (x : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fwdFlow hX x) (X (fwdFlow hX x t)) t :=
  (hasDerivWithinAt_fwdFlow hX x (t + 1) t ⟨ht.le, by linarith⟩).hasDerivAt
    (Icc_mem_nhds ht (by linarith))

/-- **`biFlow` is an integral curve of `X` on all of `ℝ`.** At `t = 0` the one-sided derivatives
of the two halves are glued. -/
theorem hasDerivAt_biFlow (x : E) (t : ℝ) :
    HasDerivAt (biFlow hX x) (X (biFlow hX x t)) t := by
  have hN := lipschitzWith_neg_field hX
  -- the negative half, `s ↦ fwdFlow (-X) x (-s)`
  have hneg : ∀ s ≤ 0, HasDerivWithinAt (fun s => fwdFlow hN x (-s))
      (X (fwdFlow hN x (-s))) (Iic s) s := by
    intro s hs
    have h1 := hasDerivWithinAt_Ici_fwdFlow hN x (t := -s) (by linarith)
    have h2 := h1.scomp s ((hasDerivAt_neg s).hasDerivWithinAt (s := Iic s))
      (fun u hu => by simp only [mem_Ici]; exact neg_le_neg hu)
    simpa [Function.comp_def] using h2
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : biFlow hX x =ᶠ[𝓝 t] fun s => fwdFlow hN x (-s) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact biFlow_of_neg hX x hs
    have hd : HasDerivAt (fun s => fwdFlow hN x (-s)) (X (fwdFlow hN x (-t))) t := by
      have h1 := (hasDerivAt_fwdFlow_of_pos hN x (t := -t) (by linarith)).scomp t
        (hasDerivAt_neg t)
      simpa [Function.comp_def] using h1
    rw [biFlow_of_neg hX x ht]
    exact hd.congr_of_eventuallyEq hEq
  · have hR : HasDerivWithinAt (biFlow hX x) (X (biFlow hX x 0)) (Ici 0) 0 := by
      rw [biFlow_zero]
      have h := hasDerivWithinAt_Ici_fwdFlow hX x (t := 0) le_rfl
      rw [fwdFlow_zero] at h
      exact h.congr (fun s hs => biFlow_of_nonneg hX x hs) (by rw [biFlow_zero, fwdFlow_zero])
    have hL : HasDerivWithinAt (biFlow hX x) (X (biFlow hX x 0)) (Iic 0) 0 := by
      rw [biFlow_zero]
      have h := hneg 0 le_rfl
      simp only [neg_zero, fwdFlow_zero] at h
      refine h.congr (fun s hs => ?_) (by simp [biFlow_zero, fwdFlow_zero])
      rcases (mem_Iic.mp hs).lt_or_eq with h' | rfl
      · exact biFlow_of_neg hX x h'
      · simp [biFlow_zero, fwdFlow_zero]
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [biFlow_of_nonneg hX x ht.le]
    exact (hasDerivAt_fwdFlow_of_pos hX x ht).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds ht] with s hs; exact biFlow_of_nonneg hX x hs.le)

/-- Each orbit of `biFlow` is an integral curve of `X` on `ℝ`, in `ODE.contDiffOn_solutions`'s
form. -/
theorem isIntegralCurveOn_biFlow (x : E) :
    IsIntegralCurveOn (fun t => biFlow hX x t) (fun _ => X) univ :=
  fun t _ => (hasDerivAt_biFlow hX x t).hasDerivWithinAt

/-- **Joint `Cⁿ` dependence of the two-sided flow on launch point and time**, globally, for a
`Cⁿ` globally Lipschitz field on a finite-dimensional space (`1 ≤ n`, `n = ∞` allowed). -/
theorem contDiff_biFlow [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n) (hXs : ContDiff ℝ n X) :
    ContDiff ℝ n (fun z : E × ℝ => biFlow hX z.1 z.2) := by
  have hθ : ContDiffOn ℝ n (fun q : ℝ × E => biFlow hX q.2 q.1) (univ ×ˢ univ) :=
    ODE.contDiffOn_solutions (U := univ) (U₀ := univ) (J := univ) (t₀ := 0) hn isOpen_univ
      isOpen_univ isOpen_univ ordConnected_univ hXs.contDiffOn (fun _ _ => mem_univ _)
      (fun x _ => biFlow_zero hX x) (fun x _ => isIntegralCurveOn_biFlow hX x) (mem_univ _)
  rw [univ_prod_univ, contDiffOn_univ] at hθ
  exact hθ.comp (contDiff_snd.prodMk contDiff_fst)

/-- **The space derivative of the two-sided flow is `C^∞`** in `(x, t)` for a `C^∞` field. -/
theorem contDiff_fderiv_biFlow [FiniteDimensional ℝ E] (hXs : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun z : E × ℝ => fderiv ℝ (fun q => biFlow hX q z.2) z.1) := by
  have h := contDiff_biFlow hX (n := ⊤) le_top hXs
  have hu : ContDiff ℝ ∞ (Function.uncurry fun (z : E × ℝ) (q : E) => biFlow hX q z.2) :=
    h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact hu.fderiv contDiff_fst (by simp)

end BiFlow

/-! ## Part B: a `C^{n+1}` coercive metric has a `Cⁿ` cut-off spray -/

section Spray

theorem contDiff_kz_of_le {n : ℕ∞} {g : Form3D} (hg : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g) :
    ContDiff ℝ n (fun p : E3 × E3 => kz g p.1 p.2) := by
  have hD : ContDiff ℝ n (fun p : E3 × E3 => fderiv ℝ g p.1) :=
    (hg.fderiv_right (m := n) le_rfl).comp contDiff_fst
  have h1 : ContDiff ℝ n (fun p : E3 × E3 => fderiv ℝ g p.1 p.2 p.2) :=
    (hD.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hA1 : ContDiff ℝ n (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ ℝ p.2) :=
    (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hA2 : ContDiff ℝ n
      (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) p.2) :=
    (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) :
      E3 →L[ℝ] (E3 →L[ℝ] E3 →L[ℝ] ℝ) →L[ℝ] E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ n (fun p : E3 × E3 => metricD g p.1 p.2 p.2) :=
    hA1.clm_comp (hA2.clm_comp hD)
  exact h1.sub (h2.const_smul _)

theorem contDiff_gamma_of_le {n : ℕ∞} {g : Form3D} (hg : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g)
    (hco : PointwiseCoercive g) : ContDiff ℝ n (fun p : E3 × E3 => gamma g p.1 p.2) := by
  have hinv : ContDiff ℝ n (fun x => ContinuousLinearMap.inverse (g x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨c, hc, h⟩ := hco x
    obtain ⟨e, he⟩ := exists_equiv_of_coercive hc h
    have h1 : ContDiffAt ℝ n ContinuousLinearMap.inverse (g x) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact h1.comp x (hg.of_le le_self_add).contDiffAt
  exact (hinv.comp contDiff_fst).clm_apply (contDiff_kz_of_le hg).neg

theorem contDiff_cutAccel_of_le {n : ℕ∞} {R V : ℝ} {g : Form3D}
    (hg : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g) (hco : PointwiseCoercive g) :
    ContDiff ℝ n (fun p : E3 × E3 => cutAccel R V g p.1 p.2) :=
  (cutBump R V).contDiff.smul (contDiff_gamma_of_le hg hco)

theorem contDiff_geoField_cutAccel_of_le {n : ℕ∞} {R V : ℝ} {g : Form3D}
    (hg : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g) (hco : PointwiseCoercive g) :
    ContDiff ℝ n (geoField (cutAccel R V g)) :=
  contDiff_snd.prodMk (contDiff_cutAccel_of_le hg hco)

/-- A `C^∞` coercive metric has a `C^∞` cut-off spray. -/
theorem contDiff_geoField_cutAccel_smooth {R V : ℝ} {g : Form3D} (hg : ContDiff ℝ ∞ g)
    (hco : PointwiseCoercive g) : ContDiff ℝ ∞ (geoField (cutAccel R V g)) :=
  contDiff_geoField_cutAccel_of_le (n := ⊤) (by simpa using hg) hco

end Spray

/-! ## Part C: the smooth flow package -/

section Package

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ R c₀ C M c₀' C' M' : ℝ}

/-- The Lipschitz certificate of the cut-off spray of `g₂` used by #1721's package. -/
theorem cutLip (hc₀' : 0 < c₀') {c₀ : ℝ} (hE : MetricC2Extension g₁ g₂ c₀ c₀') (R V : ℝ) :
    LipschitzWith (exists_lipschitz_geoField_cutAccel (R := R) (V := V) hE.metric₂
      (hE.coercive₂ hc₀')).choose (geoField (cutAccel R V g₂)) :=
  (exists_lipschitz_geoField_cutAccel (R := R) (V := V) hE.metric₂ (hE.coercive₂ hc₀')).choose_spec

/-- **#1721's flow package with the two-sided flow.** Same accelerations and speed cap `V` as
`metricChordFlowOfMetricV`; `Φ₂ := biFlow` of the cut-off spray of `g₂`, `DΦ₂` its space
derivative. Every field is a statement at times `τ ≥ 0`, where it agrees with the one-sided
package. -/
def metricChordFlowOfMetricSmooth (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hE : MetricC2Extension g₁ g₂ c₀ c₀') (V : ℝ) (hV : chordV c₀ c₀' ≤ V) :
    ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R :=
  let F₀ := metricChordFlowOfMetricV hR hc₀ hc₀' hg₁ hg₂ hE V hV
  let hX := cutLip hc₀' hE R V
  { a₁ := F₀.a₁
    a₂ := F₀.a₂
    Φ₂ := biFlow hX
    DΦ₂ := fun p τ => fderiv ℝ (fun q => biFlow hX q τ) p
    V := F₀.V
    speed := F₀.speed
    accel₁ := F₀.accel₁
    accel₂ := F₀.accel₂
    cont_a₁ := F₀.cont_a₁
    cont_a₂ := F₀.cont_a₂
    cont_Φ := F₀.cont_Φ.congr fun z hz => biFlow_of_nonneg hX z.1 hz.2
    cont_D := F₀.cont_D.congr fun z hz => by
      simp only; rw [biFlow_slice_of_nonneg hX hz.2]; rfl
    hasFDeriv := fun p τ hτ => by
      have h := F₀.hasFDeriv p τ hτ
      rw [biFlow_slice_of_nonneg hX hτ.le, biFlow_of_nonneg hX p hτ.le]
      exact h.congr_of_eventuallyEq (eventuallyEq_biFlow_fwdFlow hX hτ)
    transport := fun p τ hτ => by
      rw [biFlow_slice_of_nonneg hX hτ.le, biFlow_of_nonneg hX p hτ.le]
      exact F₀.transport p τ hτ
    init := fun p => biFlow_zero hX p
    D_zero := fun p => by
      rw [biFlow_slice_of_nonneg hX le_rfl]
      exact F₀.D_zero p
    semigroup := fun p s hs τ hτ => by
      rw [biFlow_of_nonneg hX _ hs, biFlow_of_nonneg hX _ hτ,
        biFlow_of_nonneg hX _ (add_nonneg hs hτ)]
      exact F₀.semigroup p s hs τ hτ
    traj := fun η η' η'' T hη s hs => by
      rw [biFlow_of_nonneg hX _ hs.1]
      exact F₀.traj η η' η'' T hη s hs }

variable (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
  (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
  (hE : MetricC2Extension g₁ g₂ c₀ c₀') (V : ℝ) (hV : chordV c₀ c₀' ≤ V)

lemma metricChordFlowOfMetricSmooth_V :
    (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).V = V := rfl

lemma metricChordFlowOfMetricSmooth_a₂ :
    (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).a₂ = cutAccel R V g₂ := rfl

/-- At times `τ ≥ 0` the flow is #1721's (`metricChordFlowOfMetricV`). -/
lemma metricChordFlowOfMetricSmooth_Φ₂ (p : E3 × E3) {τ : ℝ} (hτ : 0 ≤ τ) :
    (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).Φ₂ p τ =
      (metricChordFlowOfMetricV hR hc₀ hc₀' hg₁ hg₂ hE V hV).Φ₂ p τ :=
  biFlow_of_nonneg _ p hτ

/-- At times `τ ≥ 0` the flow derivative is #1721's. -/
lemma metricChordFlowOfMetricSmooth_DΦ₂ (p : E3 × E3) {τ : ℝ} (hτ : 0 ≤ τ) :
    (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).DΦ₂ p τ =
      (metricChordFlowOfMetricV hR hc₀ hc₀' hg₁ hg₂ hE V hV).DΦ₂ p τ := by
  change fderiv ℝ (fun q => biFlow _ q τ) p = _
  rw [biFlow_slice_of_nonneg _ hτ]
  rfl

/-- The flow is an integral curve of the cut-off spray for every time, negative ones included. -/
theorem hasDerivAt_Φ₂_smooth (p : E3 × E3) (t : ℝ) :
    HasDerivAt ((metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).Φ₂ p)
      (geoField (cutAccel R V g₂)
        ((metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).Φ₂ p t)) t :=
  hasDerivAt_biFlow _ p t

/-- **`Φ₂` is `C^∞` jointly in launch data and time**, for a `C^∞` metric `g₂`. -/
theorem contDiff_Φ₂_smooth (hgs₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun y : (E3 × E3) × ℝ =>
      (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).Φ₂ y.1 y.2) :=
  contDiff_biFlow _ (n := ⊤) le_top
    (contDiff_geoField_cutAccel_smooth hgs₂ (hE.coercive₂ hc₀'))

/-- **`DΦ₂` is `C^∞` jointly in launch data and time**, for a `C^∞` metric `g₂`. -/
theorem contDiff_DΦ₂_smooth (hgs₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun y : (E3 × E3) × ℝ =>
      (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).DΦ₂ y.1 y.2) :=
  contDiff_fderiv_biFlow _ (contDiff_geoField_cutAccel_smooth hgs₂ (hE.coercive₂ hc₀'))

/-- **W1b's `hD` for the smooth package.** The Legendre conjugate's `DΦ`, read in any smooth chart
`κc`, is `C^∞` in (chart point, time): `contDiff_legendreFlow_DΦ` with its joint-smoothness input
discharged. -/
theorem contDiff_legendreFlow_DΦ_smooth {Gm₂ : CoMetric3D}
    (hg : ContDiff ℝ 1 g₂) (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v) (hgs : ContDiff ℝ ∞ g₂) (hGms : ContDiff ℝ ∞ Gm₂)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {κc : P → Phase3}
    (hκ : ContDiff ℝ ∞ κc) :
    ContDiff ℝ ∞ (fun z : P × ℝ =>
      (legendreFlow (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV) hg hGm hLM
        hML).DΦ (κc z.1) z.2) :=
  contDiff_legendreFlow_DΦ _ hg hGm hLM hML hgs hGms
    (contDiff_Φ₂_smooth hR hc₀ hc₀' hg₁ hg₂ hE V hV hgs)
    (contDiff_DΦ₂_smooth hR hc₀ hc₀' hg₁ hg₂ hE V hV hgs) hκ

end Package

end MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D
