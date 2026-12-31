/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordLaunchUnique3D

/-!
# The chart part of a global chord (`BR-13c-V2`)

In a cap chart `e` with chart metric `g` and an `A2` geodesic family `φ` of `g`, the chart
geodesic `u ↦ exp_x(u L)` of a `g`-unit launch `L` is a unit-speed geodesic of `g`
(`chart_geodesicOn`), and, by `A5`, the global unit chord through the launch
`(e⁻¹ x, D(e⁻¹)(x) L)` is its image under `e⁻¹` on every window where the chart geodesic stays in
the chart's target (`chord_eq_chart`).

## Main results

* `speed_const`: the speed is constant along a geodesic phase curve of a smooth metric.
* `chart_geodesicOn`: the chart geodesic is a `GeodesicOn` on `[-τ, τ]` with initial velocity `L`.
* `chord_eq_chart`: `γ (t₀ + u) = e⁻¹ (k u)` and `γ' (t₀ + u) = D(e⁻¹)(k u) (k' u)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.ChordLaunchUnique3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordChartPart3D

variable {g : Form3D}

lemma hasFDerivAt_metric_apply (hg : SmoothMetric g) (x a b : E3) :
    HasFDerivAt (fun y => g y a b) (metricDeriv g x a b) x := by
  have h := (hg.smooth.differentiable (by norm_num) x).hasFDerivAt
  have h2 := (h.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  convert h2 using 1
  ext u
  simp [metricDeriv_apply]

/-- **Speed is constant along a geodesic phase curve** of a smooth metric. -/
lemma speed_const (hg : SmoothMetric g) {f : ℝ → E3 × E3} {a b : ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (geodesicField g (metricDeriv g) (f s)) (Icc a b) s)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    g (f t).1 (f t).2 (f t).2 = g (f s).1 (f s).2 (f s).2 := by
  have hd0 : ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun u => g (f u).1 (f u).2 (f u).2) 0 (Icc a b) u := by
    intro u hu
    have h1 := (hf u hu).fst
    have h2 := (hf u hu).snd
    simp only [geodesicField] at h1 h2
    have hg1 : HasDerivWithinAt (fun r => g (f r).1 (f u).2 (f u).2)
        (metricDeriv g (f u).1 (f u).2 (f u).2 (f u).2) (Icc a b) u :=
      (hasFDerivAt_metric_apply hg _ _ _).comp_hasDerivWithinAt u h1
    have hB : HasDerivWithinAt (fun r => g (f r).1 (f r).2 (f r).2)
        (metricDeriv g (f u).1 (f u).2 (f u).2 (f u).2 +
          (g (f u).1 (christoffel g (metricDeriv g) (f u).1 (f u).2) (f u).2 +
            g (f u).1 (f u).2 (christoffel g (metricDeriv g) (f u).1 (f u).2))) (Icc a b) u := by
      have hgc : HasDerivWithinAt (fun r => g (f r).1) (fderiv ℝ g (f u).1 (f u).2) (Icc a b) u :=
        (hg.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivWithinAt u h1
      have := (hgc.clm_apply h2).clm_apply h2
      convert this using 1
      simp only [metricDeriv_apply, _root_.add_apply]
      ring
    have hz : metricDeriv g (f u).1 (f u).2 (f u).2 (f u).2 +
        (g (f u).1 (christoffel g (metricDeriv g) (f u).1 (f u).2) (f u).2 +
          g (f u).1 (f u).2 (christoffel g (metricDeriv g) (f u).1 (f u).2)) = 0 := by
      have h := christoffel_metricDeriv_spec (hg.coercive (f u).1) (f u).2 (f u).2
      rw [hg.symm (f u).1 (f u).2]
      simp only [koszulForm] at h
      linarith
    rwa [hz] at hB
  have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd0
    (fun _ _ => by simp) hs ht
  rw [zero_mul] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

variable {C S P : Set (E3 × E3)} {δ T : ℝ} {φ : E3 × E3 → ℝ → E3 × E3}

/-- **The chart geodesic in the direction `L`**, as a geodesic on `[-τ, τ]`: positions
`exp_x(u L)`, velocities from the flow at the launch `τ' L` slowed down by `τ'`. -/
theorem chart_geodesicOn (hg : SmoothMetric g) (hF : IsGeodesicFamily g univ C S δ T φ P)
    {x L : E3} {ρ τ : ℝ} (hP : ∀ w ∈ ball (0 : E3) ρ, (x, w) ∈ P) (hτ : 0 < τ)
    (hτL : τ * ‖L‖ < ρ) (hL : g x L L = 1) :
    ∃ k' : ℝ → E3,
      GeodesicOn g (metricDeriv g) (fun u => expMap g φ (x, u • L)) k'
        (fun u => christoffel g (metricDeriv g) (expMap g φ (x, u • L)) (k' u)) (-τ) τ ∧
      k' 0 = L ∧ ∀ u ∈ Icc (-τ) τ, φ (x, u • L) 1 = (expMap g φ (x, u • L), u • k' u) := by
  have hρ : 0 < ρ := lt_of_le_of_lt (by positivity) hτL
  -- a launch time `τ' > τ` with `τ' L` still a launch of the family
  obtain ⟨τ', hτ'τ, hτ'L⟩ : ∃ τ', τ < τ' ∧ τ' * ‖L‖ < ρ := by
    rcases (norm_nonneg L).eq_or_lt with h | h
    · exact ⟨τ + 1, by linarith, by rw [← h, mul_zero]; exact hρ⟩
    · refine ⟨(τ + ρ / ‖L‖) / 2, ?_, ?_⟩
      · have : τ < ρ / ‖L‖ := by rw [lt_div_iff₀ h]; exact hτL
        linarith
      · have : (τ + ρ / ‖L‖) / 2 * ‖L‖ = (τ * ‖L‖ + ρ) / 2 := by field_simp
        rw [this]; linarith
  have hτ'0 : 0 < τ' := hτ.trans hτ'τ
  set q : E3 × E3 := (x, τ' • L)
  have hq : q ∈ P := hP _ (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hτ'0.le]; exact hτ'L)
  have hT1 : (1 : ℝ) < T := hF.one_lt
  have hcs : ∀ s ∈ Icc (-τ) τ, τ'⁻¹ * s ∈ Ioo (-T) T := fun s hs => by
    have h1 : |τ'⁻¹ * s| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hτ'0, inv_mul_le_iff₀ hτ'0, mul_one]
      exact (abs_le.2 hs).trans hτ'τ.le
    exact abs_lt.1 (h1.trans_lt hT1)
  set f : ℝ → E3 × E3 := fun s => scaleVel τ'⁻¹ (φ q (τ'⁻¹ * s))
  have hfd : ∀ s ∈ Icc (-τ) τ, HasDerivAt f (geodesicField g (metricDeriv g) (f s)) s :=
    fun s hs => hasDerivAt_scaleVel_flow hF hq _ (hcs s hs)
  -- positions are the exponential map
  have hpos : ∀ s ∈ Icc (-τ) τ, (f s).1 = expMap g φ (x, s • L) := fun s hs => by
    simp only [f, scaleVel_apply]
    have hsq : (x, (τ'⁻¹ * s) • (τ' • L)) ∈ P := hP _ (by
      rw [smul_smul, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have : τ'⁻¹ * s * τ' = s := by field_simp
      rw [this]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_le.2 hs) (norm_nonneg L)) hτL)
    rw [fst_flow_eq_expMap hF hq hsq (hcs s hs), smul_smul]
    congr 3
    field_simp
  set k' : ℝ → E3 := fun s => (f s).2
  have hf0 : f 0 = (x, L) := by
    simp only [f, q, mul_zero, hF.init _ hq, scaleVel_apply, smul_smul,
      inv_mul_cancel₀ hτ'0.ne', one_smul]
  have hfw : ∀ s ∈ Icc (-τ) τ,
      HasDerivWithinAt f (geodesicField g (metricDeriv g) (f s)) (Icc (-τ) τ) s :=
    fun s hs => (hfd s hs).hasDerivWithinAt
  have hflow : ∀ u ∈ Icc (-τ) τ, φ (x, u • L) 1 = (expMap g φ (x, u • L), u • k' u) := by
    intro u hu
    have hc : (τ'⁻¹ * u) • (τ' • L) = u • L := by
      rw [smul_smul]; congr 1; field_simp
    have hcq : (x, (τ'⁻¹ * u) • (τ' • L)) ∈ P := by
      rw [hc]
      exact hP _ (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_le.2 hu) (norm_nonneg L)) hτL)
    have h1 := flow_smul hF hq hcq (t := 1) ⟨by linarith, hT1⟩ (by rw [mul_one]; exact hcs u hu)
    rw [hc, mul_one] at h1
    rw [h1, ← hpos u hu]
    simp only [f, k', scaleVel_apply, smul_smul, Prod.mk.injEq, mul_comm u τ'⁻¹]
    exact ⟨rfl, rfl⟩
  refine ⟨k', ⟨fun s hs => ?_, fun s hs => ?_, fun s hs w => ?_, fun s hs => ?_⟩, by
    simp [k', hf0], hflow⟩
  · have h1 : HasDerivWithinAt (fun u => (f u).1) (f s).2 (Icc (-τ) τ) s :=
      (hfw s hs).fst
    exact h1.congr_of_mem (fun u hu => (hpos u hu).symm) hs
  · have h1 : HasDerivWithinAt (fun u => (f u).2)
        (christoffel g (metricDeriv g) (f s).1 (f s).2) (Icc (-τ) τ) s :=
      (hfw s hs).snd
    rw [← hpos s hs]
    exact h1
  · rw [← hpos s hs]
    exact christoffel_metricDeriv_spec (hg.coercive _) _ w
  · rw [← hpos s hs]
    have := speed_const hg hfw ⟨by linarith, by linarith⟩ hs (s := 0)
    rw [this, hf0]
    exact hL

/-- A geodesic of a smooth metric on `[a, b]` is a geodesic phase curve there. -/
lemma phase_of_geodesicOn (hg : SmoothMetric g) {γ γ' γ'' : ℝ → E3} {a b : ℝ}
    (hγ : GeodesicOn g (metricDeriv g) γ γ' γ'' a b) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun t => (γ t, γ' t)) (geodesicField g (metricDeriv g) (γ s, γ' s))
      (Icc a b) s := by
  refine ((hγ.hasDeriv_γ s hs).prodMk (hγ.hasDeriv_γ' s hs)).congr_deriv ?_
  simp only [geodesicField, eq_christoffel_of_koszul (hg.coercive _) (hγ.ode s hs)]

/-- **The global chord through a chart launch is the chart geodesic, pushed by `e⁻¹`**, on the
part of the chord that stays in the window `[t₀ - τ, t₀ + τ]` where the chart geodesic is in the
chart's target (`A5`). -/
theorem chord_eq_chart (hA5 : A5GeodesicStatement) {G : Form3D} (hG : SmoothMetric G)
    (hg : SmoothMetric g) {r ρ : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}
    (hc : CapChart G r p e g ρ) {k k' k'' : ℝ → E3} {τ : ℝ} (hτ : 0 < τ)
    (hk : GeodesicOn g (metricDeriv g) k k' k'' (-τ) τ) (hkt : ∀ u ∈ Icc (-τ) τ, k u ∈ e.target)
    {γ γ' γ'' : ℝ → E3} {r_in R T t₀ : ℝ}
    (hγ : IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' r_in R T)
    (hwin₁ : -T ≤ t₀ - τ) (hwin₂ : t₀ + τ ≤ T)
    (h0 : γ t₀ = e.symm (k 0)) (h0' : γ' t₀ = fderiv ℝ e.symm (k 0) (k' 0)) :
    ∀ u ∈ Icc (-τ) τ, γ (t₀ + u) = e.symm (k u) ∧
      γ' (t₀ + u) = fderiv ℝ e.symm (k u) (k' u) := by
  obtain ⟨ζ'', hζ⟩ := hA5 G g r ρ p e hG hg hc k k' k'' (-τ) τ (by linarith) hk hkt
  have hf := phase_shift (c := t₀) (a' := -τ) (b' := τ)
    (fun s hs => phase_of_shell hG hγ hs) (by linarith) (by linarith)
  have hz := fun s (hs : s ∈ Icc (-τ) τ) => phase_of_geodesicOn hG hζ hs
  have heq := phase_eqOn hG (t₀ := 0) ⟨by linarith, by linarith⟩ hf hz (by simp [h0, h0'])
  intro u hu
  have := heq hu
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end MathlibExt.Analysis.Scattering.ChordChartPart3D
