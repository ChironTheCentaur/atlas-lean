/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordAmpMatch3D
public import MathlibExt.Analysis.Scattering.CapChartTangency3D

/-!
# The transform of one chart launch, sheet by sheet (`BR-13c-V2`)

A chord launched from the chart point `x` in the chart direction `L` follows the chart geodesic
`u ↦ exp_x(u L)` over a window `[-τ, τ]` that holds the support of the field, so its transform is
an integral over that window in chart terms. Paired with a vector and split at `u = 0`, it is a
sum over entries of a forward and a backward line integral.

## Main results

* `geodesicOn_dist_le`: a unit-speed geodesic of a metric `≥ c` moves at speed `≤ 1 / √c`.
* `chordTransform_eq_chart`: the chord transform as an integral along the chart geodesic.
* `integral_Ioo_split`: `∫_{-τ}^{τ} H = ∫_0^τ H(u) + ∫_0^τ H(-u)` for `H` integrable on `[-τ, τ]`.
* `inner_transform_sheets`: `⟪a, Λ ∫ M u (f u)⟫` as a sum over entries of two sheets.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ChordNoReentry3D
open MathlibExt.Analysis.Scattering.ChordLaunchUnique3D
open MathlibExt.Analysis.Scattering.ChordChartPart3D
open MathlibExt.Analysis.Scattering.ChordWindow3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.ChordAmpMatch3D
open MathlibExt.Analysis.Scattering.CapChartTangency3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordLaunchChart3D


/-- A geodesic of a metric bounded below by `c` moves at Euclidean speed at most `1 / √c`. -/
lemma geodesicOn_dist_le {g : Form3D} {c : ℝ} (hc : 0 < c) (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w)
    {k k' k'' : ℝ → E3} {a b : ℝ} (hk : GeodesicOn g (metricDeriv g) k k' k'' a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : ‖k t - k s‖ ≤ (√c)⁻¹ * |t - s| := by
  have hv : ∀ u ∈ Icc a b, ‖k' u‖ ≤ (√c)⁻¹ := fun u hu => by
    have h1 := hlow (k u) (k' u)
    rw [hk.unit u hu] at h1
    have hs : 0 < √c := Real.sqrt_pos.2 hc
    have h2 : (√c * ‖k' u‖) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hc.le]; linarith
    have h3 : √c * ‖k' u‖ ≤ 1 :=
      (pow_le_one_iff_of_nonneg (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [inv_eq_one_div, le_div_iff₀ hs]
    linarith
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := k) (f' := k') (C := (√c)⁻¹) (fun u hu => hk.hasDeriv_γ u hu) hv hs ht
  rwa [Real.norm_eq_abs] at this

variable {G g : Form3D} {Cf Sf Pf : Set (E3 × E3)} {δf Tf : ℝ} {φ : E3 × E3 → ℝ → E3 × E3}

/-- `exp_x(0) = x` for a launch `(x, 0)` of the family. -/
lemma expMap_zero (hF : IsGeodesicFamily g univ Cf Sf δf Tf φ Pf) {x : E3} (hx : (x, 0) ∈ Pf) :
    expMap g φ (x, 0) = x := by
  have h := fst_flow_eq_expMap hF hx (by simpa using hx) (s := 1) ⟨by linarith [hF.one_lt],
    hF.one_lt⟩
  rw [hF.flow_zero hx ⟨by linarith [hF.one_lt], hF.one_lt⟩, one_smul] at h
  exact h.symm

/-- **The transform of a chart launch is an integral along the chart geodesic.** Under `A5`, if
the chart geodesic of `L` stays in the target on `[-τ, τ]`, the global chord through
`(e⁻¹ x, D(e⁻¹)(x) L)` runs at least `τ` past `t₀` both ways, and the pulled field vanishes on the
chord at times `|t - t₀| ≥ τ`, then the transform is the integral over `(-τ, τ)` of the weight
along `e⁻¹` of the chart geodesic, applied to `F` at the chart points. -/
theorem chordTransform_eq_chart (hA5 : A5GeodesicStatement) (hG : SmoothMetric G)
    (hg : SmoothMetric g) {r ρ : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}
    (hc : CapChart G r p e g ρ) (hF : IsGeodesicFamily g univ Cf Sf δf Tf φ Pf)
    (DΦ₂ : Weight) {x L : E3} {ρ₂ τ : ℝ} (hP : ∀ w ∈ ball (0 : E3) ρ₂, (x, w) ∈ Pf) (hτ : 0 < τ)
    (hτL : τ * ‖L‖ < ρ₂) (hL : g x L L = 1)
    (hkt : ∀ u ∈ Icc (-τ) τ, expMap g φ (x, u • L) ∈ e.target)
    {γ γ' γ'' : ℝ → E3} {r_in R T t₀ : ℝ}
    (hγ : IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' r_in R T)
    (h0 : γ t₀ = e.symm x) (h0' : γ' t₀ = fderiv ℝ e.symm x L)
    (hw₁ : -T ≤ t₀ - τ) (hw₂ : t₀ + τ ≤ T) {F : E3 → E3}
    (hNR : ∀ t ∈ Icc (-T) T, τ ≤ |t - t₀| → pullField e F (γ t) = 0) :
    ∃ k' : ℝ → E3,
      GeodesicOn g (metricDeriv g) (fun u => expMap g φ (x, u • L)) k'
        (fun u => christoffel g (metricDeriv g) (expMap g φ (x, u • L)) (k' u)) (-τ) τ ∧
      (∀ u ∈ Icc (-τ) τ, φ (x, u • L) 1 = (expMap g φ (x, u • L), u • k' u)) ∧
      (∀ u ∈ Icc (-τ) τ, γ (t₀ + u) = e.symm (expMap g φ (x, u • L)) ∧
        γ' (t₀ + u) = fderiv ℝ e.symm (expMap g φ (x, u • L)) (k' u)) ∧
      chordTransform G DΦ₂ (pullField e F) γ γ' T =
        ∫ u in Ioo (-τ) τ,
          DΦ₂ (e.symm (expMap g φ (x, u • L)), fderiv ℝ e.symm (expMap g φ (x, u • L)) (k' u))
            (T - t₀ - u)
            (0, projP G (e.symm (expMap g φ (x, u • L)))
              (fderiv ℝ e.symm (expMap g φ (x, u • L)) (k' u)) (F (expMap g φ (x, u • L)))) := by
  obtain ⟨k', hk, hk0, hflow⟩ := chart_geodesicOn hg hF hP hτ hτL hL
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt (by positivity) hτL
  have hx0 : expMap g φ (x, (0 : ℝ) • L) = x := by
    rw [zero_smul]; exact expMap_zero hF (hP 0 (mem_ball_self hρ₂))
  have hid := chord_eq_chart hA5 hG hg hc hτ hk hkt hγ hw₁ hw₂ (by rw [hx0, h0])
    (by rw [hx0, hk0, h0'])
  refine ⟨k', hk, hflow, hid, ?_⟩
  rw [chordTransform_eq_window DΦ₂ (pullField e F) hγ hw₁ hw₂ hNR]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have huI : u ∈ Icc (-τ) τ := Ioo_subset_Icc_self hu
  obtain ⟨h1, h2⟩ := hid u huI
  have hsrc : e.symm (expMap g φ (x, u • L)) ∈ e.source := e.map_target (hkt u huI)
  have hpull : pullField e F (e.symm (expMap g φ (x, u • L))) = F (expMap g φ (x, u • L)) := by
    classical
    simp only [pullField, hsrc, ite_true, e.right_inv (hkt u huI)]
  simp only [h1, h2, hpull]

/-- **Two sheets of a line integral**, for a function integrable on `[-τ, τ]`. -/
lemma integral_Ioo_split {H : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hH : IntegrableOn H (Icc (-τ) τ)) :
    ∫ t in Ioo (-τ) τ, H t = (∫ t in Ioo 0 τ, H t) + ∫ t in Ioo 0 τ, H (-t) := by
  have hii : ∀ a b : ℝ, a ∈ Icc (-τ) τ → b ∈ Icc (-τ) τ → IntervalIntegrable H volume a b :=
    fun a b ha hb => (hH.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ⟩
  have hm : -τ ∈ Icc (-τ) τ := ⟨le_rfl, by linarith⟩
  have hp : τ ∈ Icc (-τ) τ := ⟨by linarith, le_rfl⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hτ,
    ← intervalIntegral.integral_of_le hτ, ← intervalIntegral.integral_add_adjacent_intervals
      (hii (-τ) 0 hm h0) (hii 0 τ h0 hp), intervalIntegral.integral_comp_neg, neg_zero, add_comm]

/-- A continuous family of linear maps applied to a bounded measurable function is integrable on
a compact interval. -/
lemma integrableOn_clm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : ℝ → E3 →L[ℝ] V} {f : ℝ → E3} {a b m : ℝ}
    (hM : ContinuousOn M (Icc a b)) (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hfb : ∀ u, ‖f u‖ ≤ m) : IntegrableOn (fun u => M u (f u)) (Icc a b) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  have hMm : AEStronglyMeasurable M (volume.restrict (Icc a b)) :=
    hM.aestronglyMeasurable measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  refine Integrable.of_bound (C := B * m) ?_ ?_
  · exact (ContinuousLinearMap.apply ℝ V : E3 →L[ℝ] (E3 →L[ℝ] V) →L[ℝ] V
      ).aestronglyMeasurable_comp₂ (μ := volume.restrict (Icc a b)) hf hMm
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu => ?_)
    calc ‖M u (f u)‖ ≤ ‖M u‖ * ‖f u‖ := (M u).le_opNorm _
      _ ≤ B * m := mul_le_mul (hB u hu) (hfb u) (norm_nonneg _)
          ((norm_nonneg _).trans (hB u hu))

/-- The map `f ↦ fⱼ eⱼ`. -/
noncomputable def coordProj (j : Fin 3) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))

lemma coordProj_apply (j : Fin 3) (f : E3) :
    coordProj j f = f j • EuclideanSpace.single j (1 : ℝ) := rfl

lemma sum_coordProj (f : E3) : ∑ j : Fin 3, coordProj j f = f := by
  simp only [coordProj_apply]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr f]
  simp

/-- **The inner product with the transform, sheet by sheet and entry by entry.** For a continuous
family `M` on `[-τ, τ]`, a bounded measurable `f`, and any linear `Λ`,
`⟪a, Λ ∫_{-τ}^{τ} M u (f u)⟫ = ∑ᵢ ∑ⱼ aᵢ (∫_0^τ (Λ M u eⱼ)ᵢ fⱼ(u) + ∫_0^τ (Λ M (-u) eⱼ)ᵢ fⱼ(-u))`. -/
theorem inner_transform_sheets (Λ : (E3 × E3) →L[ℝ] E3) (a : E3) {M : ℝ → E3 →L[ℝ] E3 × E3}
    {f : ℝ → E3} {τ m : ℝ} (hτ : 0 ≤ τ) (hM : ContinuousOn M (Icc (-τ) τ))
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (-τ) τ))) (hfb : ∀ u, ‖f u‖ ≤ m) :
    inner ℝ a (Λ (∫ u in Ioo (-τ) τ, M u (f u))) =
      ∑ i : Fin 3, ∑ j : Fin 3, a i *
        ((∫ u in Ioo 0 τ, Λ (M u (EuclideanSpace.single j 1)) i * f u j) +
          ∫ u in Ioo 0 τ, Λ (M (-u) (EuclideanSpace.single j 1)) i * f (-u) j) := by
  have hH := integrableOn_clm_apply hM hf hfb
  rw [inner_clm_integral Λ (hH.mono_set Ioo_subset_Icc_self) a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  -- each entry is integrable on `[-τ, τ]`
  set N : Fin 3 → ℝ → E3 →L[ℝ] ℝ := fun j u =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (Λ.comp ((M u).comp (coordProj j)))
  have hN : ∀ j, ∀ u, N j u (f u) = Λ (M u (EuclideanSpace.single j 1)) i * f u j := fun j u => by
    simp only [N, ContinuousLinearMap.comp_apply, coordProj_apply, map_smul, smul_eq_mul]
    rw [mul_comm]; rfl
  have hNc : ∀ j, ContinuousOn (N j) (Icc (-τ) τ) := fun j => by
    have h1 : Continuous fun A : E3 →L[ℝ] E3 × E3 =>
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (Λ.comp (A.comp (coordProj j))) := by
      fun_prop
    exact h1.comp_continuousOn hM
  have hint : ∀ j, IntegrableOn (fun u => Λ (M u (EuclideanSpace.single j 1)) i * f u j)
      (Icc (-τ) τ) := fun j =>
    (integrableOn_clm_apply (hNc j) hf hfb).congr_fun (fun u _ => hN j u) measurableSet_Icc
  have hsum : ∀ u, Λ (M u (f u)) i = ∑ j : Fin 3, Λ (M u (EuclideanSpace.single j 1)) i * f u j :=
    fun u => by
      simp_rw [← hN]
      conv_lhs => rw [← sum_coordProj (f u)]
      simp only [map_sum, N, ContinuousLinearMap.comp_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
  simp_rw [hsum]
  rw [integral_finsetSum _ fun j _ => (hint j).mono_set Ioo_subset_Icc_self]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_Ioo_split hτ (hint j)

end MathlibExt.Analysis.Scattering.ChordLaunchChart3D
