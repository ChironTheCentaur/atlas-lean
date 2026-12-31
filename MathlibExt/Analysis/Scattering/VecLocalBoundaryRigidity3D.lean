/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapWire3D
public import MathlibExt.Analysis.Scattering.VecLocalLensData3D
public import MathlibExt.Analysis.Scattering.VecLocalTransfer3D

/-!
# Conformal rigidity from the lens data near one boundary point (`BR-13`, target 2)

Stefanov, Uhlmann and Vasy prove that the lens data (or the boundary distance function) near a
strictly convex boundary point `p` determine a conformal factor near `p` (J. Amer. Math. Soc. 29
(2016); the conformal case of their local rigidity). `local_boundary_rigidity` is a theorem of that
shape for the shell `r₀ ≤ |x| ≤ R` of `ℝ³`, on a curved background `g₁`, and a point `p` of the
outer sphere: if `g₂ = e^{2f} g₁` with `f = 0` outside `B_R`, and the two metrics have the same
lens data on the chords of `S_R` that lie in the closed ball `B̄(p, ε)`, then `f = 0` on the shell
near `p`. It is a formalization of a known theorem, not new mathematics.

## Hypotheses, plainly

* On the metric (global, as in `curvedVectorRigidity`): `g₁` is `C⁴` on `ℝ³`, has the collar bounds
  `CollarMetricBounds` on the shell up to a radius `R' > R`, and the convexity condition
  `3/(2c₀) M R' < 1`; `g₂` has collar bounds; the flow package `ConformalChordFlow` on that shell
  has a `C²` weight, invertible for `τ ≥ 0`. Stefanov, Uhlmann and Vasy need convexity and
  smoothness only near `p`.
* On `f`: `C¹`, and `0` for `‖z‖ ≥ R`.
* On the data: only the chords of `S_R` (unit `g₁`-geodesics of the shell with both ends on
  `S_R`) that lie in `B̄(p, ε)`, for any `ε > 0` (`LocalShellLensData`). Their data are lens data
  (the `g₂`-chord with the same ends, velocities and length), not boundary distances.
* The radius `δ` of the conclusion is given after `f`. No stability is claimed.

## The route

At `r_c = R` and the one point `p`, the per-point step of `curvedVectorRigidity_of_pieces`
(`A5`, `A2`, `V1c`, `V2`, `V4`), with the thin cap also chosen so that its preimage lies in
`B(p, ε)`; then `v5_local` with `B = B̄(p, ε)`, whose data come from
`chordTransform_grad_eq_zero_local`. This gives `∇f = 0` on a neighbourhood of `p` below `S_R`,
and `f = 0` there by integrating along rays to `S_R`, where `f = 0`. No peeling is needed.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc. 29
  (2016), 299-332.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecThinCapGlue3D

open MathlibExt.Analysis.Scattering.VecThinCapAssembly3D
open MathlibExt.Analysis.Scattering.VecLocalLensData3D
open MathlibExt.Analysis.Scattering.VecLocalTransfer3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D

/-- **Conformal rigidity from the lens data near one point of `S_R`**, the statement. -/
def LocalBoundaryRigidityStatement : Prop :=
  ∀ (f : E3 → ℝ) (g₁ g₂ : Form3D) (Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R R' c₀ C M c₀' C' M' : ℝ) (p : E3) (ε : ℝ), SmoothMetric g₁ → ContDiff ℝ 4 g₁ →
    0 < r₀ → r₀ < R → R < R' → 0 < c₀ → 0 < C → 0 ≤ M →
    CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M → 3 / (2 * c₀) * M * R' < 1 →
    CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M' → g₂ = conformalChange f g₁ → ContDiff ℝ 1 f →
    (∀ z, R ≤ ‖z‖ → f z = 0) →
    ∀ Fl : ConformalChordFlow g₁ g₂ (metricDeriv g₁) Dg₂ r₀ R',
      ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => Fl.DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
      (∀ q τ, 0 ≤ τ → IsUnit (Fl.DΦ₂ q τ)) → ‖p‖ = R → 0 < ε →
      LocalShellLensData g₁ g₂ (metricDeriv g₁) Dg₂ r₀ R (closedBall p ε) →
      ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0

/-- A function that is `0` on `S_R` and has zero derivative on a ball about `p ∈ S_R` is `0` on
the shell inside half that ball. -/
theorem eq_zero_near_of_fderiv {f : E3 → ℝ} {r₀ R δ : ℝ} {p : E3} (hr₀ : 0 < r₀)
    (hp : ‖p‖ = R) (hfd : Differentiable ℝ f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hD : ∀ q ∈ ball p δ, ‖q‖ ≤ R → fderiv ℝ f q = 0) :
    ∀ z ∈ ball p (δ / 2) ∩ outerShell3D r₀ R, f z = 0 := by
  rintro z ⟨hzb, hz⟩
  rcases (hz.2 : ‖z‖ ≤ R).lt_or_eq with hzR | hzR
  swap
  · exact hf0 z hzR.ge
  have hz0 : 0 < ‖z‖ := hr₀.trans_le hz.1
  have hzp : ‖z - p‖ < δ / 2 := by rw [← dist_eq_norm]; exact hzb
  set y := (R / ‖z‖) • z with hy
  have hyn : ‖y‖ = R := by
    rw [hy, norm_smul, Real.norm_of_nonneg (div_nonneg (hz0.le.trans hzR.le) hz0.le)]
    field_simp
  have hyz : ‖y - z‖ = R - ‖z‖ := by
    have : y - z = (R / ‖z‖ - 1) • z := by rw [hy, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg]
    · field_simp
    · rw [sub_nonneg, le_div_iff₀ hz0, one_mul]; exact hzR.le
  have hRz : R - ‖z‖ ≤ ‖z - p‖ := by
    have := norm_sub_norm_le p z
    rw [norm_sub_rev] at this
    linarith
  have hyb : y ∈ ball p δ := by
    rw [mem_ball, dist_eq_norm]
    calc ‖y - p‖ ≤ ‖y - z‖ + ‖z - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ := by linarith
  have hzb' : z ∈ ball p δ := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hseg : segment ℝ z y ⊆ ball p δ := (convex_ball p δ).segment_subset hzb' hyb
  have hD' : ∀ q ∈ segment ℝ z y, ‖fderiv ℝ f q‖ ≤ 0 := fun q hq => by
    have hqn := norm_mem_of_mem_segment_radial hz0 hzR.le hq
    rw [hD q (hseg hq) hqn.2, norm_zero]
  have := (convex_segment z y).norm_image_sub_le_of_norm_fderiv_le (fun q _ => hfd q) hD'
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [hf0 _ hyn.ge, zero_mul, zero_sub, norm_neg] at this
  exact norm_le_zero_iff.mp this

/-- **The assembly at one point**, from the statements of the pieces. -/
theorem local_boundary_rigidity_of_pieces (h1 : V1cStatement) (h2 : V2Statement)
    (h4 : V4Statement) (hA2 : A2Statement) (hA4 : A4Statement) (hA5c : A5ChartStatement)
    (hA5g : A5GeodesicStatement) (hNL : NormLBoundStatement) : LocalBoundaryRigidityStatement := by
  intro f g₁ g₂ Dg₂ r₀ R R' c₀ C M c₀' C' M' p εB hsm h4g hr₀ hrR hRR' hc₀ hC hM hb1 hconv hb2
    hg₂ hf hf0 Fl hD hU hp hεB hlens
  have hr : R ∈ Ioc r₀ R := ⟨hrR, le_rfl⟩
  -- the chart and the setting
  obtain ⟨e, g, ρ, cg, Cg, Mg, Kg, hch, hgood⟩ :=
    hA5c g₁ r₀ R' R c₀ C M p hsm hr₀ hr.1 (hr.2.trans hRR'.le) hp hc₀ hC hM hb1 hconv
  have hS : CapSetting g₁ r₀ R' c₀ C M R p e g ρ cg Cg Mg Kg :=
    ⟨hsm, h4g, hr₀, hr.1, hr.2.trans_lt hRR', hc₀, hC, hM, hb1, hconv, hp, hch, hgood⟩
  obtain ⟨φ, ψ, ρ₂, CJ₂, hA2d⟩ :=
    (a2Statement_iff.1 hA2) g (e p) hgood.toSmoothMetric hgood.deriv_eq_zero
  have hψ : SmallInvExp (e p) ψ := by
    obtain ⟨-, -, -, -, -, -, -, -, hψ, -⟩ := hA2d
    exact hψ
  set δ := R - r₀ with hδdef
  have hδ : 0 < δ := sub_pos.2 hr.1
  -- amplitudes and exit times (`V1c`), kernel form (`V2`)
  obtain ⟨σ, ρJ, CJ, exitT, hσ, hρJ, hρJ2, hCJ, hsub, hLC, hexc, hex0, hAB⟩ :=
    h1 g₁ g₂ Dg₂ r₀ R' c₀ C M R ρ cg Cg Mg Kg p e g hS Fl hD hU φ ψ ρ₂ CJ₂ hA2d δ hδ le_rfl
  have hDc := hD.continuousOn
  obtain ⟨J, ρ₁, CJ', hρ₁, hρ₁J, hCJ', hJ, hKF⟩ :=
    h2 hA5g g₁ Fl.DΦ₂ r₀ R' c₀ C M R ρ cg Cg Mg Kg σ ρJ δ ρ₂ CJ₂ p e g φ ψ exitT hS hA2d hσ
      hρJ hρJ2 hsub hδ le_rfl hLC hDc hU hexc.continuousOn
  set c := chartChordMaps e g φ ψ exitT
  have hcb : closedBall (e p) ρ₁ ⊆ e.target := (closedBall_subset_ball hρ₁J).trans hsub
  -- the hybrid estimate (`V4`)
  obtain ⟨η₀, hη₀, hcoer⟩ :=
    h4 a1 hA4 g₁ Fl.DΦ₂ r₀ R' c₀ C M R ρ cg Cg Mg Kg δ ρJ CJ p e g
      (fun χ => normL g₁ Fl.DΦ₂ c e g χ (e p) ρ₁) ψ J ρ₁ CJ' (chartAmp g₁ Fl.DΦ₂ c e) hS hδ
      le_rfl
      (fun χ S hχ => hNL g₁ Fl.DΦ₂ c e g (e p) ρ₁ hcb hch.smooth_symm hgood.toSmoothMetric hsm
        hDc hU hexc hex0 χ S hχ)
      (fun χ h x w hne => metricWeight_ne_zero_of_normL hne) hρ₁ hCJ' hψ hJ hρJ hCJ hAB
      (fun χ S hχ η hη hηρ hcap => hKF χ S η hχ hη hηρ hcap)
  -- a thin cap whose preimage is in the gap and in `B(p, ε)`
  have hρ : 0 < ρ := hgood.ρ_pos
  have hx₁ : e p ∈ e.target := e.map_source hch.mem
  have hcont : ContinuousAt e.symm (e p) :=
    hch.smooth_symm.continuousOn.continuousAt (e.open_target.mem_nhds hx₁)
  have hgp : 0 < min (min (δ / 2) (R' - R)) εB :=
    lt_min (lt_min (by linarith) (by linarith [hr.2])) hεB
  obtain ⟨ε₁, hε₁, hε₁s⟩ := Metric.continuousAt_iff.1 hcont _ hgp
  obtain ⟨ε₂, hε₂, hε₂s⟩ := Metric.isOpen_iff.1 e.open_target _ hx₁
  set ε := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  set η := min (min (η₀ / 2) (ρ / 2)) (ε ^ 2 / (4 * ρ)) with hηdef
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hηη₀ : η < η₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hηρ : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε ^ 2 / (4 * ρ) := min_le_right _ _
  have hgap : ∀ y ∈ lensCap (e p) 1 ρ η,
      (y ∈ e.target ∧ R - δ / 2 ≤ ‖e.symm y‖ ∧ ‖e.symm y‖ < R') ∧
        e.symm y ∈ closedBall p εB := by
    intro y hy
    have hl := lensCap_subset_ball (d := 1) one_pos hgood.norm_x₁ (by linarith) hy
    have h4η : 4 * ρ * η ≤ ε ^ 2 := by
      have := mul_le_mul_of_nonneg_left hηε (by linarith : (0 : ℝ) ≤ 4 * ρ)
      rwa [mul_div_cancel₀ _ (by positivity : (4 * ρ) ≠ 0)] at this
    have hsq : ‖y - e p‖ ^ 2 < ε ^ 2 := by nlinarith
    have hd : dist y (e p) < ε := by
      rw [dist_eq_norm]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hsq
    have hyt : y ∈ e.target := hε₂s (hd.trans_le (min_le_right _ _))
    have hsy := hε₁s (hd.trans_le (min_le_left _ _))
    rw [e.left_inv hch.mem, dist_eq_norm] at hsy
    have hn1 := norm_sub_norm_le p (e.symm y)
    have hn2 := norm_le_norm_add_norm_sub' (e.symm y) p
    rw [norm_sub_rev] at hn1
    have hm1 : ‖e.symm y - p‖ < δ / 2 :=
      hsy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hm2 : ‖e.symm y - p‖ < R' - R :=
      hsy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hm3 : ‖e.symm y - p‖ < εB := hsy.trans_le (min_le_right _ _)
    refine ⟨⟨hyt, by linarith, by linarith⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hm3.le
  -- the per-cap conclusion with local data (`v5_local`)
  have hpcv := v5_local hA5g hS hδ le_rfl hη hηρ (fun y hy => (hgap y hy).1)
    (fun y hy => (hgap y hy).2) (fun T₀ => exists_weightBoundedOnChords Fl T₀) (hcoer η ⟨hη, hηη₀⟩)
  -- the gradient, and its transform on the chords near `p`
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hrep : ∀ x ∈ outerShell3D r₀ R', ∃ w, ∀ u, g₁ x w u = fderiv ℝ f x u :=
    fun x hx => exists_metric_rep hb1 hc₀ hx _
  choose! w hw using hrep
  have hwz := hpcv f w hf hf0 hw fun γ γ' γ'' T hγ h1 h2 _ hB =>
    chordTransform_grad_eq_zero_local hr₀ hrR hRR' hc₀ hC hM hb1 hb2 hconv hg₂ hf hf0 Fl
      isClosed_closedBall hlens hw hγ h1 h2 hB
  -- `∇f = 0` on a ball about `p` below `S_R`, so `f = 0` near `p`
  set U := e.source ∩ e ⁻¹' {x | 0 < capDepth (e p) 1 ρ η x} with hUdef
  have hUo : IsOpen U := by
    refine e.isOpen_inter_preimage (isOpen_lt continuous_const ?_)
    unfold capDepth
    fun_prop
  have hpU : p ∈ U := ⟨hch.mem, capDepth_center_pos hgood.norm_x₁ hη (by linarith)⟩
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.isOpen_iff.1 hUo p hpU
  refine ⟨min δ₁ (R - r₀) / 2, by have := lt_min hδ₁ (sub_pos.2 hrR); linarith,
    eq_zero_near_of_fderiv hr₀ hp hfd hf0 fun q hq hqR => ?_⟩
  have hqU := hδ₁U (ball_subset_ball (min_le_left _ _) hq)
  have hq0 : r₀ ≤ ‖q‖ := by
    have h1 := norm_sub_norm_le p q
    have h2 : dist q p < R - r₀ := (mem_ball.1 hq).trans_le (min_le_right _ _)
    rw [dist_eq_norm, norm_sub_rev] at h2
    linarith
  ext u
  rw [← hw q ⟨hq0, hqR.trans hRR'.le⟩ u, hwz q hqU hqR]
  simp

/-- **Conformal rigidity from the lens data near one point of `S_R`.** -/
theorem local_boundary_rigidity : LocalBoundaryRigidityStatement :=
  local_boundary_rigidity_of_pieces VecThinCapAmp3D.v1c ChordV2Proof3D.v2
    VecThinCapCoercivity3D.v4 ThinCapA2Proof3D.a2 ThinCapDifferenceKernel3D.a4
    ThinCapChart3D.a5_chart ThinCapChart3D.a5_geodesic VecThinCapWire3D.normL_bound

end MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D
