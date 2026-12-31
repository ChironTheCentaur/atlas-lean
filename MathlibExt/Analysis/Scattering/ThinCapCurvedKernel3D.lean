/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# The thin-cap form is the two-sheet kernel form (`BR-13`, piece `A3`)

`a3 : A2Statement → A3Statement`. Given the inverse exponential map `ψ` and the Jacobian of `A2`,
on a cap small enough to fit in a ball of radius `ρ₁` about the touching point `x₁`, the cap form
of a `GoodMetric` with the launch weight `metricWeight g χ` is

`∫ e^{2 D(z)/h} F(z) ∫ 2 · sheetKer χ (z, ψ(z, y)) J(z, y) F(y) dy dz`,

with `J(z, y) = expJac(z, ψ(z, y))⁻¹`, for every `h` below an `h₀` that depends on `χ, S, d, η` and
not on `F`.

## Route

* `chordIntegral` is the integral over a true chord of the shell `ρ/2 ≤ |x| ≤ 2ρ` for every launch
  the weight sees (`exists_chord_of_small_slope`, for `h < h₀`);
* such chords do not return to the support of `F` (`noReturnChords_of_bounds`, from the convexity
  at `4ρ` of `GoodMetric` and the choice of `ρ₁`);
* `inner_capForm_eq_kernel` writes the inner integral as the forward and the backward curved
  kernel, and `kernel_fwd`, `kernel_bwd` identify both with `sheetKer`: `metricWeight` divides by
  the metric length that the launch weight multiplies by, and `χ` is even;
* the set integrals over `exp_z(B_{3ρ₁})` are whole integrals, since `ψ(z, y)` is in `B_{3ρ₁}`
  for `y` in the cap (`SmallInvExp` at `ε = 1` and `ρ₁ ≤ 1/4`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D

/-! ## The curved kernels of `metricWeight` -/

section Kernel

variable {g : Form3D} {χ : ℝ → ℝ} {x₁ : E3} {d h c₀ : ℝ}

lemma gaussCut_neg (hχ : ∀ l, χ (-l) = χ l) (l : ℝ) : gaussCut χ (-l) = gaussCut χ l := by
  simp [gaussCut, hχ]

lemma unit_mem_sphere {V : E3} (hV : V ≠ 0) : ‖V‖⁻¹ • V ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hV

lemma neg_unit_mem_sphere {V : E3} (hV : V ≠ 0) : -(‖V‖⁻¹ • V) ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_smul_inv_norm hV

lemma sqrt_metric_ne_zero (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w) (z : E3)
    {u : E3} (hu : ‖u‖ = 1) : √(g z u u) ≠ 0 := by
  have := hlow z u
  rw [hu, one_pow, mul_one] at this
  exact (Real.sqrt_pos.2 (hc₀.trans_le this)).ne'

lemma capSlope_eq (z V : E3) :
    inner ℝ (z + d • x₁) (‖V‖⁻¹ • V) / √h = slope x₁ d h z V := by
  unfold ThinCapDefs3D.slope
  rw [real_inner_smul_right, div_mul_eq_div_div, inv_mul_eq_div]

/-- The forward launch weight of `metricWeight` is the Gaussian cut-off of the slope. -/
lemma launchWeight_fwd (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w) (z : E3) {V : E3}
    (hV : V ≠ 0) (s : ℝ) :
    launchWeight g (fwdWeight (metricWeight g χ x₁ d h)) (z, ‖V‖⁻¹ • V, s) =
      gaussCut χ (slope x₁ d h z V) := by
  have hu : ‖‖V‖⁻¹ • V‖ = 1 := norm_smul_inv_norm hV
  have hne := sqrt_metric_ne_zero hc₀ hlow z hu
  simp only [launchWeight, fwdWeight, hu, inv_one, one_smul, dirOf, unit_mem_sphere hV, ↓reduceDIte,
    metricWeight, capWeight]
  rw [mul_div_cancel₀ _ hne, capSlope_eq]

/-- The backward launch weight of `metricWeight` is the same, for an even cut-off. -/
lemma launchWeight_bwd (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hχ : ∀ l, χ (-l) = χ l) (z : E3) {V : E3} (hV : V ≠ 0) (s : ℝ) :
    launchWeight g (bwdWeight (metricWeight g χ x₁ d h)) (z, ‖V‖⁻¹ • V, s) =
      gaussCut χ (slope x₁ d h z V) := by
  have hu : ‖‖V‖⁻¹ • V‖ = 1 := norm_smul_inv_norm hV
  have hne := sqrt_metric_ne_zero hc₀ hlow z hu
  have hneg : g z (-(‖V‖⁻¹ • V)) (-(‖V‖⁻¹ • V)) = g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V) := by simp
  simp only [launchWeight, bwdWeight, hu, inv_one, one_smul, dirOf,
    neg_unit_mem_sphere hV, ↓reduceDIte, metricWeight, capWeight]
  rw [hneg, mul_div_cancel₀ _ hne, inner_neg_right, neg_div, gaussCut_neg hχ, capSlope_eq]

/-- **The forward curved kernel of `metricWeight` is `sheetKer`**, with amplitude `expJac⁻¹`. -/
theorem kernel_fwd (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (z y : E3) :
    curvedKernel g φ (launchWeight g (fwdWeight (metricWeight g χ x₁ d h))) ψ (z, y) =
      sheetKer χ x₁ d h z (ψ (z, y)) (expJac g φ (z, ψ (z, y)))⁻¹ := by
  simp only [curvedKernel, sheetKer]
  generalize expJac g φ (z, ψ (z, y)) = j
  generalize ψ (z, y) = V
  rcases eq_or_ne V 0 with rfl | hV
  · simp
  rw [launchWeight_fwd hc₀ hlow z hV, div_eq_mul_inv, mul_inv, mul_assoc]

/-- **The backward curved kernel of `metricWeight` is `sheetKer`** as well. -/
theorem kernel_bwd (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hχ : ∀ l, χ (-l) = χ l) (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (z y : E3) :
    curvedKernel g φ (launchWeight g (bwdWeight (metricWeight g χ x₁ d h))) ψ (z, y) =
      sheetKer χ x₁ d h z (ψ (z, y)) (expJac g φ (z, ψ (z, y)))⁻¹ := by
  simp only [curvedKernel, sheetKer]
  generalize expJac g φ (z, ψ (z, y)) = j
  generalize ψ (z, y) = V
  rcases eq_or_ne V 0 with rfl | hV
  · simp
  rw [launchWeight_bwd hc₀ hlow hχ z hV, div_eq_mul_inv, mul_inv, mul_assoc]

/-- `metricWeight` is bounded by `1 / √c₀`. -/
lemma abs_metricWeight_le (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (h0 : ∀ l, 0 ≤ χ l) (h1 : ∀ l, χ l ≤ 1) (z : E3) (w : Dir) :
    |metricWeight g χ x₁ d h z w| ≤ (√c₀)⁻¹ := by
  have hw : ‖(w : E3)‖ = 1 := by simp
  have hg := hlow z w
  rw [hw, one_pow, mul_one] at hg
  have hs : √c₀ ≤ √(g z w w) := Real.sqrt_le_sqrt hg
  have hs0 : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  rw [metricWeight, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (hs0.trans_le hs)]
  calc |capWeight χ x₁ d h z w| ≤ 1 := abs_gaussCut_le h0 h1 _
    _ ≤ (√c₀)⁻¹ * √(g z w w) := by rw [inv_mul_eq_div, le_div_iff₀ hs0, one_mul]; exact hs

lemma measurable_metricWeight (hχ : Continuous χ) (z : E3) :
    Measurable (metricWeight g χ x₁ d h z) := by
  have hi : Continuous fun w : Dir => inner ℝ (z + d • x₁) (w : E3) :=
    continuous_const.inner continuous_subtype_val
  have h1 : Continuous fun w : Dir => capWeight χ x₁ d h z w := by
    unfold capWeight gaussCut
    exact (Real.continuous_exp.comp ((hi.div_const _).pow 2).neg).mul (hχ.comp (hi.div_const _))
  have h2 : Continuous fun w : Dir => √(g z w w) :=
    Real.continuous_sqrt.comp
      ((g z).continuous₂.comp (continuous_subtype_val.prodMk continuous_subtype_val))
  exact h1.measurable.div h2.measurable

end Kernel

/-! ## Small pieces -/

lemma ampBounds_mono {x₁ : E3} {ρ ρ' CJ a : ℝ} {J : E3 × E3 → ℝ} (hJ : AmpBounds x₁ ρ CJ a J)
    (h : ρ' ≤ ρ) : AmpBounds x₁ ρ' CJ a J where
  smooth p h1 h2 := hJ.smooth p (ball_subset_ball h h1) (ball_subset_ball h h2)
  sub_le p h1 h2 := hJ.sub_le p (ball_subset_ball h h1) (ball_subset_ball h h2)
  deriv_le p h1 h2 := hJ.deriv_le p (ball_subset_ball h h1) (ball_subset_ball h h2)

/-- With `SmallInvExp` at `ε = 1` on `B(x₁, ρe)` and `ρs ≤ min ρe (1/4)`, `ψ(z, y)` lies in
`B(0, 3ρs)` for `z, y ∈ B(x₁, ρs)`. -/
lemma norm_psi_lt {x₁ : E3} {ψ : E3 × E3 → E3} {ρe ρs : ℝ}
    (hψ : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρe → p.2 ∈ ball x₁ ρe →
      ‖ψ p - (p.2 - p.1)‖ ≤ 1 * ‖p.2 - p.1‖ ^ 2)
    (he : ρs ≤ ρe) (hq : ρs ≤ 1 / 4) {z y : E3} (hz : z ∈ ball x₁ ρs) (hy : y ∈ ball x₁ ρs) :
    ψ (z, y) ∈ ball (0 : E3) (3 * ρs) := by
  have h := hψ (z, y) (ball_subset_ball he hz) (ball_subset_ball he hy)
  simp only [one_mul] at h
  rw [mem_ball_zero_iff]
  have ht : ‖y - z‖ < 2 * ρs := by
    rw [← dist_eq_norm]
    have := dist_triangle y x₁ z
    rw [mem_ball] at hz hy
    rw [dist_comm] at hz
    linarith
  have ht0 := norm_nonneg (y - z)
  have h3 : ‖ψ (z, y)‖ ≤ ‖ψ (z, y) - (y - z)‖ + ‖y - z‖ := by
    have := norm_add_le (ψ (z, y) - (y - z)) (y - z)
    rwa [sub_add_cancel] at this
  have hs0 : 0 < ρs := by linarith
  nlinarith

/-! ## `A3` -/

/-- **`A3` from `A2`.** -/
theorem a3 (h2 : A2Statement) : A3Statement := by
  intro g ρ x₁ c₀ C M K hG
  have hc₀ := hG.c₀_pos
  have hC := hG.C_pos
  have hM := hG.M_nonneg
  have hK0 := hG.K_nonneg
  have hρ := hG.ρ_pos
  have hlow := hG.lower
  obtain ⟨Cs, Ss, P, δ, T, φ, ψ, ρA, CJ, hF, hρA, hCJ, hψ, hamp, hPz, hPy⟩ :=
    h2 g x₁ hG.toSmoothMetric hG.deriv_eq_zero
  obtain ⟨ρe, hρe, hψe⟩ := hψ 1 one_pos
  have hψ1 : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρe → p.2 ∈ ball x₁ ρe →
      ‖ψ p - (p.2 - p.1)‖ ≤ 1 * ‖p.2 - p.1‖ ^ 2 := fun p h1 h2 => (hψe p h1 h2).2.1
  -- convexity at the radii used
  have hconv4 := hG.convex
  have hconv2 : 3 / (2 * c₀) * M * (2 * (2 * ρ)) < 1 := by
    have : 2 * (2 * ρ) = 4 * ρ := by ring
    rwa [this]
  have hconv1 : 3 / (2 * c₀) * M * (2 * ρ) < 1 := by
    have : 0 ≤ 3 / (2 * c₀) * M := by positivity
    nlinarith
  set κ₂ := convexConst c₀ C M (2 * (2 * ρ)) with hκ₂
  have hκ₂0 : 0 < κ₂ := div_pos (by linarith) hC
  have hsC : 0 < √C := Real.sqrt_pos.2 hC
  have hsc : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have hsκ : 0 < √κ₂ := Real.sqrt_pos.2 hκ₂0
  -- the radius
  set ρs := min (min (ρA / 3) ρe)
    (min (1 / 4) (min (2 * c₀ ^ 2 * √κ₂ / (9 * (M + 1) * √C)) (√c₀ * ρ / (3 * √C + √c₀))))
    with hρs
  have hρs0 : 0 < ρs := by
    simp only [hρs, lt_min_iff]
    refine ⟨⟨by positivity, hρe⟩, by norm_num, by positivity, by positivity⟩
  have hρsA : ρs ≤ ρA / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hρse : ρs ≤ ρe := (min_le_left _ _).trans (min_le_right _ _)
  have hρsq : ρs ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρss : ρs ≤ 2 * c₀ ^ 2 * √κ₂ / (9 * (M + 1) * √C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρsm : ρs ≤ √c₀ * ρ / (3 * √C + √c₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : 9 * M * ρs * √C ≤ 2 * c₀ ^ 2 * √κ₂ := by
    rw [le_div_iff₀ (by positivity)] at hρss
    nlinarith [mul_pos hρs0 hsC]
  have hmargin : 3 * ρs * √C ≤ √c₀ * (2 * ρ - ‖x₁‖ - ρs) := by
    rw [hG.norm_x₁]
    rw [le_div_iff₀ (by positivity)] at hρsm
    nlinarith
  have hball : ∀ {u : E3}, u ∈ ball x₁ ρs → u ∈ ball x₁ ρA :=
    fun hu => ball_subset_ball (by linarith) hu
  refine ⟨ψ, fun p => (expJac g φ (p.1, ψ p))⁻¹, ρs, CJ, hρs0, hCJ, hψ,
    ampBounds_mono hamp (by linarith), ?_⟩
  intro χ S d η hχ hd hd1 hη hη2 hcap
  set κ := convexConst c₀ C M ((1 + d) * (2 * ρ)) with hκ
  have hconvd : 3 / (2 * c₀) * M * ((1 + d) * (2 * ρ)) < 1 := by
    have : 0 ≤ 3 / (2 * c₀) * M := by positivity
    nlinarith
  have hκ0 : 0 < κ := div_pos (by linarith) hC
  set Q := 2 * κ * (ρ / 2 * (ρ - ρ / 2 - η)) with hQ
  have hQ0 : 0 < Q := by
    have : 0 < ρ - ρ / 2 - η := by linarith
    positivity
  have hS := hχ.pos
  refine ⟨c₀ * Q / S ^ 2, by positivity, fun h hh F hFc => ?_⟩
  obtain ⟨hFm, ⟨m, hFb⟩, hFs⟩ := hFc
  have hh0 := hh.1
  have hFs' : ∀ y ∉ ball x₁ ρs, F y = 0 := fun y hy => hFs y fun h' => hy (hcap h')
  rw [capForm]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hF0 : F z = 0
  · simp [hF0]
  beta_reduce
  have hzL : z ∈ lensCap x₁ d ρ η := by_contra fun hc => hF0 (hFs z hc)
  have hzb : z ∈ ball x₁ ρs := hcap hzL
  -- every launch the weight sees is on a chord of the shell
  have hchord : ∀ ω : sphere (0 : E3) 1, metricWeight g χ x₁ d h z ω ≠ 0 →
      ∃ I, IsChordIntegral g (metricDeriv g) (ρ / 2) (2 * ρ) F z (launch g z ω) I := by
    intro ω hω
    have hωn : ‖(ω : E3)‖ = 1 := by simp
    have hgω : c₀ ≤ g z ω ω := by have := hlow z ω; rwa [hωn, one_pow, mul_one] at this
    set a := inner ℝ (z + d • x₁) (ω : E3) with ha
    have hl : |a / √h| < S := by
      by_contra hc
      apply hω
      simp only [metricWeight, capWeight, gaussCut]
      rw [hχ.zero _ (not_lt.1 hc), mul_zero, zero_div]
    have hl2 : (a / √h) ^ 2 < S ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hl (abs_nonneg _) two_ne_zero
    rw [div_pow, Real.sq_sqrt hh0.le, div_lt_iff₀ hh0] at hl2
    have hSh : S ^ 2 * h < c₀ * Q := by
      have := mul_lt_mul_of_pos_left hh.2 (by positivity : 0 < S ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hin : inner ℝ (z + d • x₁) (launch g z ω) ^ 2 = a ^ 2 / g z ω ω := by
      rw [launch, real_inner_smul_right, mul_pow, inv_pow, Real.sq_sqrt (by linarith), ← ha,
        inv_mul_eq_div]
    refine exists_chord_of_small_slope (by positivity) hc₀ hC hM hK0 hd.le hG.norm_x₁
      (by linarith) (by linarith) hconvd hG.bounds hG.lipschitz hzL (by linarith [hzL.1])
      (launch_unit hc₀ (hlow z) hωn) ?_ F
    rw [hin]
    calc a ^ 2 / g z ω ω ≤ a ^ 2 / c₀ := div_le_div_of_nonneg_left (sq_nonneg _) hc₀ hgω
      _ < Q := by rw [div_lt_iff₀ hc₀]; linarith
  have hNR : NoReturnChords g (ρ / 2) (2 * ρ) (metricWeight g χ x₁ d h) F z (3 * ρs) :=
    noReturnChords_of_bounds hc₀ hC hM hG.bounds hconv2 hFs' hzb le_rfl hsmall hmargin hchord
  have hP3 : ∀ w ∈ ball (0 : E3) (3 * ρs), (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
      ψ (z, expMap g φ (z, w)) = w :=
    fun w hw => hPz z (hball hzb) w (ball_subset_ball (by linarith) hw)
  have key := inner_capForm_eq_kernel hF (by positivity) hP3 (by linarith) hc₀ hC hM hK0 hconv1
    hG.bounds hG.lipschitz (subset_univ _) (Wh := metricWeight g χ x₁ d h)
    (measurable_metricWeight hχ.smooth.continuous z)
    (abs_metricWeight_le hc₀ hlow (fun l => (hχ.mem l).1) (fun l => (hχ.mem l).2)) hFm hFb hNR
  have kf := kernel_fwd (x₁ := x₁) (d := d) (h := h) (χ := χ) hc₀ hlow φ ψ z
  have kb := kernel_bwd (x₁ := x₁) (d := d) (h := h) hc₀ hlow hχ.even φ ψ z
  simp only [kf, kb] at key
  have hout : ∀ y ∉ (fun w => expMap g φ (z, w)) '' ball (0 : E3) (3 * ρs),
      sheetKer χ x₁ d h z (ψ (z, y)) (expJac g φ (z, ψ (z, y)))⁻¹ * F y = 0 := by
    intro y hy
    by_cases hFy : F y = 0
    · simp [hFy]
    exfalso
    have hyb : y ∈ ball x₁ ρs := by_contra fun hc => hFy (hFs' y hc)
    exact hy ⟨ψ (z, y), norm_psi_lt hψ1 hρse hρsq hzb hyb, (hPy z (hball hzb) y (hball hyb)).2⟩
  rw [key, setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← two_mul,
    ← integral_const_mul]
  simp only [mul_assoc]

end MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D
