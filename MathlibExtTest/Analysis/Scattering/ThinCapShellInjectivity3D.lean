/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D`

* Axiom guards for every theorem of the module.
* `G`, the metric `(1 + x₀² / 50) |dx|²`: it meets every hypothesis on the metric in the pieces
  (`smoothMetric_G`, `bounds_G`, `goodMetric_G`, `capChart_G`), and it is not flat (`not_flat_G`).
* `shell_injective_G`: the joined theorem for this metric, with the open pieces as hypotheses.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D

open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D (LensCapCoercivity)
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapChart3D
open MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D.a6_of_a4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a6_of_a4

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D.a7_of_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a7_of_pieces

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D.shell_injective_of_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_injective_of_pieces

/-! ## Controls -/

/-! ### A metric that is not flat -/

set_option maxSynthPendingDepth 3

/-- The coordinate vectors. -/
noncomputable abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The first coordinate. -/
noncomputable abbrev px : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The Euclidean form. -/
noncomputable abbrev B₀ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

/-- The metric `(1 + x₀² / 50) |dx|²`. -/
noncomputable def G (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := (1 + x 0 ^ 2 / 50) • B₀

theorem G_apply (x a b : E3) : G x a b = (1 + x 0 ^ 2 / 50) * inner ℝ a b := rfl

theorem hasFDerivAt_G (x : E3) :
    HasFDerivAt G (((x 0 / 25) • px).smulRight B₀) x := by
  have h1 : HasFDerivAt (fun x : E3 => 1 + x 0 ^ 2 / 50) ((x 0 / 25) • px) x := by
    have h := (((px.hasFDerivAt (x := x)).pow 2).mul_const (1 / 50 : ℝ)).const_add 1
    convert h using 1
    · ext y; simp [div_eq_mul_inv]
    · ext y; simp; ring
  exact h1.smul_const B₀

theorem metricDeriv_G (x a b u : E3) :
    metricDeriv G x a b u = x 0 / 25 * (u 0 * inner ℝ a b) := by
  rw [metricDeriv_apply, (hasFDerivAt_G x).fderiv]
  exact mul_assoc (x 0 / 25) (u 0) (inner ℝ a b)

theorem smoothMetric_G : SmoothMetric G where
  smooth := by
    have h : ContDiff ℝ 3 fun x : E3 => 1 + x 0 ^ 2 / 50 :=
      contDiff_const.add ((px.contDiff.pow 2).div_const _)
    exact h.smul contDiff_const
  symm x u w := by rw [G_apply, G_apply, real_inner_comm]
  coercive x := ⟨1, one_pos, fun u => by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (x 0), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖u‖)]⟩

theorem abs_px_le (x : E3) : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0

theorem bounds_G (r₀ : ℝ) : CollarMetricBounds G (metricDeriv G) r₀ 2 1 2 (2 / 25) where
  symm x _ u w := smoothMetric_G.symm x u w
  cont := smoothMetric_G.smooth.continuous.continuousOn
  deriv x _ a b := (hasFDerivAt_metric_apply
    (hasFDerivAt_G x).differentiableAt a b).hasFDerivWithinAt
  lower x _ w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖w‖)]
  upper x hx w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    have h1 : x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_px_le x).trans hx.2) 2
    nlinarith [sq_nonneg ‖w‖]
  deriv_bd x hx u v w := by
    rw [metricDeriv_G, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have h1 := (abs_px_le x).trans hx.2
    have h2 := abs_px_le w
    have h3 := abs_real_inner_le_norm u v
    calc _ ≤ 2 / 25 * (‖w‖ * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring

theorem lipschitz_G (R : ℝ) : DerivLipschitz (metricDeriv G) R (1 / 25) := by
  intro x _ y _ a b d
  rw [metricDeriv_G, metricDeriv_G, ← sub_mul, ← sub_div, abs_mul, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 25)]
  have h1 : |y 0 - x 0| ≤ ‖y - x‖ := abs_px_le (y - x)
  have h2 := abs_px_le d
  have h3 := abs_real_inner_le_norm a b
  calc _ ≤ ‖y - x‖ / 25 * (‖d‖ * (‖a‖ * ‖b‖)) := by gcongr
    _ = _ := by ring

theorem fderiv_G_ee : fderiv ℝ G (ee 2) = 0 := by
  have h : (ee 2) 0 = 0 := by simp
  rw [(hasFDerivAt_G _).fderiv, h, zero_div, zero_smul]
  ext; simp

/-- The metric is a `GoodMetric` at `e₂`, so it meets the hypotheses of `A3` and `A6`. -/
theorem goodMetric_G : GoodMetric G 1 (ee 2) 1 2 (2 / 25) (1 / 25) where
  toSmoothMetric := smoothMetric_G
  ρ_pos := one_pos
  norm_x₁ := by simp
  eq_euclid u w := by rw [G_apply]; simp
  deriv_eq_zero := fderiv_G_ee
  c₀_pos := one_pos
  lower x w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖w‖)]
  C_pos := two_pos
  M_nonneg := by norm_num
  K_nonneg := by norm_num
  bounds := by rw [mul_one]; exact bounds_G _
  lipschitz := lipschitz_G _
  convex := by norm_num

/-- The identity is a `CapChart` for it at `e₂`, so the conclusion of `A5ChartStatement` can hold
for a metric that is not flat. -/
theorem capChart_G : CapChart G 1 (ee 2) (OpenPartialHomeomorph.refl E3) G 1 where
  mem := mem_univ _
  smooth := contDiff_id.contDiffOn
  smooth_symm := contDiff_id.contDiffOn
  isometry y _ a b := by
    have h : fderiv ℝ (OpenPartialHomeomorph.refl E3).symm y = ContinuousLinearMap.id ℝ E3 :=
      fderiv_id
    rw [h]; rfl
  inside _ _ hx := hx

theorem G_eq_iff_deriv {ψ : E3 → E3} {y : E3} (hE : DifferentiableAt ℝ (fderiv ℝ ψ) y)
    (h : ∀ᶠ z in 𝓝 y, ∀ a b, G z a b = inner ℝ (fderiv ℝ ψ z a) (fderiv ℝ ψ z b)) (c a b : E3) :
    y 0 / 25 * (c 0 * inner ℝ a b) =
      inner ℝ (fderiv ℝ ψ y a) (fderiv ℝ (fderiv ℝ ψ) y c b) +
        inner ℝ (fderiv ℝ (fderiv ℝ ψ) y c a) (fderiv ℝ ψ y b) := by
  have h1 : ∀ a, HasFDerivAt (fun z => fderiv ℝ ψ z a) ((fderiv ℝ (fderiv ℝ ψ) y).flip a) y :=
    fun a => by simpa using hE.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  have h2 := (h1 a).inner ℝ (h1 b)
  have h3 := hasFDerivAt_metric_apply (hasFDerivAt_G y).differentiableAt a b
  have h4 := (h2.congr_of_eventuallyEq (h.mono fun z hz => hz a b)).unique h3
  have h5 := congrArg (fun L : E3 →L[ℝ] ℝ => L c) h4
  simp only [metricDeriv_G] at h5
  rw [← h5]
  simp

/-- **The metric is not flat**: near `e₂` it is not the pull-back of the Euclidean metric by a `C³`
map. At `e₂` the first derivatives of `G` vanish, so the second derivatives of such a map would, and
the second derivatives of `G` would satisfy the vanishing of the curvature. They do not. -/
theorem not_flat_G : ¬ ∃ ψ : E3 → E3, ContDiffAt ℝ 3 ψ (ee 2) ∧
    ∀ᶠ y in 𝓝 (ee 2), ∀ a b, G y a b = inner ℝ (fderiv ℝ ψ y a) (fderiv ℝ ψ y b) := by
  rintro ⟨ψ, hψ, hG⟩
  set x : E3 := ee 2
  have hx0 : x 0 = 0 := by simp [x]
  set E := fderiv ℝ ψ
  set F := fderiv ℝ E
  have hE : ContDiffAt ℝ 2 E x := hψ.fderiv_right (by norm_num)
  have hF : ContDiffAt ℝ 1 F x := hE.fderiv_right (by norm_num)
  have hFd : DifferentiableAt ℝ F x := hF.differentiableAt (by simp)
  have hEd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ E y :=
    (hE.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hsym : ∀ᶠ y in 𝓝 x, ∀ a b, F y a b = F y b a :=
    (hψ.eventually (by simp)).mono fun y hy a b =>
      (hy.isSymmSndFDerivAt (by simp; norm_num)) a b
  have id1 : ∀ᶠ y in 𝓝 x, ∀ c a b : E3, y 0 / 25 * (c 0 * inner ℝ a b) =
      inner ℝ (E y a) (F y c b) + inner ℝ (F y c a) (E y b) := by
    filter_upwards [hEd, hG.eventually_nhds] with y h1 h2 c a b
    exact G_eq_iff_deriv h1 h2 c a b
  -- the second derivatives of `ψ` vanish at `x`
  have h0 : ∀ c a b, inner ℝ (F x c a) (E x b) = 0 := by
    have hs := hsym.self_of_nhds
    have h1 : ∀ c a b, inner ℝ (F x c b) (E x a) + inner ℝ (F x c a) (E x b) = 0 := fun c a b => by
      have h := id1.self_of_nhds c a b
      rw [hx0, zero_div, zero_mul, real_inner_comm] at h
      exact h.symm
    intro c a b
    have e1 := h1 c a b
    have e2 := h1 a b c
    have e3 := h1 b c a
    rw [hs a c] at e2
    rw [hs b a, hs b c] at e3
    linarith
  have hsurj : Function.Surjective (E x) := by
    have hinj : Function.Injective (E x : E3 →ₗ[ℝ] E3) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have h := hG.self_of_nhds a a
      have ha' : E x a = 0 := ha
      rw [G_apply, hx0, show fderiv ℝ ψ x a = 0 from ha', inner_zero_left] at h
      simpa using h
    exact LinearMap.surjective_of_injective hinj
  have hF0 : ∀ c a, F x c a = 0 := fun c a => by
    obtain ⟨b, hb⟩ := hsurj (F x c a)
    have h := h0 c a b
    rwa [hb, inner_self_eq_zero] at h
  -- the derivative of `id1` at `x`
  set T := fderiv ℝ F x
  have hTF : ∀ c a, HasFDerivAt (fun y => F y c a) ((T.flip c).flip a) x := fun c a => by
    have h1 : HasFDerivAt (fun y => F y c) (T.flip c) x := by
      simpa using hFd.hasFDerivAt.clm_apply (hasFDerivAt_const c x)
    simpa using h1.clm_apply (hasFDerivAt_const a x)
  have hTE : ∀ a, HasFDerivAt (fun y => E y a) ((F x).flip a) x := fun a => by
    simpa using hEd.self_of_nhds.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have id2 : ∀ d c a b : E3, d 0 / 25 * (c 0 * inner ℝ a b) =
      inner ℝ (T d c b) (E x a) + inner ℝ (T d c a) (E x b) := fun d c a b => by
    have h1 := ((hTE a).inner ℝ (hTF c b)).add ((hTF c a).inner ℝ (hTE b))
    have h2 : HasFDerivAt (fun y : E3 => y 0 / 25 * (c 0 * inner ℝ a b))
        ((c 0 * inner ℝ a b / 25) • px) x := by
      convert (px.hasFDerivAt (x := x)).const_mul (c 0 * inner ℝ a b / 25) using 1
      ext y; simp; ring
    have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L d)
      ((h1.congr_of_eventuallyEq (id1.mono fun y hy => hy c a b)).unique h2)
    simp [hF0] at h3
    rw [real_inner_comm (E x a)]
    linarith
  have s1 : ∀ d c a, T d c a = T d a c := fun d c a => by
    have h := ((hTF c a).congr_of_eventuallyEq (hsym.mono fun y hy => hy a c)).unique (hTF a c)
    exact congrArg (fun L : E3 →L[ℝ] E3 => L d) h
  have s2 : ∀ d c a, T d c a = T c d a := fun d c a => by
    rw [(hE.isSymmSndFDerivAt (by simp)) d c]
  have k1 := id2 (ee 0) (ee 0) (ee 1) (ee 1)
  have k2 := id2 (ee 1) (ee 1) (ee 0) (ee 0)
  have k3 := id2 (ee 0) (ee 1) (ee 0) (ee 1)
  rw [s2 (ee 0) (ee 1) (ee 1), s1 (ee 1) (ee 0) (ee 1), s1 (ee 0) (ee 1) (ee 0)] at k3
  simp at k1 k2 k3
  linarith

/-! ### The theorem at this metric -/

/-- The conclusion of `shell_injective_of_pieces` for a metric that is not flat and not radial, on
the shell `1/2 ≤ |x| ≤ 2`: its hypotheses on the metric can be met. -/
theorem shell_injective_G (h4 : A4Statement)
    (h7 : A5ChartStatement → A5GeodesicStatement → A6Statement → A7Statement)
    {f : E3 → ℝ} (hf : ContinuousOn f (outerShell3D (1 / 2) 2))
    (h0 : ShellXRayVanishes G (metricDeriv G) (1 / 2) 2 f) :
    ∀ z ∈ outerShell3D (1 / 2) 2, f z = 0 :=
  a7_of_pieces h4 h7 G (1 / 2) 2 1 2 (2 / 25) smoothMetric_G (by norm_num) (by norm_num)
    one_pos two_pos (by norm_num) (bounds_G _) (by norm_num) f hf h0

/-- `A6` at this metric: from `A4` alone, coercivity on every thin lens at `e₂`. -/
theorem coercivity_G (h4 : A4Statement) : ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀,
    LensCapCoercivity G (metricDeriv G) (1 / 2) (2 * 1) (ee 2) 1 1 η :=
  a6_of_a4 h4 G 1 (ee 2) 1 2 (2 / 25) (1 / 25) 1 goodMetric_G one_pos le_rfl

/-- `A5` at this metric: a cap chart to a `GoodMetric` at every point of the shell off the inner
sphere. -/
theorem chart_G {p : E3} (h₁ : 1 / 2 < ‖p‖) (h₂ : ‖p‖ ≤ 2) :
    ∃ (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (ρ c₀ C M K : ℝ),
      CapChart G ‖p‖ p e g ρ ∧ GoodMetric g ρ (e p) c₀ C M K :=
  a5_chart G (1 / 2) 2 ‖p‖ 1 2 (2 / 25) p smoothMetric_G (by norm_num) h₁ h₂ rfl one_pos two_pos
    (by norm_num) (bounds_G _) (by norm_num)

/-- At `e₀` the chart is not the identity: there the first derivatives of `G` do not vanish. -/
theorem metricDeriv_G_ne_zero : metricDeriv G (ee 0) (ee 0) (ee 0) (ee 0) ≠ 0 := by
  rw [metricDeriv_G]
  simp

/-- The shell is not empty. -/
theorem ee_mem_shell : ee 2 ∈ outerShell3D (1 / 2) 2 := by
  constructor <;> simp; norm_num

/-! ### Axiom guards for the example -/

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D.bounds_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bounds_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D.goodMetric_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms goodMetric_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D.capChart_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capChart_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D.not_flat_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_flat_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D.shell_injective_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_injective_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D.coercivity_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coercivity_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D.chart_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chart_G

end MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D
