/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D
public import MathlibExt.Analysis.Scattering.VecThinCapWire3D
public import MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
public import MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D

/-!
# Witnesses for curved conformal outer-shell rigidity (`BR-13c-WITNESS`)

The curved capstone (`BR-13c-WIRE`) waits on `V2`. This file holds what does not: the facts that
make its hypotheses checkable for a `C⁴` factor, the two curved backgrounds of #1624, and the
instances, each run from the assembly's `CurvedVectorRigidityStatement` (#1632) as a hypothesis.

* `abs_apply_le_of_bounds`: on the shell, `|g x u v| ≤ C ‖u‖ ‖v‖` (Cauchy–Schwarz from the
  diagonal bounds).
* `metricDeriv_conformalChange`: the derivative of `e^{2f} g₁`.
* `collarMetricBounds_conformalChange`: `e^{2f} g₁` has the collar bounds, with its own
  `metricDeriv`, once `f` and `df` are bounded.
* `rigidity_C4_of_statement`: `CurvedVectorRigidityStatement` in the `C⁴` form, with the second
  metric's bounds, the chord flow, its `C²` weight and the weight's invertibility all derived.
  The only extra hypothesis is a global lower bound on `g₁`, which the flow package asks for.
* `G = (1 + x₀²/50) |dx|²` and `H = |dx|² + (x₀²/50) dx₁²` (#1624): smooth, with the collar
  bounds and the convexity condition up to `R' = 2`; neither is flat near `e₂`, and `H` is not a
  multiple of the Euclidean metric off `x₀ = 0`.
* `sameShellLensData_zero`: for `f = 0` the data hypothesis holds on any background.
* `bump_not_sameShellLensData_G` and `_H`: given the statement, the bump of #1636 changes the lens
  data of `G` and of `H` on the unit sphere.

The `_of_v2` forms plug in every proved piece through #1654's `curvedVectorRigidity_of_v2`;
`rigidity_C4`, `bump_lens_ne_G` and `bump_lens_ne_H` use #1654's proved `curvedVectorRigidity` and
are unconditional.

The rigidity assumes the explicit sphere-convexity bound `3 M R' / (2 c₀) < 1` on `g₁` (`hconv`), a
smallness of `∇g₁` relative to `g₁` on the collar that makes the spheres strictly `g₁`-convex. It is
much stronger than a strictly convex foliation. It also assumes a `C⁴` background with a global
lower bound (`hlow`), and lens data only on chords that stay in the shell.

## References

No mathematical novelty is claimed. This is the three-dimensional case, with the foliation by
spheres and under the bound `hconv`, of Stefanov–Uhlmann–Vasy's lens rigidity in a conformal class
under a strictly convex foliation, which rests on the Uhlmann–Vasy local transform. Uniqueness of a
conformal factor from boundary data goes back to Mukhometov and to Croke (for simple metrics, with
all chords). The metrics `G` and `H` and the bump are this repository's examples (#1624, #1636).

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc. 29
  (2016), 299–332.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83–120.
* R. G. Mukhometov, *On a problem of reconstructing Riemannian metrics*, Siberian Math. J. 22
  (1981), 420–433.
* C. B. Croke, *Rigidity and the distance between boundary points*, J. Differential Geom. 33
  (1991), 445–464.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
open MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapAssembly3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D (V2Statement)
open MathlibExt.Analysis.Scattering.VecThinCapWire3D
  (curvedVectorRigidity_of_v2 curvedVectorRigidity)
open MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
  (bumpF contDiff_bumpF bumpF_ne_zero_on_shell bumpC bumpF_center)
open MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D
  (exists_bounds_of_vanish bumpF_eq_zero_of_le)

noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedConformalWitness3D

/-! ## The bounds of a conformal change -/

section Bounds

set_option maxSynthPendingDepth 3

variable {f : E3 → ℝ} {g g₁ : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ R c₀ C M : ℝ}

/-- **Cauchy–Schwarz on the shell**: the diagonal bounds of the collar bound the whole form. -/
theorem abs_apply_le_of_bounds (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hc₀ : 0 ≤ c₀)
    {x : E3} (hx : x ∈ outerShell3D r₀ R) (u v : E3) : |g x u v| ≤ C * ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set a := ‖u‖⁻¹ • u
  set b := ‖v‖⁻¹ • v
  have ha : ‖a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
  have hb : ‖b‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hua : u = ‖u‖ • a := by rw [smul_inv_smul₀ hnu.ne']
  have hvb : v = ‖v‖ • b := by rw [smul_inv_smul₀ hnv.ne']
  have hsc : g x u v = ‖u‖ * ‖v‖ * g x a b := by
    conv_lhs => rw [hua, hvb]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hxb : x ∈ closedBall (0 : E3) R := shell_subset_ball hx
  have hs : g x b a = g x a b := hg.symm x hxb b a
  have hp : g x (a + b) (a + b) = g x a a + 2 * g x a b + g x b b := by
    simp only [map_add, add_apply, hs]; ring
  have hm : g x (a - b) (a - b) = g x a a - 2 * g x a b + g x b b := by
    simp only [map_sub, sub_apply, hs]; ring
  have hpn : ‖a + b‖ ^ 2 ≤ 4 := by
    have := norm_add_le a b
    rw [ha, hb] at this
    nlinarith [norm_nonneg (a + b)]
  have hmn : ‖a - b‖ ^ 2 ≤ 4 := by
    have := norm_sub_le a b
    rw [ha, hb] at this
    nlinarith [norm_nonneg (a - b)]
  have hl : ∀ w, 0 ≤ g x w w := fun w =>
    (mul_nonneg hc₀ (sq_nonneg _)).trans (hg.lower x hx w)
  have hC : 0 ≤ C := by
    have h := (hl a).trans (hg.upper x hx a)
    rwa [ha, one_pow, mul_one] at h
  have h1 := hg.upper x hx (a + b)
  have h2 := hg.upper x hx (a - b)
  have h3 := hl (a + b)
  have h4 := hl (a - b)
  have hab : |g x a b| ≤ C := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hpn hC, mul_le_mul_of_nonneg_left hmn hC]
  rw [hsc, abs_mul, abs_of_pos (mul_pos hnu hnv)]
  calc ‖u‖ * ‖v‖ * |g x a b| ≤ ‖u‖ * ‖v‖ * C := by gcongr
    _ = C * ‖u‖ * ‖v‖ := by ring

/-- The conformal change of a differentiable metric by a differentiable factor is differentiable. -/
theorem differentiableAt_conformalChange {x : E3} (hg : DifferentiableAt ℝ g₁ x)
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (conformalChange f g₁) x := by
  unfold conformalChange
  exact ((hf.const_mul 2).exp).smul hg

/-- **The derivative of `e^{2f} g₁`.** -/
theorem metricDeriv_conformalChange {x : E3} (hg : DifferentiableAt ℝ g₁ x)
    (hf : DifferentiableAt ℝ f x) (a b : E3) :
    metricDeriv (conformalChange f g₁) x a b =
      Real.exp (2 * f x) • metricDeriv g₁ x a b +
        (2 * Real.exp (2 * f x) * g₁ x a b) • fderiv ℝ f x := by
  have h1 := hasFDerivAt_metric_apply (differentiableAt_conformalChange hg hf) a b
  have h2 := ((hf.hasFDerivAt.const_mul 2).exp).mul (hasFDerivAt_metric_apply hg a b)
  have e : (fun y => conformalChange f g₁ y a b) = fun y => Real.exp (2 * f y) * g₁ y a b :=
    funext fun y => conformalChange_apply f g₁ y a b
  rw [e] at h1
  rw [h1.unique h2]
  ext w
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The collar bounds of `e^{2f} g₁`**, with its own `metricDeriv`, from bounds on `f` and on its
derivative. -/
theorem collarMetricBounds_conformalChange
    (hg₁ : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R c₀ C M) (hgd : Differentiable ℝ g₁)
    (hf : ContDiff ℝ 1 f) {B₀ B₁ : ℝ} (hB₀ : ∀ x, |f x| ≤ B₀)
    (hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁) (hc₀ : 0 ≤ c₀) :
    CollarMetricBounds (conformalChange f g₁) (metricDeriv (conformalChange f g₁)) r₀ R
      (Real.exp (-2 * B₀) * c₀) (Real.exp (2 * B₀) * C)
      (Real.exp (2 * B₀) * (M + 2 * C * B₁)) := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hlo : ∀ x, Real.exp (-2 * B₀) ≤ Real.exp (2 * f x) := fun x =>
    Real.exp_le_exp.2 (by linarith [neg_abs_le (f x), hB₀ x])
  have hup : ∀ x, Real.exp (2 * f x) ≤ Real.exp (2 * B₀) := fun x =>
    Real.exp_le_exp.2 (by linarith [le_abs_self (f x), hB₀ x])
  have hl : ∀ x ∈ outerShell3D r₀ R, ∀ w, 0 ≤ g₁ x w w := fun x hx w =>
    (mul_nonneg hc₀ (sq_nonneg _)).trans (hg₁.lower x hx w)
  refine ⟨fun x hx u w => ?_, ?_, fun x _ a b => ?_, fun x hx w => ?_, fun x hx w => ?_,
    fun x hx u v w => ?_⟩
  · rw [conformalChange_apply, conformalChange_apply, hg₁.symm x hx u w]
  · exact ((continuous_const.mul hf.continuous).rexp.continuousOn).smul hg₁.cont
  · exact (hasFDerivAt_metric_apply
      (differentiableAt_conformalChange (hgd x) (hfd x)) a b).hasFDerivWithinAt
  · rw [conformalChange_apply]
    have := hg₁.lower x hx w
    calc Real.exp (-2 * B₀) * c₀ * ‖w‖ ^ 2 = Real.exp (-2 * B₀) * (c₀ * ‖w‖ ^ 2) := by ring
      _ ≤ Real.exp (2 * f x) * g₁ x w w :=
          mul_le_mul (hlo x) this (mul_nonneg hc₀ (sq_nonneg _)) (Real.exp_pos _).le
  · rw [conformalChange_apply]
    have := hg₁.upper x hx w
    calc Real.exp (2 * f x) * g₁ x w w ≤ Real.exp (2 * B₀) * (C * ‖w‖ ^ 2) :=
          mul_le_mul (hup x) this (hl x hx w) (Real.exp_pos _).le
      _ = _ := by ring
  · rw [metricDeriv_conformalChange (hgd x) (hfd x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hD := hg₁.deriv_bd x hx u v w
    have hguv := abs_apply_le_of_bounds hg₁ hc₀ hx u v
    have hfw : |fderiv ℝ f x w| ≤ B₁ * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hB₁ x) (norm_nonneg _))
    have hE := hup x
    have hEp := Real.exp_pos (2 * f x)
    have hB1 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ x)
    have hC : 0 ≤ C := by
      by_contra hC
      push Not at hC
      have h := (abs_nonneg _).trans (abs_apply_le_of_bounds hg₁ hc₀ hx (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1))
      simp at h
      linarith
    have hn : 0 ≤ ‖u‖ * ‖v‖ * ‖w‖ := by positivity
    calc |Real.exp (2 * f x) * metricDeriv g₁ x u v w +
          2 * Real.exp (2 * f x) * g₁ x u v * fderiv ℝ f x w|
        ≤ |Real.exp (2 * f x) * metricDeriv g₁ x u v w| +
            |2 * Real.exp (2 * f x) * g₁ x u v * fderiv ℝ f x w| := abs_add_le _ _
      _ = Real.exp (2 * f x) * |metricDeriv g₁ x u v w| +
            2 * Real.exp (2 * f x) * |g₁ x u v| * |fderiv ℝ f x w| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hEp]
      _ ≤ Real.exp (2 * B₀) * (M * ‖u‖ * ‖v‖ * ‖w‖) +
            2 * Real.exp (2 * B₀) * (C * ‖u‖ * ‖v‖) * (B₁ * ‖w‖) := by
          gcongr
      _ = Real.exp (2 * B₀) * (M + 2 * C * B₁) * ‖u‖ * ‖v‖ * ‖w‖ := by ring

end Bounds

/-! ## The statement in the `C⁴` form -/

section Reduction

variable {f : E3 → ℝ} {g₁ : Form3D} {r₀ R R' c₀ C M : ℝ}

/-- **`CurvedVectorRigidityStatement` for a `C⁴` factor.** Everything the statement asks of the
second metric and of its chord flow is derived: the collar bounds of `e^{2f} g₁` (with its own
`metricDeriv`), the flow package of #1602, the `C²` weight of #1623 and its invertibility (#1631).
The extra hypothesis `hlow`, a lower bound of `g₁` on all of `E3`, is the one the flow package
takes. -/
theorem rigidity_C4_of_statement (h : CurvedVectorRigidityStatement) (hsm : SmoothMetric g₁)
    (h4g : ContDiff ℝ 4 g₁) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w) (hr₀ : 0 < r₀)
    (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hb1 : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hf : ContDiff ℝ 4 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨B₀, B₁, hB₀, hB₁⟩ := exists_bounds_of_vanish hf1 hf0
  have hb2 := collarMetricBounds_conformalChange hb1
    (h4g.differentiable (by norm_num)) hf1 hB₀ hB₁ hc₀.le
  have hc₀' : 0 < Real.exp (-2 * B₀) * c₀ := mul_pos (Real.exp_pos _) hc₀
  have hE : ConformalC2Extension f g₁ c₀ := ⟨h4g.of_le (by norm_num), hlow, hf.of_le (by norm_num)⟩
  have hR' : 0 < R' := by linarith
  exact h f g₁ (conformalChange f g₁) (metricDeriv (conformalChange f g₁)) r₀ R R' c₀ C M _ _ _
    hsm h4g hr₀ hrR hRR' hc₀ hC hM hb1 hconv hb2 rfl hf1 hf0
    (conformalChordFlowOfMetric hR' hc₀ hc₀' hb1 hb2 hE)
    (chord_DΦ₂_contDiff_two hR' hc₀ hc₀' hb1 hb2 hE h4g hf).1
    (fun q _ hτ => isUnit_chord_DΦ₂ hR' hc₀ hc₀' hb1 hb2 hE q hτ) hdata

/-- `e^{2·0} g₁ = g₁`. -/
theorem conformalChange_zero (g₁ : Form3D) : conformalChange (fun _ : E3 => (0 : ℝ)) g₁ = g₁ := by
  funext x
  simp [conformalChange]

/-- **The data hypothesis is satisfiable**: for `f = 0`, on any background, every chord is its own
partner. -/
theorem sameShellLensData_zero (g₁ : Form3D) (r₀ R : ℝ) :
    SameShellLensData g₁ (conformalChange (fun _ : E3 => (0 : ℝ)) g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange (fun _ : E3 => (0 : ℝ)) g₁)) r₀ R := by
  rw [conformalChange_zero]
  intro γ γ' γ'' T hγ _ _
  exact ⟨γ, γ', γ'', hγ, rfl, rfl, rfl, rfl⟩

end Reduction

/-! ## Two curved backgrounds (#1624) -/

section Metrics

set_option maxSynthPendingDepth 3

/-- The coordinate vectors. -/
noncomputable abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The first coordinate. -/
noncomputable abbrev px : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The Euclidean form. -/
noncomputable abbrev B₀ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

theorem abs_coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

/-- The metric `|dx|² + (x₀² / 50) Q`, for a fixed form `Q`. -/
noncomputable def quadMetric (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  B₀ + (x 0 ^ 2 / 50) • Q

theorem quadMetric_apply (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) (x a b : E3) :
    quadMetric Q x a b = ⟪a, b⟫_ℝ + x 0 ^ 2 / 50 * Q a b := rfl

theorem contDiff_quadMetric (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadMetric Q) := by
  have h : ContDiff ℝ n fun x : E3 => x 0 ^ 2 / 50 := (px.contDiff.pow 2).div_const _
  exact contDiff_const.add (h.smul contDiff_const)

theorem hasFDerivAt_quadMetric (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) (x : E3) :
    HasFDerivAt (quadMetric Q) (((x 0 / 25) • px).smulRight Q) x := by
  have h1 : HasFDerivAt (fun x : E3 => x 0 ^ 2 / 50) ((x 0 / 25) • px) x := by
    have h := ((px.hasFDerivAt (x := x)).pow 2).mul_const (1 / 50 : ℝ)
    convert h using 1
    · ext y; simp [div_eq_mul_inv]
    · ext y; simp; ring
  exact (h1.smul_const Q).const_add B₀

theorem metricDeriv_quadMetric (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) (x a b u : E3) :
    metricDeriv (quadMetric Q) x a b u = x 0 / 25 * (u 0 * Q a b) := by
  rw [metricDeriv_apply, (hasFDerivAt_quadMetric Q x).fderiv]
  exact mul_assoc (x 0 / 25) (u 0) (Q a b)

theorem quadMetric_eq_iff_deriv (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) {ψ : E3 → E3} {y : E3}
    (hE : DifferentiableAt ℝ (fderiv ℝ ψ) y)
    (h : ∀ᶠ z in 𝓝 y, ∀ a b,
      quadMetric Q z a b = ⟪fderiv ℝ ψ z a, fderiv ℝ ψ z b⟫_ℝ) (c a b : E3) :
    y 0 / 25 * (c 0 * Q a b) =
      ⟪fderiv ℝ ψ y a, fderiv ℝ (fderiv ℝ ψ) y c b⟫_ℝ +
        ⟪fderiv ℝ (fderiv ℝ ψ) y c a, fderiv ℝ ψ y b⟫_ℝ := by
  have h1 : ∀ a, HasFDerivAt (fun z => fderiv ℝ ψ z a) ((fderiv ℝ (fderiv ℝ ψ) y).flip a) y :=
    fun a => by simpa using hE.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  have h2 := (h1 a).inner ℝ (h1 b)
  have h3 := hasFDerivAt_metric_apply (hasFDerivAt_quadMetric Q y).differentiableAt a b
  have h4 := (h2.congr_of_eventuallyEq (h.mono fun z hz => hz a b)).unique h3
  have h5 := congrArg (fun L : E3 →L[ℝ] ℝ => L c) h4
  simp only [metricDeriv_quadMetric] at h5
  rw [← h5]
  simp

/-- **A metric `|dx|² + (x₀² / 50) Q` with `Q(e₁, e₁) = 1` is not flat** near `e₂` (#1624): it is
not the pull-back of the Euclidean metric by a `C³` map. -/
theorem not_flat_quadMetric (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hQ : Q (ee 1) (ee 1) = 1) :
    ¬ ∃ ψ : E3 → E3, ContDiffAt ℝ 3 ψ (ee 2) ∧
    ∀ᶠ y in 𝓝 (ee 2), ∀ a b,
      quadMetric Q y a b = ⟪fderiv ℝ ψ y a, fderiv ℝ ψ y b⟫_ℝ := by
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
  have id1 : ∀ᶠ y in 𝓝 x, ∀ c a b : E3, y 0 / 25 * (c 0 * Q a b) =
      ⟪E y a, F y c b⟫_ℝ + ⟪F y c a, E y b⟫_ℝ := by
    filter_upwards [hEd, hG.eventually_nhds] with y h1 h2 c a b
    exact quadMetric_eq_iff_deriv Q h1 h2 c a b
  have h0 : ∀ c a b, ⟪F x c a, E x b⟫_ℝ = 0 := by
    have hs := hsym.self_of_nhds
    have h1 : ∀ c a b, ⟪F x c b, E x a⟫_ℝ + ⟪F x c a, E x b⟫_ℝ = 0 := fun c a b => by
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
      rw [quadMetric_apply, hx0, show fderiv ℝ ψ x a = 0 from ha', inner_zero_left] at h
      simpa using h
    exact LinearMap.surjective_of_injective hinj
  have hF0 : ∀ c a, F x c a = 0 := fun c a => by
    obtain ⟨b, hb⟩ := hsurj (F x c a)
    have h := h0 c a b
    rwa [hb, inner_self_eq_zero] at h
  set T := fderiv ℝ F x
  have hTF : ∀ c a, HasFDerivAt (fun y => F y c a) ((T.flip c).flip a) x := fun c a => by
    have h1 : HasFDerivAt (fun y => F y c) (T.flip c) x := by
      simpa using hFd.hasFDerivAt.clm_apply (hasFDerivAt_const c x)
    simpa using h1.clm_apply (hasFDerivAt_const a x)
  have hTE : ∀ a, HasFDerivAt (fun y => E y a) ((F x).flip a) x := fun a => by
    simpa using hEd.self_of_nhds.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have id2 : ∀ d c a b : E3, d 0 / 25 * (c 0 * Q a b) =
      ⟪T d c b, E x a⟫_ℝ + ⟪T d c a, E x b⟫_ℝ := fun d c a b => by
    have h1 := ((hTE a).inner ℝ (hTF c b)).add ((hTF c a).inner ℝ (hTE b))
    have h2 : HasFDerivAt (fun y : E3 => y 0 / 25 * (c 0 * Q a b))
        ((c 0 * Q a b / 25) • px) x := by
      convert (px.hasFDerivAt (x := x)).const_mul (c 0 * Q a b / 25) using 1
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
  simp [hQ] at k1 k2 k3
  linarith

/-! ### `G = (1 + x₀²/50) |dx|²` -/

/-- The metric `(1 + x₀² / 50) |dx|²`, conformal to the Euclidean one but not flat. -/
noncomputable def G (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := (1 + x 0 ^ 2 / 50) • B₀

theorem G_apply (x a b : E3) : G x a b = (1 + x 0 ^ 2 / 50) * ⟪a, b⟫_ℝ := rfl

theorem G_eq_quadMetric : G = quadMetric B₀ := by
  funext x; exact (add_smul 1 (x 0 ^ 2 / 50) B₀).trans (by rw [one_smul, quadMetric])

theorem contDiff_G {n : WithTop ℕ∞} : ContDiff ℝ n G := by
  rw [G_eq_quadMetric]; exact contDiff_quadMetric B₀

theorem lower_G (x w : E3) : 1 * ‖w‖ ^ 2 ≤ G x w w := by
  rw [G_apply, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖w‖)]

theorem smoothMetric_G : SmoothMetric G where
  smooth := contDiff_G
  symm x u w := by rw [G_apply, G_apply, real_inner_comm]
  coercive x := ⟨1, one_pos, fun u => by
    have := lower_G x u; rw [sq, ← mul_assoc] at this; exact this⟩

theorem metricDeriv_G (x a b u : E3) :
    metricDeriv G x a b u = x 0 / 25 * (u 0 * ⟪a, b⟫_ℝ) := by
  rw [G_eq_quadMetric, metricDeriv_quadMetric]; rfl

theorem bounds_G (r₀ : ℝ) : CollarMetricBounds G (metricDeriv G) r₀ 2 1 2 (2 / 25) where
  symm x _ u w := smoothMetric_G.symm x u w
  cont := (contDiff_G (n := 0)).continuous.continuousOn
  deriv x _ a b := (hasFDerivAt_metric_apply
    ((contDiff_G (n := 1)).differentiable one_ne_zero x) a b).hasFDerivWithinAt
  lower x _ w := lower_G x w
  upper x hx w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    have h1 : x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le x 0).trans hx.2) 2
    nlinarith [sq_nonneg ‖w‖]
  deriv_bd x hx u v w := by
    rw [metricDeriv_G, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have h1 := (abs_coord_le x 0).trans hx.2
    have h2 := abs_coord_le w 0
    have h3 := abs_real_inner_le_norm u v
    calc _ ≤ 2 / 25 * (‖w‖ * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring

/-- The convexity condition up to `R' = 2`: `3/(2·1) · (2/25) · 2 = 6/25 < 1`. -/
theorem convex_G : 3 / (2 * (1 : ℝ)) * (2 / 25) * 2 < 1 := by norm_num

/-- **`G` is not flat** near `e₂`. -/
theorem not_flat_G : ¬ ∃ ψ : E3 → E3, ContDiffAt ℝ 3 ψ (ee 2) ∧
    ∀ᶠ y in 𝓝 (ee 2), ∀ a b, G y a b = ⟪fderiv ℝ ψ y a, fderiv ℝ ψ y b⟫_ℝ := by
  rw [G_eq_quadMetric]
  exact not_flat_quadMetric B₀ (show ⟪ee 1, ee 1⟫_ℝ = (1 : ℝ) by simp)

/-! ### `H = |dx|² + (x₀²/50) dx₁²` -/

/-- The form `(a, b) ↦ a₁ b₁`. -/
noncomputable def Q₁ : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)

theorem Q₁_apply (a b : E3) : Q₁ a b = a 1 * b 1 := rfl

/-- The metric `dx₀² + (1 + x₀² / 50) dx₁² + dx₂²`, anisotropic. -/
noncomputable def H : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := quadMetric Q₁

theorem H_apply (x a b : E3) : H x a b = ⟪a, b⟫_ℝ + x 0 ^ 2 / 50 * (a 1 * b 1) := rfl

theorem contDiff_H {n : WithTop ℕ∞} : ContDiff ℝ n H := contDiff_quadMetric Q₁

theorem lower_H (x w : E3) : 1 * ‖w‖ ^ 2 ≤ H x w w := by
  rw [H_apply, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (w 1))]

theorem smoothMetric_H : SmoothMetric H where
  smooth := contDiff_H
  symm x u w := by rw [H_apply, H_apply, real_inner_comm, mul_comm (u 1)]
  coercive x := ⟨1, one_pos, fun u => by
    have := lower_H x u; rw [sq, ← mul_assoc] at this; exact this⟩

theorem bounds_H (r₀ : ℝ) : CollarMetricBounds H (metricDeriv H) r₀ 2 1 2 (2 / 25) where
  symm x _ u w := smoothMetric_H.symm x u w
  cont := (contDiff_H (n := 0)).continuous.continuousOn
  deriv x _ a b := (hasFDerivAt_metric_apply
    (hasFDerivAt_quadMetric Q₁ x).differentiableAt a b).hasFDerivWithinAt
  lower x _ w := lower_H x w
  upper x hx w := by
    rw [H_apply, real_inner_self_eq_norm_sq]
    have h1 : x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le x 0).trans hx.2) 2
    have h2 : w 1 ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le w 1) 2
    have h3 : x 0 ^ 2 * w 1 ^ 2 ≤ 2 ^ 2 * ‖w‖ ^ 2 := by gcongr
    nlinarith [sq_nonneg ‖w‖]
  deriv_bd x hx u v w := by
    rw [show metricDeriv H x u v w = x 0 / 25 * (w 0 * (u 1 * v 1)) from
      metricDeriv_quadMetric Q₁ x u v w, abs_mul, abs_mul, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have h1 := (abs_coord_le x 0).trans hx.2
    have h2 := abs_coord_le w 0
    have h3 := abs_coord_le u 1
    have h4 := abs_coord_le v 1
    calc _ ≤ 2 / 25 * (‖w‖ * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring

/-- **`H` is not a multiple of the Euclidean metric** at any point off the plane `x₀ = 0`. This is
about these coordinates: that no change of coordinates makes `H` conformal to the Euclidean metric
is not claimed. -/
theorem not_multiple_H {x : E3} (hx : x 0 ≠ 0) :
    ¬ ∃ c : ℝ, ∀ a b, H x a b = c * ⟪a, b⟫_ℝ := by
  rintro ⟨c, hc⟩
  have h1 := hc (ee 1) (ee 1)
  have h2 := hc (ee 2) (ee 2)
  have i1 : ⟪ee 1, ee 1⟫_ℝ = (1 : ℝ) := by simp
  have i2 : ⟪ee 2, ee 2⟫_ℝ = (1 : ℝ) := by simp
  have c1 : (ee 1 : E3) 1 = 1 := by simp
  have c2 : (ee 2 : E3) 1 = 0 := by simp
  rw [H_apply, i1, c1] at h1
  rw [H_apply, i2, c2] at h2
  have : x 0 ^ 2 = 0 := by nlinarith
  exact hx (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- `H` is not flat near `e₂`. -/
theorem not_flat_H : ¬ ∃ ψ : E3 → E3, ContDiffAt ℝ 3 ψ (ee 2) ∧
    ∀ᶠ y in 𝓝 (ee 2), ∀ a b, H y a b = ⟪fderiv ℝ ψ y a, fderiv ℝ ψ y b⟫_ℝ :=
  not_flat_quadMetric Q₁ (by simp [Q₁_apply])

end Metrics

/-! ## The instances -/

section Instances

/-- The bump changes any background with a positive diagonal: at its centre `e^{2f} g₁ ≠ g₁`. -/
theorem conformalChange_bumpF_ne {g₁ : Form3D} (hpos : 0 < g₁ bumpC (ee 0) (ee 0)) :
    conformalChange bumpF g₁ ≠ g₁ := fun h => by
  have e := congrArg (fun g : Form3D => g bumpC (ee 0) (ee 0)) h
  simp only [conformalChange_apply, bumpF_center] at e
  have : Real.exp (2 * 1) = 1 := by
    have := mul_right_cancel₀ hpos.ne' (e.trans (one_mul _).symm)
    exact this
  rw [Real.exp_eq_one_iff] at this
  norm_num at this

/-- **`f = 0` on `G`**: every hypothesis of `rigidity_C4_of_statement` holds on the shell
`1/2 ≤ ‖z‖ ≤ 1` with `R' = 2`, and the statement is #1654's proved `curvedVectorRigidity`. -/
theorem zero_G :
    ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : ℝ)) z = 0 :=
  rigidity_C4_of_statement curvedVectorRigidity smoothMetric_G contDiff_G lower_G (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) < 2) one_pos two_pos (by norm_num) (bounds_G _) convex_G contDiff_const
    (fun _ _ => rfl) (sameShellLensData_zero G _ _)

/-- **The bump on `G`.** Given the statement, `e^{2f} G` for #1636's bump `f` (smooth, zero
outside the unit ball, `1` at a point of the shell) does not have the lens data of `G` on the unit
sphere. -/
theorem bump_not_sameShellLensData_G (h : CurvedVectorRigidityStatement) :
    ¬ SameShellLensData G (conformalChange bumpF G) (metricDeriv G)
      (metricDeriv (conformalChange bumpF G)) (1 / 2) 1 := fun hd => by
  obtain ⟨x, hx, hne⟩ := bumpF_ne_zero_on_shell
  exact hne (rigidity_C4_of_statement h smoothMetric_G contDiff_G lower_G (by norm_num)
    (by norm_num) (by norm_num : (1 : ℝ) < 2) one_pos two_pos (by norm_num) (bounds_G _) convex_G
    contDiff_bumpF (fun z hz => bumpF_eq_zero_of_le hz) hd x hx)

/-- **The bump on the anisotropic `H`**, as for `G`. -/
theorem bump_not_sameShellLensData_H (h : CurvedVectorRigidityStatement) :
    ¬ SameShellLensData H (conformalChange bumpF H) (metricDeriv H)
      (metricDeriv (conformalChange bumpF H)) (1 / 2) 1 := fun hd => by
  obtain ⟨x, hx, hne⟩ := bumpF_ne_zero_on_shell
  exact hne (rigidity_C4_of_statement h smoothMetric_H contDiff_H lower_H (by norm_num)
    (by norm_num) (by norm_num : (1 : ℝ) < 2) one_pos two_pos (by norm_num) (bounds_H _) convex_G
    contDiff_bumpF (fun z hz => bumpF_eq_zero_of_le hz) hd x hx)

/-! ### From `V2` alone (#1654) -/

/-- `rigidity_C4_of_statement` with every proved piece plugged in (#1654): only `V2` is open. -/
theorem rigidity_C4_of_v2 (h2 : V2Statement) {f : E3 → ℝ} {g₁ : Form3D} {r₀ R R' c₀ C M : ℝ}
    (hsm : SmoothMetric g₁) (h4g : ContDiff ℝ 4 g₁) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hb1 : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hf : ContDiff ℝ 4 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  rigidity_C4_of_statement (curvedVectorRigidity_of_v2 h2) hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1
    hconv hf hf0 hdata

/-- The bump on `G`, from `V2` alone. -/
theorem bump_not_sameShellLensData_G_of_v2 (h2 : V2Statement) :
    ¬ SameShellLensData G (conformalChange bumpF G) (metricDeriv G)
      (metricDeriv (conformalChange bumpF G)) (1 / 2) 1 :=
  bump_not_sameShellLensData_G (curvedVectorRigidity_of_v2 h2)

/-- The bump on `H`, from `V2` alone. -/
theorem bump_not_sameShellLensData_H_of_v2 (h2 : V2Statement) :
    ¬ SameShellLensData H (conformalChange bumpF H) (metricDeriv H)
      (metricDeriv (conformalChange bumpF H)) (1 / 2) 1 :=
  bump_not_sameShellLensData_H (curvedVectorRigidity_of_v2 h2)

/-! ### Unconditional (`V2` proved, #1654) -/

/-- **Curved conformal outer-shell rigidity for a `C⁴` factor**, unconditional: the statement in
the `C⁴` form with #1654's proved `curvedVectorRigidity`. -/
theorem rigidity_C4 {f : E3 → ℝ} {g₁ : Form3D} {r₀ R R' c₀ C M : ℝ}
    (hsm : SmoothMetric g₁) (h4g : ContDiff ℝ 4 g₁) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hb1 : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hf : ContDiff ℝ 4 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  rigidity_C4_of_statement curvedVectorRigidity hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf
    hf0 hdata

/-- **The bump changes the lens data of `G`** on the unit sphere (unconditional). -/
theorem bump_lens_ne_G :
    ¬ SameShellLensData G (conformalChange bumpF G) (metricDeriv G)
      (metricDeriv (conformalChange bumpF G)) (1 / 2) 1 :=
  bump_not_sameShellLensData_G curvedVectorRigidity

/-- **The bump changes the lens data of the anisotropic `H`** on the unit sphere (unconditional). -/
theorem bump_lens_ne_H :
    ¬ SameShellLensData H (conformalChange bumpF H) (metricDeriv H)
      (metricDeriv (conformalChange bumpF H)) (1 / 2) 1 :=
  bump_not_sameShellLensData_H curvedVectorRigidity

end Instances

end MathlibExt.Analysis.Scattering.CurvedConformalWitness3D
