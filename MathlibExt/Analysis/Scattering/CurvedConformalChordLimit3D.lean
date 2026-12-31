/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D

/-!
# Chords of nearby conformal metrics converge (step 2 of the rate-free stability, #1667)

Let `f_n → F` in `C¹` (uniformly, with the derivatives), and suppose the lens data of
`e^{2 f_n} g₁` are `δ_n`-close to those of `g₁` on `S_R`, with `δ_n → 0`. Then
`e^{2F} g₁` has exactly the lens data of `g₁` (`sameShellLensData_of_tendsto`).

## Route

* `norm_sub_gamma_le`: two solutions of the Christoffel equations of two forms, one of them
  coercive, differ by at most `(α ‖b‖ + β) / c`, where `α` bounds the difference of the forms and `β`
  the difference of the Koszul functionals.
* `kz_conformalChange`: the Koszul functional of `e^{2f} g₁` in terms of that of `g₁`, `f` and `Df`.
* `exists_christoffel_close`: on the shell, below a speed bound, the Christoffel acceleration of
  `e^{2 f_n} g₁` is uniformly close to the one of `e^{2F} g₁` once `f_n` is `C¹`-close to `F`.
* Grönwall (`dist_le_of_approx_trajectories_ODE`) against the globally Lipschitz cut-off spray of
  `e^{2F} g₁` (`ConformalChordFlowOfMetric3D`): the `g_n`-chords converge to the flow of the
  cut-off spray, which is a `g_F`-chord with the same data as the `g₁`-chord.

No novelty is claimed: this is continuous dependence of geodesics on the metric.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (geoField)
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
  (abs_koszulForm_le)
open MathlibExt.Analysis.Scattering.CurvedConformalWitness3D
  (abs_apply_le_of_bounds metricDeriv_conformalChange)
open MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D

noncomputable section

set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.CurvedConformalChordLimit3D

/-! ## Comparing Christoffel accelerations -/

section Compare

/-- **Comparison of Christoffel accelerations.** If `a` solves the Christoffel equation of `g` at
`(x, v)` and `b` that of `h`, `g x` is `c`-coercive, the forms differ by at most `α` and the Koszul
functionals by at most `β`, then `c ‖a - b‖ ≤ α ‖b‖ + β`. -/
theorem norm_sub_gamma_le {g h : Form3D} {x v a b : E3} {c α β : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hco : ∀ w, c * ‖w‖ ^ 2 ≤ g x w w)
    (ha : ∀ w, g x a w = -kz g x v w) (hb : ∀ w, h x b w = -kz h x v w)
    (hα : ∀ u w, |g x u w - h x u w| ≤ α * ‖u‖ * ‖w‖)
    (hβ : ∀ w, |kz g x v w - kz h x v w| ≤ β * ‖w‖) :
    c * ‖a - b‖ ≤ α * ‖b‖ + β := by
  set d := a - b
  have key : g x d d = (h x b d - g x b d) + (kz h x v d - kz g x v d) := by
    have e : g x d d = g x a d - g x b d := by
      simp only [d, map_sub, sub_apply]
      ring
    rw [e, ha d]
    have := hb d
    linarith
  have h1 := hco d
  have e1 : h x b d - g x b d ≤ α * ‖b‖ * ‖d‖ := by
    have := hα b d
    rw [abs_sub_comm] at this
    exact (le_abs_self _).trans this
  have e2 : kz h x v d - kz g x v d ≤ β * ‖d‖ := by
    have := hβ d
    rw [abs_sub_comm] at this
    exact (le_abs_self _).trans this
  have h2 : c * ‖d‖ * ‖d‖ ≤ (α * ‖b‖ + β) * ‖d‖ := by nlinarith
  rcases (norm_nonneg d).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · exact le_of_mul_le_mul_right h2 h0

variable {g₁ : Form3D} {f : E3 → ℝ}

/-- **The Koszul functional of `e^{2f} g₁`.** -/
theorem kz_conformalChange {x : E3} (hg : DifferentiableAt ℝ g₁ x)
    (hf : DifferentiableAt ℝ f x) (v w : E3) :
    kz (conformalChange f g₁) x v w = Real.exp (2 * f x) *
      (kz g₁ x v w + 2 * (g₁ x v w * fderiv ℝ f x v) - g₁ x v v * fderiv ℝ f x w) := by
  rw [kz_apply, kz_apply]
  simp only [koszulForm]
  change metricDeriv (conformalChange f g₁) x v w v -
      1 / 2 * metricDeriv (conformalChange f g₁) x v v w =
    Real.exp (2 * f x) * (metricDeriv g₁ x v w v - 1 / 2 * metricDeriv g₁ x v v w +
      2 * (g₁ x v w * fderiv ℝ f x v) - g₁ x v v * fderiv ℝ f x w)
  rw [metricDeriv_conformalChange hg hf, metricDeriv_conformalChange hg hf]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `|e^{2s} - e^{2S}| ≤ 4 e^{2B} |s - S|` when `|s - S| ≤ 1/2` and `S ≤ B`. -/
theorem abs_exp_two_sub_le {s S B : ℝ} (h : |s - S| ≤ 1 / 2) (hS : S ≤ B) :
    |Real.exp (2 * s) - Real.exp (2 * S)| ≤ 4 * Real.exp (2 * B) * |s - S| := by
  have e : Real.exp (2 * s) - Real.exp (2 * S) =
      Real.exp (2 * S) * (Real.exp (2 * (s - S)) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
  have h2 : |2 * (s - S)| ≤ 1 := by
    rw [abs_mul, abs_two]; linarith
  have h3 := Real.abs_exp_sub_one_le h2
  rw [abs_mul, abs_two] at h3
  have h4 : Real.exp (2 * S) ≤ Real.exp (2 * B) := Real.exp_le_exp.2 (by linarith)
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (2 * S) * |Real.exp (2 * (s - S)) - 1|
      ≤ Real.exp (2 * B) * (2 * (2 * |s - S|)) :=
        mul_le_mul h4 h3 (abs_nonneg _) (Real.exp_pos _).le
    _ = 4 * Real.exp (2 * B) * |s - S| := by ring

/-- `|L u| ≤ ‖L‖ ‖u‖` for a linear functional. -/
lemma abs_clm_le (L : E3 →L[ℝ] ℝ) (u : E3) : |L u| ≤ ‖L‖ * ‖u‖ := by
  rw [← Real.norm_eq_abs]; exact L.le_opNorm u

/-- **Christoffel accelerations of two nearby conformal changes.** At a point `x` of the shell and
a velocity `‖v‖ ≤ V`, if `f` and `F` and their derivatives are `η`-close at `x` (and bounded by
`B`), then a solution `a` of the Christoffel equation of `e^{2f} g₁` is within an explicit
multiple of `η` of `gamma (e^{2F} g₁) x v`. -/
theorem christoffel_close {F : E3 → ℝ} {r₀ R c₀ C M B V η : ℝ}
    (hb : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R c₀ C M) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hgd : Differentiable ℝ g₁) (hfd : Differentiable ℝ f) (hFd : Differentiable ℝ F)
    (hco : PointwiseCoercive (conformalChange F g₁)) {x v a : E3}
    (hx : x ∈ outerShell3D r₀ R) (hv : ‖v‖ ≤ V) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (h0 : |f x - F x| ≤ η) (h1 : ‖fderiv ℝ f x - fderiv ℝ F x‖ ≤ η)
    (hfB : |f x| ≤ B) (hFB : |F x| ≤ B) (hDfB : ‖fderiv ℝ f x‖ ≤ B)
    (ha : ∀ w, conformalChange f g₁ x a w = -kz (conformalChange f g₁) x v w) :
    Real.exp (-2 * B) * c₀ * ‖a - gamma (conformalChange F g₁) x v‖ ≤
      η * (4 * Real.exp (2 * B) * C * ‖gamma (conformalChange F g₁) x v‖ +
        (4 * Real.exp (2 * B) * (3 / 2 * M + 3 * C * B) + 3 * Real.exp (2 * B) * C) * V ^ 2) := by
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (abs_apply_le_of_bounds hb hc₀.le hx (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1))
    simp at h
    linarith
  have hB : 0 ≤ B := (abs_nonneg _).trans hfB
  have hV : 0 ≤ V := (norm_nonneg _).trans hv
  have hv2 : ‖v‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  set eB := Real.exp (2 * B)
  have heB : 0 < eB := Real.exp_pos _
  set ef := Real.exp (2 * f x)
  set eF := Real.exp (2 * F x)
  have hef : 0 < ef := Real.exp_pos _
  have heF : eF ≤ eB := Real.exp_le_exp.2 (by linarith [le_abs_self (F x)])
  have hlo : Real.exp (-2 * B) ≤ ef := Real.exp_le_exp.2 (by linarith [neg_abs_le (f x)])
  have hdiff : |ef - eF| ≤ 4 * eB * η :=
    (abs_exp_two_sub_le (h0.trans hη) (le_abs_self _ |>.trans hFB)).trans
      (mul_le_mul_of_nonneg_left h0 (by positivity))
  have hgxy : ∀ u w, |g₁ x u w| ≤ C * ‖u‖ * ‖w‖ := abs_apply_le_of_bounds hb hc₀.le hx
  -- coercivity of `e^{2f} g₁` at `x`
  have hcoer : ∀ w, Real.exp (-2 * B) * c₀ * ‖w‖ ^ 2 ≤ conformalChange f g₁ x w w := by
    intro w
    rw [conformalChange_apply]
    have := hb.lower x hx w
    calc Real.exp (-2 * B) * c₀ * ‖w‖ ^ 2 = Real.exp (-2 * B) * (c₀ * ‖w‖ ^ 2) := by ring
      _ ≤ ef * g₁ x w w := mul_le_mul hlo this (by positivity) hef.le
  -- the forms differ by `α`
  have hα : ∀ u w, |conformalChange f g₁ x u w - conformalChange F g₁ x u w| ≤
      (4 * eB * η * C) * ‖u‖ * ‖w‖ := by
    intro u w
    rw [conformalChange_apply, conformalChange_apply, ← sub_mul, abs_mul]
    calc |ef - eF| * |g₁ x u w| ≤ (4 * eB * η) * (C * ‖u‖ * ‖w‖) :=
          mul_le_mul hdiff (hgxy u w) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- the Koszul functionals differ by `β`
  have hK : ∀ w, |kz g₁ x v w| ≤ 3 / 2 * M * ‖v‖ ^ 2 * ‖w‖ := by
    intro w
    rw [kz_apply]
    exact abs_koszulForm_le (K := outerShell3D r₀ R) (Dg := metricD g₁)
      (fun y hy u v w => hb.deriv_bd y hy u v w) hx v w
  set Lf := fderiv ℝ f x
  set LF := fderiv ℝ F x
  have hP : ∀ (L : E3 →L[ℝ] ℝ) w, |2 * (g₁ x v w * L v) - g₁ x v v * L w| ≤
      3 * C * ‖L‖ * ‖v‖ ^ 2 * ‖w‖ := by
    intro L w
    have a1 := hgxy v w
    have a2 := hgxy v v
    have a3 := abs_clm_le L v
    have a4 := abs_clm_le L w
    calc |2 * (g₁ x v w * L v) - g₁ x v v * L w|
        ≤ 2 * (|g₁ x v w| * |L v|) + |g₁ x v v| * |L w| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ 2 * ((C * ‖v‖ * ‖w‖) * (‖L‖ * ‖v‖)) + (C * ‖v‖ * ‖v‖) * (‖L‖ * ‖w‖) := by
          gcongr
      _ = 3 * C * ‖L‖ * ‖v‖ ^ 2 * ‖w‖ := by ring
  have hβ : ∀ w, |kz (conformalChange f g₁) x v w - kz (conformalChange F g₁) x v w| ≤
      ((4 * eB * η) * (3 / 2 * M + 3 * C * B) * V ^ 2 + eB * (3 * C * η) * V ^ 2) * ‖w‖ := by
    intro w
    rw [kz_conformalChange (hgd x) (hfd x), kz_conformalChange (hgd x) (hFd x)]
    have e : ef * (kz g₁ x v w + 2 * (g₁ x v w * Lf v) - g₁ x v v * Lf w) -
        eF * (kz g₁ x v w + 2 * (g₁ x v w * LF v) - g₁ x v v * LF w) =
        (ef - eF) * (kz g₁ x v w + (2 * (g₁ x v w * Lf v) - g₁ x v v * Lf w)) +
          eF * (2 * (g₁ x v w * (Lf - LF) v) - g₁ x v v * (Lf - LF) w) := by
      simp only [sub_apply]; ring
    rw [e]
    have b1 := hK w
    have b2 := hP Lf w
    have b3 := hP (Lf - LF) w
    have hw := norm_nonneg w
    have hvv := sq_nonneg ‖v‖
    have hLf : ‖Lf‖ ≤ B := hDfB
    have hD : ‖Lf - LF‖ ≤ η := h1
    have heF0 : 0 < eF := Real.exp_pos _
    have q1 : |kz g₁ x v w + (2 * (g₁ x v w * Lf v) - g₁ x v v * Lf w)| ≤
        (3 / 2 * M + 3 * C * B) * V ^ 2 * ‖w‖ := by
      refine (abs_add_le _ _).trans ?_
      have : 3 * C * ‖Lf‖ * ‖v‖ ^ 2 * ‖w‖ ≤ 3 * C * B * V ^ 2 * ‖w‖ := by gcongr
      have : 3 / 2 * M * ‖v‖ ^ 2 * ‖w‖ ≤ 3 / 2 * M * V ^ 2 * ‖w‖ := by gcongr
      nlinarith
    have q2 : |2 * (g₁ x v w * (Lf - LF) v) - g₁ x v v * (Lf - LF) w| ≤
        3 * C * η * V ^ 2 * ‖w‖ := by
      refine b3.trans ?_
      gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos heF0]
    calc |ef - eF| * |kz g₁ x v w + (2 * (g₁ x v w * Lf v) - g₁ x v v * Lf w)| +
          eF * |2 * (g₁ x v w * (Lf - LF) v) - g₁ x v v * (Lf - LF) w|
        ≤ (4 * eB * η) * ((3 / 2 * M + 3 * C * B) * V ^ 2 * ‖w‖) +
          eB * (3 * C * η * V ^ 2 * ‖w‖) := by
          gcongr
      _ = _ := by ring
  have hbF : ∀ w, conformalChange F g₁ x (gamma (conformalChange F g₁) x v) w =
      -kz (conformalChange F g₁) x v w := gamma_spec hco x v
  have key := norm_sub_gamma_le (by positivity) (by positivity)
    hcoer ha hbF hα hβ
  refine key.trans (le_of_eq ?_)
  ring

end Compare

/-! ## Small facts used by the limit -/

section Facts

/-- The Koszul form of `metricDeriv g` is `kz g`. -/
lemma koszulForm_metricDeriv (g : Form3D) (x v w : E3) :
    koszulForm (metricDeriv g) x v w = kz g x v w := (kz_apply g x v w).symm

/-- `gronwallBound 0 K ε` is linear in `ε`. -/
lemma gronwallBound_zero_eq (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- `gronwallBound 0 K 1` is monotone for `K ≥ 0`. -/
lemma gronwallBound_zero_one_mono {K x y : ℝ} (hK : 0 ≤ K) (hxy : x ≤ y) :
    gronwallBound 0 K 1 x ≤ gronwallBound 0 K 1 y := by
  unfold gronwallBound
  split_ifs with h
  · linarith
  · have hK' : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have : Real.exp (K * x) ≤ Real.exp (K * y) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hK)
    have : 0 < 1 / K := by positivity
    nlinarith

lemma gronwallBound_zero_one_nonneg {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    0 ≤ gronwallBound 0 K 1 x := by
  have h := gronwallBound_zero_one_mono hK hx
  have h0 : gronwallBound 0 K 1 0 = 0 := by unfold gronwallBound; split_ifs <;> simp
  linarith

variable {g₁ : Form3D} {c₀ : ℝ}

/-- A unit vector of `e^{2h} g₁` with `|h x| ≤ B` has length at most `1 + 1 / (e^{-2B} c₀)`. -/
lemma norm_le_of_unit {h : E3 → ℝ} {B : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w) {x v : E3} (hh : |h x| ≤ B)
    (hu : conformalChange h g₁ x v v = 1) :
    ‖v‖ ≤ 1 + 1 / (Real.exp (-2 * B) * c₀) := by
  refine norm_le_of_sq_le (mul_pos (Real.exp_pos _) hc₀) ?_
  rw [conformalChange_apply] at hu
  have h1 : Real.exp (-2 * B) ≤ Real.exp (2 * h x) :=
    Real.exp_le_exp.2 (by linarith [neg_abs_le (h x)])
  have h2 := hlow x v
  calc Real.exp (-2 * B) * c₀ * ‖v‖ ^ 2 = Real.exp (-2 * B) * (c₀ * ‖v‖ ^ 2) := by ring
    _ ≤ Real.exp (2 * h x) * g₁ x v v :=
        mul_le_mul h1 h2 (mul_nonneg hc₀.le (sq_nonneg _)) (Real.exp_pos _).le
    _ = 1 := hu

lemma isClosed_outerShell3D (r₀ R : ℝ) : IsClosed (outerShell3D r₀ R) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

end Facts

/-! ## The chords converge: exact lens data in the limit -/

section Limit

variable {g₁ : Form3D} {r₀ R c₀ C M : ℝ}

/-- **Step 2: the limit factor has exactly the lens data of `g₁`.** Let `f_n → F` uniformly
together with the derivatives, with `|f_n|, ‖D f_n‖ ≤ B`, `F` vanishing outside the ball of
radius `R`, and the lens data of `e^{2 f_n} g₁` `δ_n`-close to those of `g₁`, `δ_n → 0`. Then
`e^{2F} g₁` has the same shell lens data as `g₁`. -/
theorem sameShellLensData_of_tendsto (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hg2 : ContDiff ℝ 2 g₁) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hb : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R c₀ C M)
    {f : ℕ → E3 → ℝ} {F : E3 → ℝ} {B : ℝ}
    (hf2 : ∀ n, ContDiff ℝ 2 (f n)) (hF2 : ContDiff ℝ 2 F)
    (hfB : ∀ n x, |f n x| ≤ B) (hDfB : ∀ n x, ‖fderiv ℝ (f n) x‖ ≤ B)
    (hu0 : TendstoUniformly f F atTop)
    (hu1 : TendstoUniformly (fun n => fderiv ℝ (f n)) (fderiv ℝ F) atTop)
    (hF0 : ∀ z, R ≤ ‖z‖ → F z = 0)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, ShellLensDataClose g₁ (conformalChange (f n) g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange (f n) g₁)) r₀ R (δ n)) :
    SameShellLensData g₁ (conformalChange F g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange F g₁)) r₀ R := by
  intro γ γ' γ'' T hγ hA hZ
  have hT := hγ.hτ
  choose η η' η'' b hbT hη h1 h2 h3 h4 using fun n => hclose n γ γ' γ'' T hγ hA hZ
  have hgd : Differentiable ℝ g₁ := hg2.differentiable (by norm_num)
  have hfd : ∀ n, Differentiable ℝ (f n) := fun n => (hf2 n).differentiable (by norm_num)
  have hFd : Differentiable ℝ F := hF2.differentiable (by norm_num)
  -- a bound for `F`
  set B' := B + 1
  have hFB : ∀ x, |F x| ≤ B' := by
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hu0 1 one_pos).exists
    intro x
    have e1 := hn x
    rw [dist_comm, Real.dist_eq] at e1
    have := abs_sub_abs_le_abs_sub (F x) (f n x)
    rw [abs_sub_comm] at e1
    linarith [hfB n x]
  have hfB' : ∀ n x, |f n x| ≤ B' := fun n x => (hfB n x).trans (by linarith)
  have hDfB' : ∀ n x, ‖fderiv ℝ (f n) x‖ ≤ B' := fun n x => (hDfB n x).trans (by linarith)
  have hB' : 0 ≤ B' := (abs_nonneg _).trans (hFB 0)
  -- the speed bound and the cut-off spray of `g_F`
  set cmin := Real.exp (-2 * B') * c₀
  have hcmin : 0 < cmin := mul_pos (Real.exp_pos _) hc₀
  set V := 1 + 1 / cmin
  have hE : ConformalC2Extension F g₁ c₀ := ⟨hg2, hlow, hF2⟩
  have hco := hE.coercive₂ hc₀
  set gF := conformalChange F g₁
  obtain ⟨K, hX⟩ := exists_lipschitz_geoField_cutAccel (R := R) (V := V) hE.contDiff₂ hco
  set X := geoField (cutAccel R V gF)
  set p₀ : E3 × E3 := (γ (-T), γ' (-T))
  set ζ : ℝ → E3 × E3 := fun t => fwdFlow hX p₀ (T + t)
  have hζd : ∀ S, ∀ t ∈ Icc (-T) S, HasDerivWithinAt ζ (X (ζ t)) (Icc (-T) S) t := by
    intro S t ht
    exact hasDerivWithinAt_comp_const_add
      (hasDerivWithinAt_fwdFlow hX p₀ (T + S) (T + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hζ0 : ζ (-T) = p₀ := by
    simp only [ζ, add_neg_cancel]
    exact fwdFlow_zero hX p₀
  -- the bound on `gamma gF` on the compact set
  obtain ⟨Bb, hBb⟩ := (isCompact_closedBall (0 : E3) R |>.prod (isCompact_closedBall (0 : E3) V))
    |>.exists_bound_of_continuousOn
      ((contDiff_gamma hE.contDiff₂ hco).continuous.continuousOn)
  replace hBb : ∀ p ∈ closedBall (0 : E3) R ×ˢ closedBall (0 : E3) V,
      ‖gamma gF p.1 p.2‖ ≤ max Bb 0 := fun p hp => (hBb p hp).trans (le_max_left _ _)
  set Bb' := max Bb 0
  have hBb0 : 0 ≤ Bb' := le_max_right _ _
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (abs_apply_le_of_bounds hb hc₀.le (hγ.in_shell (-T)
      ⟨le_rfl, by linarith⟩) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
    simp at h
    linarith
  set Kst := 4 * Real.exp (2 * B') * C * Bb' +
    (4 * Real.exp (2 * B') * (3 / 2 * M + 3 * C * B') + 3 * Real.exp (2 * B') * C) * V ^ 2
  have hKst : 0 ≤ Kst := by positivity
  set Gt := gronwallBound 0 K 1 (2 * T + 1)
  have hGt : 0 ≤ Gt := gronwallBound_zero_one_nonneg K.2 (by linarith)
  -- Grönwall for one `n`
  have hgron : ∀ n (e : ℝ), 0 ≤ e → e ≤ 1 / 2 → (∀ x, |f n x - F x| ≤ e) →
      (∀ x, ‖fderiv ℝ (f n) x - fderiv ℝ F x‖ ≤ e) → b n ≤ T + 1 →
      ∀ t ∈ Icc (-T) (b n), dist (η n t, η' n t) (ζ t) ≤ e * Kst / cmin * Gt := by
    intro n e he0 he1 hc0 hc1 hbn t ht
    have hη1 : ∀ s ∈ Icc (-T) (b n), HasDerivWithinAt (fun s => (η n s, η' n s))
        (η' n s, η'' n s) (Icc (-T) (b n)) s := fun s hs =>
      ((hη n).hasDeriv_γ s hs).prodMk ((hη n).hasDeriv_γ' s hs)
    have hfb : ∀ s ∈ Ico (-T) (b n),
        dist (η' n s, η'' n s) (X (η n s, η' n s)) ≤ e * Kst / cmin := by
      intro s hs
      have hs' : s ∈ Icc (-T) (b n) := Ico_subset_Icc_self hs
      have hx := (hη n).in_shell s hs'
      have hxR : ‖η n s‖ ≤ R := hx.2
      have hv : ‖η' n s‖ ≤ V := norm_le_of_unit hc₀ hlow (hfB' n _) ((hη n).unit s hs')
      have hspec : ∀ w, conformalChange (f n) g₁ (η n s) (η'' n s) w =
          -kz (conformalChange (f n) g₁) (η n s) (η' n s) w := by
        intro w
        have := (hη n).ode s hs' w
        rw [koszulForm_metricDeriv] at this
        linarith
      have hcl := christoffel_close hb hc₀ hM hgd (hfd n) hFd hco hx hv he0 he1 (hc0 _) (hc1 _)
        (hfB' n _) (hFB _) (hDfB' n _) hspec
      have hgb : ‖gamma gF (η n s) (η' n s)‖ ≤ Bb' :=
        hBb (η n s, η' n s) ⟨mem_closedBall_zero_iff.2 hxR, mem_closedBall_zero_iff.2 hv⟩
      simp only [X, geoField, cutAccel, cutBump_eq_one hxR hv, one_smul]
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _), le_div_iff₀ hcmin]
      have hm : e * (4 * Real.exp (2 * B') * C * ‖gamma gF (η n s) (η' n s)‖ +
          (4 * Real.exp (2 * B') * (3 / 2 * M + 3 * C * B') + 3 * Real.exp (2 * B') * C) * V ^ 2)
          ≤ e * Kst := by
        refine mul_le_mul_of_nonneg_left ?_ he0
        have := mul_le_mul_of_nonneg_left hgb
          (by positivity : (0 : ℝ) ≤ 4 * Real.exp (2 * B') * C)
        simp only [Kst]
        linarith
      nlinarith
    have hg := dist_le_of_approx_trajectories_ODE (v := fun _ => X) (K := K) (fun _ => hX)
      (f := fun s => (η n s, η' n s)) (f' := fun s => (η' n s, η'' n s)) (a := -T) (b := b n)
      (εf := e * Kst / cmin) (fun s hs => (hη1 s hs).continuousWithinAt)
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hη1 s (Ico_subset_Icc_self hs))) hfb
      (g := ζ) (g' := fun s => X (ζ s)) (εg := 0)
      (fun s hs => (hζd (b n) s hs).continuousWithinAt)
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hζd _ s (Ico_subset_Icc_self hs)))
      (fun s _ => by simp) (δ := 0) (by rw [hζ0, ← h1 n, ← h2 n]; simp [p₀]) t ht
    rw [add_zero, gronwallBound_zero_eq] at hg
    refine hg.trans ?_
    have hmono : gronwallBound 0 K 1 (t - -T) ≤ Gt :=
      gronwallBound_zero_one_mono K.2 (by linarith [ht.2])
    have : 0 ≤ e * Kst / cmin := by positivity
    calc e * Kst / cmin * gronwallBound 0 K 1 (t - -T) ≤ e * Kst / cmin * Gt := by gcongr
      _ = _ := rfl
  -- uniform closeness for large `n`
  have hbn_le : ∀ n, |b n - T| ≤ δ n := fun n => by
    linarith [h4 n, norm_nonneg (η n (b n) - γ T), norm_nonneg (η' n (b n) - γ' T)]
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (b n), dist (η n t, η' n t) (ζ t) < ε := by
    intro ε hε
    set A := Kst / cmin * Gt
    have hA : 0 ≤ A := by positivity
    set e := min (1 / 2) (ε / (2 * (A + 1)))
    have he0 : 0 < e := lt_min (by norm_num) (by positivity)
    filter_upwards [Metric.tendstoUniformly_iff.1 hu0 e he0, Metric.tendstoUniformly_iff.1 hu1 e he0,
      hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn0 hn1 hn2 t ht
    have hbn : b n ≤ T + 1 := by linarith [le_abs_self (b n - T), hbn_le n]
    have h := hgron n e he0.le (min_le_left _ _)
      (fun x => by have := hn0 x; rw [dist_comm, Real.dist_eq] at this; exact this.le)
      (fun x => by have := hn1 x; rw [dist_comm, dist_eq_norm] at this; exact this.le) hbn t ht
    have he : e ≤ ε / (2 * (A + 1)) := min_le_right _ _
    have h5 : e * A ≤ ε / (2 * (A + 1)) * A := mul_le_mul_of_nonneg_right he hA
    have h6 : ε / (2 * (A + 1)) * A < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc dist (η n t, η' n t) (ζ t) ≤ e * Kst / cmin * Gt := h
      _ = e * A := by simp only [A]; ring
      _ < ε := h5.trans_lt h6
  -- the limits
  have hbtend : Tendsto b atTop (𝓝 T) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hbn_le n) hδ
  have hpt : ∀ t ∈ Ico (-T) T, Tendsto (fun n => (η n t, η' n t)) atTop (𝓝 (ζ t)) := by
    intro t ht
    have hev : ∀ᶠ n in atTop, t ∈ Icc (-T) (b n) :=
      (hbtend.eventually (lt_mem_nhds ht.2)).mono fun n hn => ⟨ht.1, hn.le⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hunif ε hε, hev] with n hn ht' using hn t ht'
  have hend : ζ T = (γ T, γ' T) := by
    have hu : Tendsto (fun n => (η n (b n), η' n (b n))) atTop (𝓝 (γ T, γ' T)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hδ.eventually (gt_mem_nhds hε)] with n hn
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      refine max_lt ?_ ?_ <;>
        linarith [h4 n, abs_nonneg (b n - T), norm_nonneg (η n (b n) - γ T),
          norm_nonneg (η' n (b n) - γ' T)]
    have hcont : Tendsto (fun n => ζ (b n)) atTop (𝓝 (ζ T)) := by
      have hcw : ContinuousWithinAt ζ (Icc (-T) (T + 1)) T :=
        (hζd (T + 1) T ⟨by linarith, by linarith⟩).continuousWithinAt
      refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hbtend, ?_⟩)
      filter_upwards [hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      exact ⟨(hbT n).le, by linarith [le_abs_self (b n - T), hbn_le n]⟩
    have hd : Tendsto (fun n => dist (ζ (b n)) (η n (b n), η' n (b n))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => (hunif ε hε).mono fun n hn => ?_
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
      exact hn (b n) ⟨(hbT n).le, le_rfl⟩
    exact tendsto_nhds_unique (hcont.congr_dist hd) hu
  have hshell' : ∀ t ∈ Ico (-T) T, (ζ t).1 ∈ outerShell3D r₀ R := by
    intro t ht
    refine (isClosed_outerShell3D r₀ R).mem_of_tendsto
      ((continuous_fst.tendsto _).comp (hpt t ht)) ?_
    filter_upwards [hbtend.eventually (lt_mem_nhds ht.2)] with n hn
    exact (hη n).in_shell t ⟨ht.1, hn.le⟩
  have hunit' : ∀ t ∈ Ico (-T) T, gF (ζ t).1 (ζ t).2 (ζ t).2 = 1 := by
    intro t ht
    have hx := (continuous_fst.tendsto _).comp (hpt t ht)
    have hfx : Tendsto (fun n => f n (η n t)) atTop (𝓝 (F (ζ t).1)) :=
      hu0.tendsto_comp hFd.continuous.continuousAt hx
    have hφ : Continuous (fun p : E3 × E3 => g₁ p.1 p.2 p.2) :=
      ((hg2.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    have hg : Tendsto (fun n => g₁ (η n t) (η' n t) (η' n t)) atTop
        (𝓝 (g₁ (ζ t).1 (ζ t).2 (ζ t).2)) := (hφ.tendsto _).comp (hpt t ht)
    have hq := ((Real.continuous_exp.tendsto _).comp (hfx.const_mul 2)).mul hg
    have h1' : Tendsto (fun n => Real.exp (2 * f n (η n t)) * g₁ (η n t) (η' n t) (η' n t))
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hbtend.eventually (lt_mem_nhds ht.2)] with n hn
      have := (hη n).unit t ⟨ht.1, hn.le⟩
      rw [conformalChange_apply] at this
      exact this.symm
    have := tendsto_nhds_unique hq h1'
    simpa [gF, conformalChange_apply] using this
  have hshellA : ∀ t ∈ Icc (-T) T, (ζ t).1 ∈ outerShell3D r₀ R := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact hshell' t ⟨ht.1, h⟩
    · rw [h, hend]; exact hγ.in_shell T ⟨by linarith, le_rfl⟩
  have hunitA : ∀ t ∈ Icc (-T) T, gF (ζ t).1 (ζ t).2 (ζ t).2 = 1 := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact hunit' t ⟨ht.1, h⟩
    · rw [h, hend]
      simp only [gF, conformalChange_apply, hF0 (γ T) hZ.ge, mul_zero, Real.exp_zero, one_mul]
      exact hγ.unit T ⟨by linarith, le_rfl⟩
  have hXe : ∀ t ∈ Icc (-T) T, X (ζ t) = ((ζ t).2, gamma gF (ζ t).1 (ζ t).2) := by
    intro t ht
    have hxR : ‖(ζ t).1‖ ≤ R := (hshellA t ht).2
    have hv : ‖(ζ t).2‖ ≤ V := norm_le_of_unit hc₀ hlow (hFB _) (hunitA t ht)
    simp only [X, geoField, cutAccel, cutBump_eq_one hxR hv, one_smul]
  have hD : ∀ t ∈ Icc (-T) T, HasDerivWithinAt ζ ((ζ t).2, gamma gF (ζ t).1 (ζ t).2)
      (Icc (-T) T) t := fun t ht => by
    have := hζd T t ht
    rwa [hXe t ht] at this
  refine ⟨fun t => (ζ t).1, fun t => (ζ t).2, fun t => gamma gF (ζ t).1 (ζ t).2,
    ⟨hT, hshellA, fun t ht => ?_, fun t ht => ?_, fun t ht w => ?_, hunitA⟩, ?_, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivWithinAt t (hD t ht)
  · exact (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivWithinAt t (hD t ht)
  · rw [koszulForm_metricDeriv, gamma_spec hco]; ring
  · simp only [hζ0, p₀]
  · simp only [hζ0, p₀]
  · simp only [hend]
  · simp only [hend]

end Limit

end MathlibExt.Analysis.Scattering.CurvedConformalChordLimit3D
