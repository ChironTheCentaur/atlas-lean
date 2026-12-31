/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/-!
# The Euclidean cap form is made of line integrals (BR-11g-3, first piece)

`LensCapCarlemanInjectivity3D` (BR-11e) reduces injectivity on a lens cap to `LensCapCoercivity`, a
lower bound for `capForm`. `capForm` is written with chord integrals: integrals of `F` along
geodesics of the shell that start and end on `S_R`. This file computes `capForm` exactly for the
Euclidean metric. That is the first step of a proof of `LensCapCoercivity` on a flat cap.

## Main results

* `collarMetricBounds_euclid`, `derivLipschitz_euclid`, `shellGeodesicOn_line`: the Euclidean metric
  meets the hypotheses of BR-11e, and its geodesics are lines.
* `chordIntegral_euclid`: if a line stays outside the core ball of radius `r₀`, its chord integral
  is `∫_ℝ F(z + t w) dt`.
* `le_norm_add_smul`: a launch at a point of the cap with slope `⟪z + d x₀, w⟫² ≤ S² h` stays
  outside that ball when `(r₀ + d r)² + S² h ≤ ((1 + d) r − η)²`, which holds for small `h` when the
  lower face is above the core (`r − η > r₀`).
* `capDepth_add_smul`: the depth is exactly quadratic along lines,
  `D(z + t w) = D(z) + t ⟪z + d x₀, w⟫ + t² / 2`.
* `capForm_euclid`, `capForm_euclid_conj`: for a launch weight supported on small slopes,
  `capForm = ∫ u(z) ∫ W(z, w) ∫ e^{-(t l + t²/2)/h} u(z + t w) dt dw dz` with `u = e^{D/h} F` and
  `l = ⟪z + d x₀, w⟫`. There is no error term.

## What is not proved

`LensCapCoercivity` is NOT proved in this file (for the Euclidean metric it is proved later, in
`FlatCapCoercivity3D`, `lensCapCoercivity_euclid`). The conjugated form is the frozen operator of
`LaunchFormL2Localization3D` with bend `α = 1/2`, but the normal `(z + d x₀) / ‖z + d x₀‖` and the
tangent frame depend on `z`. Three steps are not done:
* the rescaling to the `(θ, l)` launch coordinates of `launchOp` at the scale `h` (depth) and `√h`
  (along the level sets);
* the comparison with a frozen frame on boxes of size `M √h`;
* an `H^{-1/2}` bound for the box commutator (the one of BR-11g-2 is only in `L²`).

On one line the form is rank one: it is `XF(line)` times another linear functional of `F`. For a
compactly supported `W`, that product is never semidefinite. So positivity has to come from
integrating over directions, i.e. from the symbol, and no exact identity on single lines gives it.
This is an observation, not a theorem here.

## References

No mathematical novelty is claimed. A. Vasy, *A semiclassical approach to geometric X-ray
transforms in the presence of convexity*, arXiv:2012.14307, Section 3; G. Uhlmann, A. Vasy,
*The inverse problem for the local geodesic ray transform*, Invent. Math. 205 (2016), 83–120.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatCapLineForm3D

/-- The Euclidean metric. -/
abbrev euclidG : Form3D := fun _ => innerSL ℝ

/-- Its derivative. -/
abbrev euclidDg : E3 → E3 → E3 → E3 →L[ℝ] ℝ := fun _ _ _ => 0

theorem collarMetricBounds_euclid (r₀ R : ℝ) :
    CollarMetricBounds euclidG euclidDg r₀ R 1 1 0 where
  symm _ _ u w := real_inner_comm w u
  cont := continuousOn_const
  deriv _ _ a b := hasFDerivWithinAt_const (inner ℝ a b) _ _
  lower _ _ w := by
    change 1 * ‖w‖ ^ 2 ≤ inner ℝ w w; rw [real_inner_self_eq_norm_sq, one_mul]
  upper _ _ w := by
    change inner ℝ w w ≤ 1 * ‖w‖ ^ 2; rw [real_inner_self_eq_norm_sq, one_mul]
  deriv_bd _ _ u v w := by simp

theorem derivLipschitz_euclid (R : ℝ) : DerivLipschitz euclidDg R 0 := by
  intro x _ y _ a b d; simp

theorem launch_euclid (z : E3) {w : E3} (hw : ‖w‖ = 1) : launch euclidG z w = w := by
  have : euclidG z w w = 1 := by
    change inner ℝ w w = 1; rw [real_inner_self_eq_norm_sq, hw, one_pow]
  rw [launch, this, Real.sqrt_one, inv_one, one_smul]

theorem norm_add_smul_sq (z : E3) {w : E3} (hw : ‖w‖ = 1) (t : ℝ) :
    ‖z + t • w‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * inner ℝ z w + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, hw, Real.norm_eq_abs, sq_abs]
  ring

/-- **The depth is exactly quadratic along lines.** -/
theorem capDepth_add_smul (x₀ z : E3) (d r η : ℝ) {w : E3} (hw : ‖w‖ = 1) (t : ℝ) :
    capDepth x₀ d r η (z + t • w) =
      capDepth x₀ d r η z + t * inner ℝ (z + d • x₀) w + t ^ 2 / 2 := by
  have : z + t • w + d • x₀ = (z + d • x₀) + t • w := by abel
  simp only [capDepth, this, norm_add_smul_sq _ hw]
  ring

theorem shellGeodesicOn_line (z : E3) {w : E3} (hw : ‖w‖ = 1) {r₀ R a b : ℝ}
    (hin : ∀ t ∈ Icc a b, z + t • w ∈ outerShell3D r₀ R) :
    ShellGeodesicOn euclidG euclidDg (fun t => z + t • w) (fun _ => w) (fun _ => 0) r₀ R a b where
  in_shell := hin
  hasDeriv_γ t _ := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z |>.hasDerivWithinAt
  hasDeriv_γ' t _ := hasDerivWithinAt_const _ _ _
  ode t _ v := by
    change inner ℝ (0 : E3) v + koszulForm euclidDg _ w v = 0
    simp [koszulForm]
  unit t _ := by
    change inner ℝ w w = 1; rw [real_inner_self_eq_norm_sq, hw, one_pow]

section Chord

variable {r₀ R : ℝ} {z w : E3} {F : E3 → ℝ}

/-- **Euclidean chords are lines.** If the line through `z ∈ B_R` in the unit direction `w` stays
outside the ball of radius `r₀`, and `F` vanishes for `‖x‖ ≥ R`, the chord integral is the integral
of `F` over the whole line. -/
theorem chordIntegral_euclid (hR : 0 < R) (hz : ‖z‖ < R) (hw : ‖w‖ = 1)
    (hcl : ∀ t : ℝ, r₀ ≤ ‖z + t • w‖) (hFR : ∀ x : E3, R ≤ ‖x‖ → F x = 0) :
    chordIntegral euclidG euclidDg r₀ R F z w = ∫ t : ℝ, F (z + t • w) := by
  set s := inner ℝ z w
  have hq0 : 0 ≤ s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set q := √(s ^ 2 + R ^ 2 - ‖z‖ ^ 2)
  have hq2 : q ^ 2 = s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt hq0
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : |s| < q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg z])
  have hsl := neg_abs_le s
  have hsr := le_abs_self s
  have key : ∀ t : ℝ, ‖z + t • w‖ ^ 2 = R ^ 2 + ((t + s) ^ 2 - q ^ 2) := fun t => by
    rw [norm_add_smul_sq _ hw, hq2]; ring
  have hnorm : ∀ t : ℝ, (t + s) ^ 2 = q ^ 2 → ‖z + t • w‖ = R := fun t ht => by
    have := key t; rw [ht, sub_self, add_zero] at this
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 this
  have hab : -s - q ≤ -s + q := by linarith
  have hin : ∀ t ∈ Icc (-s - q) (-s + q), z + t • w ∈ outerShell3D r₀ R := fun t ht => by
    refine ⟨hcl t, ?_⟩
    have h1 : (t + s) ^ 2 ≤ q ^ 2 := by nlinarith [ht.1, ht.2]
    have := key t
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 (by nlinarith)
  have hc := chordIntegral_eq (F := F) (K := 0) hR one_pos one_pos le_rfl le_rfl (by norm_num)
    (collarMetricBounds_euclid r₀ R) (derivLipschitz_euclid R) (shellGeodesicOn_line z hw hin)
    (by linarith) (by linarith) (hnorm _ (by ring)) (hnorm _ (by ring))
  simp only [zero_smul, add_zero] at hc
  rw [hc, intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hFR _ ?_
  have h1 : q ^ 2 ≤ (t + s) ^ 2 := by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h <;> nlinarith
  have := key t
  exact (pow_le_pow_iff_left₀ hR.le (norm_nonneg _) two_ne_zero).1 (by nlinarith)

end Chord

section Cap

variable {r₀ R r d η S h : ℝ} {x₀ z w : E3}

/-- **A launch with a small slope clears the core.** If `⟪z + d x₀, w⟫² ≤ S² h` at a point of the
cap and `(r₀ + d r)² + S² h ≤ ((1 + d) r − η)²`, the whole line stays outside the ball of radius
`r₀`. -/
theorem le_norm_add_smul (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀)
    (hρ : 0 ≤ (1 + d) * r - η) (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2)
    (hz : z ∈ lensCap x₀ d r η) (hw : ‖w‖ = 1) (hs : inner ℝ (z + d • x₀) w ^ 2 ≤ S ^ 2 * h)
    (t : ℝ) : r₀ ≤ ‖z + t • w‖ := by
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  set y := z + d • x₀
  have h1 : ((1 + d) * r - η) ^ 2 < ‖y‖ ^ 2 := pow_lt_pow_left₀ hz.2 hρ two_ne_zero
  have h2 : ‖y + t • w‖ ^ 2 = ‖y‖ ^ 2 - inner ℝ y w ^ 2 + (t + inner ℝ y w) ^ 2 := by
    rw [norm_add_smul_sq _ hw]; ring
  have h3 : (r₀ + d * r) ^ 2 ≤ ‖y + t • w‖ ^ 2 := by nlinarith [sq_nonneg (t + inner ℝ y w)]
  have h4 : r₀ + d * r ≤ ‖y + t • w‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h3
  have h5 : ‖y + t • w‖ ≤ ‖z + t • w‖ + d * r := by
    have : y + t • w = (z + t • w) + d • x₀ := by simp only [y]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hd, hx]
  linarith

/-- **The Euclidean cap form is made of line integrals.** For the Euclidean metric, a launch weight
supported on small slopes, and `F` supported in the cap, `capForm` is the same expression with the
chord integral replaced by the integral of `F` over the whole line. -/
theorem capForm_euclid (hR : 0 < R) (hrR : r < R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀)
    (hρ : 0 ≤ (1 + d) * r - η) (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2)
    {W : ℝ → E3 → Dir → ℝ}
    (hW : ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z w) ^ 2 ≤ S ^ 2 * h)
    {F : E3 → ℝ} (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) :
    capForm euclidG euclidDg r₀ R x₀ d r η W h F =
      ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z *
        ∫ w : Dir, W h z w * (∫ t : ℝ, F (z + t • (w : E3))) ∂(volume : Measure E3).toSphere := by
  have hFR : ∀ x : E3, R ≤ ‖x‖ → F x = 0 := fun x hx' =>
    hF x fun hm => by linarith [hm.1]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ lensCap x₀ d r η
  · simp only
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hw : ‖(w : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    by_cases h0 : W h z w = 0
    · simp [h0]
    · have hs := hW z hz w h0
      beta_reduce
      rw [launch_euclid z hw] at hs ⊢
      rw [chordIntegral_euclid hR (hz.1.trans_lt hrR) hw
        (le_norm_add_smul hx hd hr₀ hρ hcl hz hw hs) hFR]
  · simp [hF z hz]

/-- **Conjugated form.** With `u = e^{D/h} F` and the slope `l = ⟪z + d x₀, w⟫`, the Euclidean
cap form is `∫ u(z) ∫ W ∫ e^{-(t l + t²/2)/h} u(z + t w) dt dw dz`. Exactly: no error term, because
`D` is quadratic along lines (`capDepth_add_smul`). -/
theorem capForm_euclid_conj (hR : 0 < R) (hrR : r < R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) {W : ℝ → E3 → Dir → ℝ}
    (hW : ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z w) ^ 2 ≤ S ^ 2 * h)
    {F : E3 → ℝ} (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) :
    capForm euclidG euclidDg r₀ R x₀ d r η W h F =
      ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z *
        ∫ w : Dir, W h z w * (∫ t : ℝ,
          Real.exp (-(t * inner ℝ (z + d • x₀) (w : E3) + t ^ 2 / 2) / h) *
            (Real.exp (capDepth x₀ d r η (z + t • (w : E3)) / h) * F (z + t • (w : E3))))
          ∂(volume : Measure E3).toSphere := by
  rw [capForm_euclid hR hrR hx hd hr₀ hρ hcl hW hF]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have e2 : Real.exp (2 * capDepth x₀ d r η z / h) =
      Real.exp (capDepth x₀ d r η z / h) * Real.exp (capDepth x₀ d r η z / h) := by
    rw [← Real.exp_add]; ring_nf
  have inner_eq : ∀ w : Dir, Real.exp (capDepth x₀ d r η z / h) *
      (W h z w * ∫ t : ℝ, F (z + t • (w : E3))) = W h z w * ∫ t : ℝ,
        Real.exp (-(t * inner ℝ (z + d • x₀) (w : E3) + t ^ 2 / 2) / h) *
          (Real.exp (capDepth x₀ d r η (z + t • (w : E3)) / h) * F (z + t • (w : E3))) := by
    intro w
    have hw : ‖(w : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    rw [mul_left_comm, ← integral_const_mul]
    refine congrArg (W h z w * ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
    have : Real.exp (capDepth x₀ d r η z / h) =
        Real.exp (-(t * inner ℝ (z + d • x₀) (w : E3) + t ^ 2 / 2) / h) *
          Real.exp (capDepth x₀ d r η (z + t • (w : E3)) / h) := by
      rw [capDepth_add_smul _ _ _ _ _ hw, ← Real.exp_add]; ring_nf
    simp only [this, mul_assoc]
  calc Real.exp (2 * capDepth x₀ d r η z / h) * F z *
        ∫ w : Dir, W h z w * (∫ t : ℝ, F (z + t • (w : E3))) ∂(volume : Measure E3).toSphere
      = Real.exp (capDepth x₀ d r η z / h) * F z * ∫ w : Dir, Real.exp (capDepth x₀ d r η z / h) *
          (W h z w * ∫ t : ℝ, F (z + t • (w : E3))) ∂(volume : Measure E3).toSphere := by
        rw [integral_const_mul, e2]; ring
    _ = _ := by simp only [inner_eq]

end Cap

end MathlibExt.Analysis.Scattering.FlatCapLineForm3D
