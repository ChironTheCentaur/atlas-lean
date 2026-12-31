/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-!
# Frozen ellipticity with a cut-off in the launch slope (BR-11f)

`FixedLambdaAnisoCutoffScalarNormal3D` proves ellipticity of a frozen scalar normal operator whose
compact cut-off acts on the slope `s` of a STRAIGHT line. For a bent ray `s` changes along the ray,
so such an operator is not made of ray integrals. Here the cut-off acts on the launch slope `l`,
which is what ray data allow.

## The operator

Near a base point and after scaling (depth by `h`, the level directions by `√h`), a geodesic
launched in the horizontal direction `θ` with slope `l` is, to leading order, the curve
`(t A (cos θ, sin θ), l t + α(θ) t²)`, where `α(θ) > 0` is half the second derivative of the depth.
Conjugation with `e^{depth / h}` gives the factor `e^{-(l t + α t²)}`. We study
`N f (z) = ∫∫∫ e^{-l²/(2 α(θ))} ψ(l) e^{-(l t + α(θ) t²)} f (z + curve(θ, l, t)) dt dl dθ`
(`launchOp`). With `s = l + α t` one has `l²/(2 α) + l t + α t² = s²/(2 α) + (α/2) t²`, and the
curve is the straight line `t (A (cos θ, sin θ), s)` (`launchOp_eq_genOp`). This Gaussian is the
only one `e^{-c l²}` for which the cross term `s t` disappears. So the weight is an exact Gaussian
in `(s, t)` times `ψ (s - α t)`.

## Main results

* `integral_decayProfile_le`: averaging `e^{-p s²} / (1 + (2 π m)²)` over angle and slope, with `m`
  the frequency along the line, gains one order in the frequency.
* `norm_tail_integral_le`: the part `1 - ψ(s - α t)` removed by the cut-off has a small Fourier
  integral in `t` with quadratic decay, by two integrations by parts.
* `BendBounds.bpSymbol_re_lower`, `BendBounds.norm_bpSymbol_le`: lower bound for the real part of
  the symbol and upper bound for its norm, both of order `-1`, for every `ξ ∈ ℝ³`.
* `launchOp_elliptic`: `Re ⟨f, N f⟩ ≥ c ∫ ‖𝓕 f‖² / √(1 + ‖ξ‖²)` for Schwartz `f`.
* `exists_launch_cutoff_elliptic`: for every large radius `S` one `C_c^∞` cut-off, equal to `1` on
  `[-S, S]` and `0` off `(-2S, 2S)`, works for all bendings `α₀ ≤ α ≤ α₁` and all frames `A`.

## Scope

* The symbol is complex, because `ψ (s - α t)` is not even in `t`. Only its real part is bounded
  below. That is the part seen by the quadratic form of a real function.
* Still a FROZEN operator: `A` and `α` do not depend on the base point, there is no cap and `t` runs
  over all of `ℝ`. The comparison with the curved operator on a cap is not done here. So
  `LensCapCoercivity` of `LensCapCarlemanInjectivity3D` (a separate development) is NOT proved in
  this file; for the Euclidean metric it is proved later, in `FlatCapCoercivity3D`
  (`lensCapCoercivity_euclid`).
* The radius `S` must be large, depending on `α₀, α₁`. Nothing is claimed for small `S`.

## References

No mathematical novelty is claimed.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120 (arXiv:1210.2084), Section 3: the Gaussian model and the
  approximation of the Gaussian by compactly supported cut-offs (Lemma 3.6).
* A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of convexity*,
  arXiv:2012.14307, Section 3: slopes at scale `√h` and the rescaled symbol.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

open MeasureTheory Real Set Filter Topology
open scoped FourierTransform SchwartzMap ComplexConjugate ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-! ## Decay in the frequency and its average over directions -/

/-- Two derivatives of an amplitude give quadratic decay of its Fourier integral. -/
theorem norm_fourier_integral_le {G G' G'' b : ℝ → ℝ} (h1 : ∀ t, HasDerivAt G (G' t) t)
    (h2 : ∀ t, HasDerivAt G' (G'' t) t) (hG : Integrable G) (hG' : Integrable G')
    (hG'' : Integrable G'') (hb : Integrable b) (hle : ∀ t, |G t| + |G'' t| ≤ b t) (m : ℝ) :
    ‖∫ t : ℝ, (G t : ℂ) * Complex.exp (2 * π * Complex.I * (t * m))‖ ≤
      (∫ t, b t) / (1 + (2 * π * m) ^ 2) := by
  have hF : ∀ H : ℝ → ℝ, ∫ t : ℝ, (H t : ℂ) * Complex.exp (2 * π * Complex.I * (t * m)) =
      𝓕 (fun t => (H t : ℂ)) (-m) := by
    intro H
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]; congr 2; push_cast; ring
  have hd : ∀ {H H' : ℝ → ℝ}, (∀ t, HasDerivAt H (H' t) t) → Integrable H → Integrable H' →
      𝓕 (fun t => (H' t : ℂ)) (-m) =
        2 * π * Complex.I * (-m : ℝ) * 𝓕 (fun t => (H t : ℂ)) (-m) := by
    intro H H' hH hi hi'
    have e : deriv (fun t => (H t : ℂ)) = fun t => (H' t : ℂ) :=
      funext fun t => (hH t).ofReal_comp.deriv
    have := congrFun (Real.fourier_deriv (f := fun t => (H t : ℂ)) hi.ofReal
      (fun t => (hH t).ofReal_comp.differentiableAt) (by rw [e]; exact hi'.ofReal)) (-m)
    rw [e] at this
    simpa [smul_eq_mul] using this
  have h3 : 𝓕 (fun t => (G'' t : ℂ)) (-m) =
      (-((2 * π * m) ^ 2 : ℝ) : ℂ) * 𝓕 (fun t => (G t : ℂ)) (-m) := by
    rw [hd h2 hG' hG'', hd h1 hG hG']
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hn : ∀ H : ℝ → ℝ, ‖𝓕 (fun t => (H t : ℂ)) (-m)‖ ≤ ∫ t, |H t| := by
    intro H
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_eq ?_
    simp
  rw [hF, le_div_iff₀ (by positivity)]
  have h4 := hn G''
  rw [h3, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
  have h5 : (∫ t, |G t|) + ∫ t, |G'' t| ≤ ∫ t, b t := by
    rw [← integral_add hG.abs hG''.abs]
    exact integral_mono (hG.abs.add hG''.abs) hb hle
  linarith [hn G]

/-- The exponential average that turns the quadratic decay into Gaussians. -/
theorem integral_exp_neg_mul_exp_sq (x : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.exp (-u * x ^ 2) = 1 / (1 + x ^ 2) := by
  have h := integral_exp_mul_Ioi (a := -(1 + x ^ 2)) (by nlinarith [sq_nonneg x]) 0
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [← Real.exp_add]
  ring_nf

/-- The weight that the average over `u` leaves is integrable, with integral `1 + √π`. -/
theorem integrableOn_exp_neg_mul_sqrt :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * (1 + 1 / √u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (1 + 1 / √u) = 1 + √π := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have h2 : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num)
  have e : EqOn (fun u : ℝ => Real.exp (-u) * (1 + 1 / √u))
      (fun u => Real.exp (-u) + Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) := by
    intro u hu
    have : u ^ ((1 / 2 : ℝ) - 1) = 1 / √u := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg (le_of_lt hu),
        Real.sqrt_eq_rpow, one_div]
      norm_num
    simp only [this]; ring
  refine ⟨(h1.add h2).congr_fun e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_add h1 h2, integral_exp_neg_Ioi_zero,
    ← Real.Gamma_eq_integral (by norm_num), Real.Gamma_one_half_eq]

/-- The horizontal frequency along the direction `θ`. -/
def etaDir (a b θ : ℝ) : ℝ := a * Real.cos θ + b * Real.sin θ

@[fun_prop] theorem continuous_etaDir (a b : ℝ) : Continuous (etaDir a b) := by
  unfold etaDir; fun_prop

/-- The measure `dθ ds` on `(0, 2π] × ℝ`. -/
abbrev angleSlope : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume

/-- `∫_0^{2π} exp (-B (a cos θ + b sin θ)²) dθ ≤ 3π / √(1 + B (a² + b²))`. -/
theorem angular_upper {B : ℝ} (hB : 0 ≤ B) (a b : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-B * etaDir a b θ ^ 2) ≤
      3 * π / √(1 + B * (a ^ 2 + b ^ 2)) := by
  have hrot := integral_rotate (fun u => Real.exp (-B * u ^ 2)) a b
  have hf : (fun θ : ℝ => Real.exp (-B * (√(a ^ 2 + b ^ 2) * Real.cos θ) ^ 2)) =
      fun θ => Real.exp (-(B * (a ^ 2 + b ^ 2)) * Real.cos θ ^ 2) := by
    funext θ; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring_nf
  unfold etaDir
  rw [hrot, hf]
  exact angular_gaussian_upper (by positivity)

/-- One Gaussian piece of the average, with the frequency weight `u`. -/
theorem gaussian_piece_le {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (a b c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), ∫ s : ℝ,
        Real.exp (-p * s ^ 2) * Real.exp (-u * (2 * π * (etaDir a b θ + s * c)) ^ 2) ≤
      3 * π * √π / √(p / (1 + p)) * (1 + 1 / √u) / √(1 + (a ^ 2 + b ^ 2) + c ^ 2) := by
  have hpi := Real.pi_pos
  set L : ℝ := 1 / (4 * u) with hL
  have hL0 : 0 < L := by positivity
  set D : ℝ := p * L + π ^ 2 * c ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set r2 : ℝ := a ^ 2 + b ^ 2 with hr2
  have hr0 : 0 ≤ r2 := by positivity
  have h1 : ∀ θ, ∫ s : ℝ,
      Real.exp (-p * s ^ 2) * Real.exp (-u * (2 * π * (etaDir a b θ + s * c)) ^ 2) =
      √(π * L / D) * Real.exp (-(p * π ^ 2 / D) * etaDir a b θ ^ 2) := by
    intro θ
    have := gaussian_s_integral_coef hp hL0 (etaDir a b θ) c
    rw [← hD] at this
    rw [show -(p * π ^ 2 / D) * etaDir a b θ ^ 2 = -p * π ^ 2 * etaDir a b θ ^ 2 / D by ring,
      ← this]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    congr 2; rw [hL]; field_simp; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (angular_upper (B := p * π ^ 2 / D) (by positivity) a b)
    (Real.sqrt_nonneg _)).trans ?_
  -- algebra
  set q : ℝ := p / (1 + p) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; linarith
  have hqp : q ≤ p := by rw [hq, div_le_iff₀ (by positivity)]; nlinarith
  set v : ℝ := min 1 u with hv
  have hv0 : 0 < v := lt_min one_pos hu
  have hv1 : v ≤ 1 := min_le_left _ _
  have hvu : v ≤ u := min_le_right _ _
  set Q : ℝ := 1 + r2 + c ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hkey : √(π * L / D) * (3 * π / √(1 + p * π ^ 2 / D * r2)) =
      3 * π * √π / √(p + 4 * u * π ^ 2 * c ^ 2 + 4 * u * π ^ 2 * p * r2) := by
    have e : π * L / D * (p + 4 * u * π ^ 2 * c ^ 2 + 4 * u * π ^ 2 * p * r2) =
        π * (1 + p * π ^ 2 / D * r2) := by
      have : D * (4 * u) = p + 4 * u * π ^ 2 * c ^ 2 := by rw [hD, hL]; field_simp
      rw [hL]; field_simp; linear_combination (-1 : ℝ) * this
    have h2 : √(π * L / D) * √(p + 4 * u * π ^ 2 * c ^ 2 + 4 * u * π ^ 2 * p * r2) =
        √π * √(1 + p * π ^ 2 / D * r2) := by
      rw [← Real.sqrt_mul (by positivity), e, Real.sqrt_mul hpi.le]
    have h3 : 0 < √(p + 4 * u * π ^ 2 * c ^ 2 + 4 * u * π ^ 2 * p * r2) :=
      Real.sqrt_pos.2 (by positivity)
    have h4 : 0 < √(1 + p * π ^ 2 / D * r2) := Real.sqrt_pos.2 (by positivity)
    rw [mul_div_assoc', div_eq_div_iff h4.ne' h3.ne']
    linear_combination (3 * π) * h2
  have hden : q * v * Q ≤ p + 4 * u * π ^ 2 * c ^ 2 + 4 * u * π ^ 2 * p * r2 := by
    have hπ : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    have a1 : q * v ≤ p := by nlinarith
    have a2 : q * v ≤ u := by nlinarith
    have a3 : q * v ≤ p * u := mul_le_mul hqp hvu hv0.le hp.le
    have b1 : q * v * r2 ≤ 4 * u * π ^ 2 * p * r2 := by
      refine mul_le_mul_of_nonneg_right ?_ hr0
      nlinarith [mul_pos hp hu]
    have b2 : q * v * c ^ 2 ≤ 4 * u * π ^ 2 * c ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
      nlinarith
    rw [hQ]; nlinarith
  have hvv : 1 / √v ≤ 1 + 1 / √u := by
    rcases min_choice 1 u with h | h
    · rw [hv, h]; simp
    · rw [hv, h]; simp
  rw [hkey]
  calc 3 * π * √π / √(p + 4 * u * π ^ 2 * c ^ 2 + 4 * u * π ^ 2 * p * r2)
      ≤ 3 * π * √π / √(q * v * Q) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by positivity))
          (Real.sqrt_le_sqrt hden)
    _ = 3 * π * √π / √q * (1 / √v) / √Q := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hq0.le]; field_simp
    _ ≤ _ := by gcongr

/-- The decaying profile whose average over `(θ, s)` gains one order. -/
def decayProfile (p a b c : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-p * q.2 ^ 2) / (1 + (2 * π * (etaDir a b q.1 + q.2 * c)) ^ 2)

theorem integrable_exp_slope {p : ℝ} (hp : 0 < p) :
    Integrable (fun q : ℝ × ℝ => Real.exp (-p * q.2 ^ 2)) angleSlope := by
  have := (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) (2 * π))) (1 : ℝ)).mul_prod
    (integrable_exp_neg_mul_sq hp)
  simpa using this

theorem integrable_decayProfile {p : ℝ} (hp : 0 < p) (a b c : ℝ) :
    Integrable (decayProfile p a b c) angleSlope := by
  refine (integrable_exp_slope hp).mono' ?_ (Eventually.of_forall fun q => ?_)
  · unfold decayProfile
    refine (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_).aestronglyMeasurable
    positivity
  · unfold decayProfile
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (Real.exp_pos _).le (by linarith [sq_nonneg (2 * π * (etaDir a b q.1 +
      q.2 * c))])

/-- Constant of `integral_decayProfile_le`. -/
def decayConst (p : ℝ) : ℝ := 3 * π * √π * (1 + √π) / √(p / (1 + p))

/-- **Averaging over angle and slope gains one order**, uniformly in the frequency. -/
theorem integral_decayProfile_le {p : ℝ} (hp : 0 < p) (a b c : ℝ) :
    ∫ q, decayProfile p a b c q ∂angleSlope ≤
      decayConst p / √(1 + (a ^ 2 + b ^ 2) + c ^ 2) := by
  set F : ℝ × ℝ → ℝ → ℝ := fun q u => Real.exp (-p * q.2 ^ 2) *
    (Real.exp (-u) * Real.exp (-u * (2 * π * (etaDir a b q.1 + q.2 * c)) ^ 2)) with hF
  have hFi : Integrable (Function.uncurry F) (angleSlope.prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_exp_slope hp).mul_prod (integrableOn_exp_neg_Ioi 0)).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF, Function.uncurry_def]; fun_prop
    · have hpos : ∀ᵐ x ∂(angleSlope.prod (volume.restrict (Ioi (0 : ℝ)))), 0 < x.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hpos] with x hx
      simp only [hF, Function.uncurry_def]
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 ?_)) (Real.exp_pos _).le
      nlinarith [sq_nonneg (2 * π * (etaDir a b x.1.1 + x.1.2 * c))]
  have h1 : ∫ q, decayProfile p a b c q ∂angleSlope =
      ∫ q, (∫ u in Ioi (0 : ℝ), F q u) ∂angleSlope := by
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hF, decayProfile]
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_exp_sq, mul_one_div]
  rw [h1, integral_integral_swap hFi]
  set C : ℝ := 3 * π * √π / √(p / (1 + p)) with hC
  set Q : ℝ := 1 + (a ^ 2 + b ^ 2) + c ^ 2 with hQ
  have h2 : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫ q, F q u ∂angleSlope ≤ C / √Q * (Real.exp (-u) * (1 + 1 / √u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hFi.prod_left_ae] with u hu hi
    rw [integral_prod (fun q => F q u) hi]
    have e : ∀ θ, ∫ s : ℝ, F (θ, s) u = Real.exp (-u) * ∫ s : ℝ,
        Real.exp (-p * s ^ 2) * Real.exp (-u * (2 * π * (etaDir a b θ + s * c)) ^ 2) := by
      intro θ
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [hF]; ring
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by positivity)]
    refine (mul_le_mul_of_nonneg_left (gaussian_piece_le hp hu a b c) (Real.exp_pos _).le).trans ?_
    refine le_of_eq ?_
    rw [hC]; ring
  refine (integral_mono_ae hFi.integral_prod_right
    (integrableOn_exp_neg_mul_sqrt.1.const_mul _) h2).trans ?_
  rw [MeasureTheory.integral_const_mul, integrableOn_exp_neg_mul_sqrt.2, decayConst, hC]
  refine le_of_eq ?_; ring

/-! ## The slope cut-off and the tail it removes -/

/-- A `C²` slope cut-off, `1` on `|l| ≤ S`, with first and second derivative at most `M`. -/
structure SlopeCutoff (S M : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  nonneg : ∀ l, 0 ≤ ψ l
  le_one : ∀ l, ψ l ≤ 1
  eq_one : ∀ l, |l| ≤ S → ψ l = 1
  deriv_le : ∀ l, |deriv ψ l| ≤ M
  deriv2_le : ∀ l, |deriv (deriv ψ) l| ≤ M

namespace SlopeCutoff

variable {S M : ℝ} {ψ : ℝ → ℝ} (h : SlopeCutoff S M ψ)
include h

theorem M_nonneg : 0 ≤ M := (abs_nonneg _).trans (h.deriv_le 0)

theorem hasDerivAt (l : ℝ) : HasDerivAt ψ (deriv ψ l) l :=
  (h.smooth.differentiable (by norm_num) l).hasDerivAt

theorem contDiff_deriv : ContDiff ℝ 1 (deriv ψ) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact h.smooth)).2.2

theorem hasDerivAt_deriv (l : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) l) l :=
  (h.contDiff_deriv.differentiable (by norm_num) l).hasDerivAt

theorem continuous_deriv2 : Continuous (deriv (deriv ψ)) :=
  h.contDiff_deriv.continuous_deriv (by norm_num)

theorem deriv_eq_zero {l : ℝ} (hl : |l| < S) : deriv ψ l = 0 ∧ deriv (deriv ψ) l = 0 := by
  have hev : ∀ x, |x| < S → ψ =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact h.eq_one y (le_of_lt hy)
  have h1 : ∀ x, |x| < S → deriv ψ x = 0 := fun x hx => by
    rw [(hev x hx).deriv_eq]; simp
  refine ⟨h1 l hl, ?_⟩
  have : deriv ψ =ᶠ[𝓝 l] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hl] with y hy
    exact h1 y hy
  rw [this.deriv_eq]; simp

end SlopeCutoff

/-- Polynomial constant of the tail estimate. -/
def tailPoly (α₁ M : ℝ) : ℝ := 1 + 9 * α₁ + 2 * α₁ ^ 2 * M + 8 * α₁ * M

/-- Constant of the tail estimate; it tends to `0` as `S → ∞` for fixed `α₀, α₁, M`. -/
def tailConst (α₀ α₁ S M : ℝ) : ℝ :=
  tailPoly α₁ M * √(π / (α₀ / 8)) * Real.exp (-(S ^ 2 / (8 * α₁)))

/-- The elementary bound `x ≤ 8 e^{x/8}`. -/
theorem le_eight_mul_exp (x : ℝ) : x ≤ 8 * Real.exp (x / 8) := by
  have := Real.add_one_le_exp (x / 8); linarith

/-- **The part of the Gaussian weight that the launch cut-off removes** has a small, quadratically
decaying Fourier integral along the line. -/
theorem norm_tail_integral_le {S M α₀ α₁ α : ℝ} {ψ : ℝ → ℝ} (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hα₀ : 0 < α₀) (h0 : α₀ ≤ α) (h1 : α ≤ α₁) (s m : ℝ) :
    ‖∫ t : ℝ, ((Real.exp (-(s ^ 2 / (2 * α)) - α / 2 * t ^ 2) * (1 - ψ (s - α * t)) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (t * m))‖ ≤
      tailConst α₀ α₁ S M * (Real.exp (-(1 / (4 * α₁)) * s ^ 2) / (1 + (2 * π * m) ^ 2)) := by
  have hα : 0 < α := hα₀.trans_le h0
  have hα₁ : 0 < α₁ := hα.trans_le h1
  have hM := h.M_nonneg
  set E : ℝ → ℝ := fun t => Real.exp (-(s ^ 2 / (2 * α)) - α / 2 * t ^ 2) with hE
  set δ : ℝ := Real.exp (-(S ^ 2 / (8 * α₁))) with hδ
  set σ : ℝ := Real.exp (-(1 / (4 * α₁)) * s ^ 2) with hσ
  have hEd : ∀ t, HasDerivAt E (E t * (-(α * t))) t := by
    intro t
    have : HasDerivAt (fun t : ℝ => -(s ^ 2 / (2 * α)) - α / 2 * t ^ 2) (-(α * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (α / 2)).const_sub (-(s ^ 2 / (2 * α)))
      refine this.congr_deriv ?_
      norm_num; ring
    exact this.exp
  have hl : ∀ t, HasDerivAt (fun t : ℝ => s - α * t) (-α) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul α).const_sub s
  set G : ℝ → ℝ := fun t => E t * (1 - ψ (s - α * t)) with hG
  set G' : ℝ → ℝ := fun t =>
    E t * (-(α * t) * (1 - ψ (s - α * t)) + α * deriv ψ (s - α * t)) with hG'
  set G'' : ℝ → ℝ := fun t => E t * ((α ^ 2 * t ^ 2 - α) * (1 - ψ (s - α * t)) -
    2 * α ^ 2 * t * deriv ψ (s - α * t) - α ^ 2 * deriv (deriv ψ) (s - α * t)) with hG''
  have hψc : Continuous ψ := h.smooth.continuous
  have hψc1 : Continuous (deriv ψ) := h.contDiff_deriv.continuous
  have hψc2 := h.continuous_deriv2
  have hd1 : ∀ t, HasDerivAt G (G' t) t := by
    intro t
    have := (hEd t).mul (((h.hasDerivAt (s - α * t)).comp t (hl t)).const_sub 1)
    refine this.congr_deriv ?_
    simp only [hG', Function.comp]; ring
  have hd2 : ∀ t, HasDerivAt G' (G'' t) t := by
    intro t
    have a1 := ((hasDerivAt_id t).const_mul α).neg.mul
      (((h.hasDerivAt (s - α * t)).comp t (hl t)).const_sub 1)
    have a2 := ((h.hasDerivAt_deriv (s - α * t)).comp t (hl t)).const_mul α
    have := (hEd t).mul (a1.add a2)
    refine this.congr_deriv ?_
    simp only [hG'', Function.comp, id, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring
  -- sizes
  have hη0 : ∀ l, 0 ≤ 1 - ψ l := fun l => by linarith [h.le_one l]
  have hη1 : ∀ l, 1 - ψ l ≤ 1 := fun l => by linarith [h.nonneg l]
  have hEquart : ∀ t, E t ≤ Real.exp (-(α / 4) * t ^ 2) := fun t => by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ s ^ 2 / (2 * α) := by positivity
    nlinarith [mul_nonneg hα.le (sq_nonneg t)]
  have hEout : ∀ t, S ≤ |s - α * t| → E t ≤ δ * σ * Real.exp (-(α / 4) * t ^ 2) := by
    intro t ht
    rw [hδ, hσ, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have b1 : S ^ 2 ≤ (s - α * t) ^ 2 := by
      rw [← sq_abs (s - α * t)]; exact pow_le_pow_left₀ hS ht 2
    have b2 : (s - α * t) ^ 2 / (8 * α) ≤ s ^ 2 / (4 * α) + α / 4 * t ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (s ^ 2 / (4 * α) + α / 4 * t ^ 2) * (8 * α) = 2 * s ^ 2 + 2 * (α * t) ^ 2 := by
        field_simp; ring
      rw [this]; nlinarith [sq_nonneg (s + α * t)]
    have b3 : S ^ 2 / (8 * α₁) ≤ (s - α * t) ^ 2 / (8 * α) :=
      div_le_div₀ (sq_nonneg _) b1 (by positivity) (by linarith)
    have b4 : 1 / (4 * α₁) * s ^ 2 ≤ s ^ 2 / (4 * α) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have b5 : s ^ 2 / (2 * α) = 2 * (s ^ 2 / (4 * α)) := by field_simp; ring
    rw [b5]; linarith
  have hy : ∀ t, α * t ^ 2 ≤ 8 * Real.exp (α * t ^ 2 / 8) := fun t => le_eight_mul_exp _
  have hy1 : ∀ t, 1 ≤ Real.exp (α * t ^ 2 / 8) := fun t => Real.one_le_exp (by positivity)
  have hexp : ∀ t, Real.exp (-(α / 4) * t ^ 2) * Real.exp (α * t ^ 2 / 8) ≤
      Real.exp (-(α₀ / 8) * t ^ 2) := fun t => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg t)]
  have ht2 : ∀ t : ℝ, 2 * |t| ≤ 1 + t ^ 2 := fun t => by
    rw [← sq_abs t]; nlinarith [sq_nonneg (|t| - 1)]
  have hP0 : 0 ≤ tailPoly α₁ M := by unfold tailPoly; positivity
  set b : ℝ → ℝ := fun t => tailPoly α₁ M * (δ * σ) * Real.exp (-(α₀ / 8) * t ^ 2) with hb
  have hb0 : ∀ t, 0 ≤ b t := fun t => by positivity
  have hle : ∀ t, |G t| + |G'' t| ≤ b t := by
    intro t
    set l : ℝ := s - α * t with hldef
    rcases lt_or_ge |l| S with hlS | hlS
    · have e1 := h.eq_one l hlS.le
      have e2 := h.deriv_eq_zero hlS
      have : G t = 0 := by simp only [hG]; rw [← hldef, e1]; ring
      have h3 : G'' t = 0 := by simp only [hG'']; rw [← hldef, e1, e2.1, e2.2]; ring
      rw [this, h3]; simpa using hb0 t
    · have hE0 : 0 < E t := Real.exp_pos _
      set y : ℝ := Real.exp (α * t ^ 2 / 8) with hydef
      have c1 : |G t| ≤ E t := by
        simp only [hG]
        rw [abs_mul, abs_of_pos hE0, abs_of_nonneg (hη0 _)]
        exact mul_le_of_le_one_right hE0.le (hη1 _)
      have c2 : |G'' t| ≤ E t * (α ^ 2 * t ^ 2 + α + 2 * α ^ 2 * |t| * M + α ^ 2 * M) := by
        simp only [hG'']
        rw [← hldef, abs_mul, abs_of_pos hE0]
        refine mul_le_mul_of_nonneg_left ?_ hE0.le
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_of_nonneg (hη0 _)]
          refine (mul_le_of_le_one_right (abs_nonneg _) (hη1 _)).trans ?_
          rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg t)]
        · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α ^ 2)]
          exact mul_le_mul_of_nonneg_left (h.deriv_le _) (by positivity)
        · rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
          exact mul_le_mul_of_nonneg_left (h.deriv2_le _) (sq_nonneg α)
      have c3 : 1 + (α ^ 2 * t ^ 2 + α + 2 * α ^ 2 * |t| * M + α ^ 2 * M) ≤ tailPoly α₁ M * y := by
        have d1 := hy t
        have d2 := hy1 t
        rw [← hydef] at d1 d2
        have d3 : 2 * α ^ 2 * |t| * M ≤ α ^ 2 * M + α * M * (8 * y) := by
          have := mul_le_mul_of_nonneg_left (ht2 t) (by positivity : 0 ≤ α ^ 2 * M)
          have := mul_le_mul_of_nonneg_left d1 (by positivity : 0 ≤ α * M)
          nlinarith
        have d4 : α ^ 2 * t ^ 2 ≤ α * (8 * y) := by
          have := mul_le_mul_of_nonneg_left d1 hα.le; nlinarith
        have d5 : 1 + 9 * α + 2 * α ^ 2 * M + 8 * α * M ≤ tailPoly α₁ M := by
          unfold tailPoly
          have := pow_le_pow_left₀ hα.le h1 2
          gcongr
        have d6 : 0 ≤ (1 + α + 2 * α ^ 2 * M) * (y - 1) :=
          mul_nonneg (by positivity) (by linarith)
        have d7 := mul_le_mul_of_nonneg_right d5 (by linarith : 0 ≤ y)
        nlinarith
      calc |G t| + |G'' t|
          ≤ E t * (1 + (α ^ 2 * t ^ 2 + α + 2 * α ^ 2 * |t| * M + α ^ 2 * M)) := by
            rw [mul_add, mul_one]; exact add_le_add c1 c2
        _ ≤ (δ * σ * Real.exp (-(α / 4) * t ^ 2)) * (tailPoly α₁ M * y) :=
            mul_le_mul (hEout t hlS) c3 (by positivity) (by positivity)
        _ = tailPoly α₁ M * (δ * σ) * (Real.exp (-(α / 4) * t ^ 2) * y) := by ring
        _ ≤ b t := mul_le_mul_of_nonneg_left (hexp t) (by positivity)
  have hg8 : Integrable fun t : ℝ => Real.exp (-(α₀ / 8) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hbi : Integrable b := hg8.const_mul _
  have hGi : Integrable G := hbi.mono' (by simp only [hG, hE]; fun_prop)
    (Eventually.of_forall fun t => (le_add_of_nonneg_right (abs_nonneg _)).trans (hle t))
  have hG2i : Integrable G'' := hbi.mono' (by simp only [hG'', hE]; fun_prop)
    (Eventually.of_forall fun t => (le_add_of_nonneg_left (abs_nonneg _)).trans (hle t))
  have hG1i : Integrable G' := by
    refine (hg8.const_mul (α + 8 + α * M)).mono' (by simp only [hG', hE]; fun_prop)
      (Eventually.of_forall fun t => ?_)
    have hE0 : 0 < E t := Real.exp_pos _
    set y : ℝ := Real.exp (α * t ^ 2 / 8) with hydef
    have c1 : |-(α * t) * (1 - ψ (s - α * t)) + α * deriv ψ (s - α * t)| ≤
        (α + 8 + α * M) * y := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hα, abs_of_nonneg (hη0 _)]
      have a1 : α * |t| * (1 - ψ (s - α * t)) ≤ α * |t| :=
        mul_le_of_le_one_right (by positivity) (hη1 _)
      have a2 := mul_le_mul_of_nonneg_left (h.deriv_le (s - α * t)) hα.le
      have a3 := hy t
      have a4 := hy1 t
      rw [← hydef] at a3 a4
      have a5 := mul_le_mul_of_nonneg_left (ht2 t) hα.le
      have a6 : 0 ≤ (α + α * M) * (y - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith [mul_nonneg hα.le (abs_nonneg t)]
    simp only [hG']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE0]
    calc E t * _ ≤ Real.exp (-(α / 4) * t ^ 2) * ((α + 8 + α * M) * y) :=
          mul_le_mul (hEquart t) c1 (abs_nonneg _) (Real.exp_pos _).le
      _ = (α + 8 + α * M) * (Real.exp (-(α / 4) * t ^ 2) * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp t) (by positivity)
  refine (norm_fourier_integral_le hd1 hd2 hGi hG1i hG2i hbi hle m).trans (le_of_eq ?_)
  rw [hb, MeasureTheory.integral_const_mul, integral_gaussian, tailConst]
  ring

/-! ## The symbol -/

/-- Standing hypotheses on the bending `α(θ)`: continuous, `0 < α₀ ≤ α ≤ α₁`. -/
structure BendBounds (α₀ α₁ : ℝ) (α : ℝ → ℝ) : Prop where
  pos : 0 < α₀
  cont : Continuous α
  lo : ∀ θ, α₀ ≤ α θ
  hi : ∀ θ, α θ ≤ α₁

/-- The weight in the straightened slope `s = l + α t`: the exact Gaussian times the cut-off in the
LAUNCH slope `l = s - α t`. -/
def bpWeight (α ψ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp (-(p.2.1 ^ 2 / (2 * α p.1)) - α p.1 / 2 * p.2.2 ^ 2) * ψ (p.2.1 - α p.1 * p.2.2)

/-- The Fourier multiplier. It is complex in general, since `ψ (s - α t)` is not even in `t`. -/
def bpSymbol (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : ℂ :=
  genSymbol (bpWeight α ψ) (anisoDir A) ξ

/-- `1 + |Aᵀ ξ'|² + ξ₃²`, the square of the frequency weight. -/
def freqSq (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : ℝ :=
  1 + (etaX A ξ ^ 2 + etaY A ξ ^ 2) + ξ 2 ^ 2

theorem freqSq_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : 0 < freqSq A ξ := by
  unfold freqSq; positivity

theorem freqSq_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    freqSq A ξ ≤ (1 + frobSq A) * (1 + ‖ξ‖ ^ 2) := by
  have hF : 0 ≤ frobSq A := by unfold frobSq; positivity
  rw [norm_sq_E3, freqSq]
  nlinarith [eta_sq_le A ξ, mul_nonneg hF (sq_nonneg (ξ 2)), sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

/-- Lower constant of the exact Gaussian symbol. -/
def gaussConst (α₀ : ℝ) : ℝ := 2 / (Real.exp 1 * √(1 + 1 / (2 * α₀)))

theorem gaussConst_pos {α₀ : ℝ} (h : 0 < α₀) : 0 < gaussConst α₀ := by
  unfold gaussConst; positivity

namespace BendBounds

variable {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
include hα

theorem pos' (θ : ℝ) : 0 < α θ := hα.pos.trans_le (hα.lo θ)
theorem pos₁ : 0 < α₁ := (hα.pos' 0).trans_le (hα.hi 0)

theorem gauss_le (θ s t : ℝ) : Real.exp (-(s ^ 2 / (2 * α θ)) - α θ / 2 * t ^ 2) ≤
    Real.exp (-(1 / (2 * α₁)) * s ^ 2) * Real.exp (-(α₀ / 2) * t ^ 2) := by
  have h0 := hα.pos' θ
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : 1 / (2 * α₁) * s ^ 2 ≤ s ^ 2 / (2 * α θ) := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hα.hi θ])
  nlinarith [mul_le_mul_of_nonneg_right (hα.lo θ) (sq_nonneg t)]

theorem integrable_gauss : Integrable (fun q : ℝ × ℝ =>
    Real.exp (-(1 / (2 * α₁)) * q.1 ^ 2) * Real.exp (-(α₀ / 2) * q.2 ^ 2)) :=
  (integrable_exp_neg_mul_sq (by have := hα.pos₁; positivity)).mul_prod
    (integrable_exp_neg_mul_sq (by have := hα.pos; positivity))

/-- Integrability on the slope-time plane at one angle, for any bounded continuous factor. -/
theorem integrable_section {χ : ℝ → ℝ} (hχc : Continuous χ) (hχ0 : ∀ l, 0 ≤ χ l)
    (hχ1 : ∀ l, χ l ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    Integrable fun q : ℝ × ℝ => (bpWeight α χ (θ, q) : ℂ) * genPhase (anisoDir A) ξ (θ, q) := by
  refine hα.integrable_gauss.mono' ?_ (Eventually.of_forall fun q => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ ?_)
    · refine Complex.continuous_ofReal.comp ?_
      simp only [bpWeight]; fun_prop
    · exact (continuous_genPhase (continuous_anisoDir A) ξ).comp (by fun_prop)
  · rw [norm_mul, norm_genPhase, mul_one, Complex.norm_real, bpWeight,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hχ0 _))]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (hχ1 _)).trans (hα.gauss_le _ _ _)

theorem continuous_bpWeight (hψ : Continuous ψ) : Continuous (bpWeight α ψ) := by
  have hc := hα.cont
  have h0 : ∀ p : ℝ × ℝ × ℝ, 2 * α p.1 ≠ 0 := fun p => by have := hα.pos' p.1; positivity
  unfold bpWeight
  fun_prop (disch := intro p; exact h0 p)

theorem integrable_bpWeight (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) :
    Integrable (bpWeight α ψ) paramMeasure := by
  have hb := (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) (2 * π))) (1 : ℝ)).mul_prod
    hα.integrable_gauss
  refine hb.mono' (hα.continuous_bpWeight hψ).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [bpWeight, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (h0 _)), one_mul]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (h1 _)).trans (hα.gauss_le _ _ _)

/-- Closed form of the exact Gaussian at one angle. -/
theorem integral_gauss_section (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    ∫ q : ℝ × ℝ, (bpWeight α (fun _ => 1) (θ, q) : ℂ) * genPhase (anisoDir A) ξ (θ, q) =
      ((π / √(1 / 4 + π ^ 2 * ξ 2 ^ 2) * Real.exp (-(π ^ 2 / (2 * α θ *
        (1 / 4 + π ^ 2 * ξ 2 ^ 2))) * etaDir (etaX A ξ) (etaY A ξ) θ ^ 2) : ℝ) : ℂ) := by
  have h0 := hα.pos' θ
  have hpi := Real.pi_pos
  set a := α θ
  set e := etaDir (etaX A ξ) (etaY A ξ) θ with he
  set D : ℝ := 1 / 4 + π ^ 2 * ξ 2 ^ 2 with hD
  have hD0 : 0 < D := by positivity
  rw [Measure.volume_eq_prod, integral_prod _ (hα.integrable_section continuous_const
    (fun _ => zero_le_one) (fun _ => le_rfl) A ξ θ)]
  have h1 : ∀ s : ℝ, ∫ t : ℝ, (bpWeight α (fun _ => 1) (θ, s, t) : ℂ) *
      genPhase (anisoDir A) ξ (θ, s, t) = ((√(π / (a / 2)) * (Real.exp (-(1 / (2 * a)) * s ^ 2) *
        Real.exp (-π ^ 2 * (e + s * ξ 2) ^ 2 / (a / 2))) : ℝ) : ℂ) := by
    intro s
    have hg := gaussian_t_integral (lam := a / 2) (by positivity) (e + s * ξ 2)
    have : ∀ t : ℝ, (bpWeight α (fun _ => 1) (θ, s, t) : ℂ) * genPhase (anisoDir A) ξ (θ, s, t) =
        ((Real.exp (-(1 / (2 * a)) * s ^ 2) : ℝ) : ℂ) * (((Real.exp (-(a / 2) * t ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (t * (e + s * ξ 2 : ℝ)))) := by
      intro t
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      simp only [bpWeight, genPhase, inner_anisoDir, mul_one]
      congr 3
      ring
    simp_rw [this]
    rw [MeasureTheory.integral_const_mul, hg, ← Complex.ofReal_mul]
    congr 1; ring
  simp_rw [h1]
  rw [integral_complex_ofReal, MeasureTheory.integral_const_mul,
    gaussian_s_integral_coef (by positivity) (by positivity)]
  have hpL : 1 / (2 * a) * (a / 2) + π ^ 2 * ξ 2 ^ 2 = D := by
    have : 1 / (2 * a) * (a / 2) = 1 / 4 := by field_simp; norm_num
    rw [this]
  rw [hpL, ← mul_assoc, ← Real.sqrt_mul (by positivity),
    show π / (a / 2) * (π * (a / 2) / D) = π ^ 2 / D by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le]
  congr 3
  field_simp

/-- The removed tail at one angle. -/
theorem norm_tail_section_le (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    ‖∫ q : ℝ × ℝ, (bpWeight α (fun l => 1 - ψ l) (θ, q) : ℂ) * genPhase (anisoDir A) ξ (θ, q)‖ ≤
      tailConst α₀ α₁ S M *
        ∫ s : ℝ, decayProfile (1 / (4 * α₁)) (etaX A ξ) (etaY A ξ) (ξ 2) (θ, s) := by
  have h1 := hα.pos₁
  have hsec := hα.integrable_section (χ := fun l => 1 - ψ l)
    (continuous_const.sub h.smooth.continuous) (fun l => by linarith [h.le_one l])
    (fun l => by linarith [h.nonneg l]) A ξ θ
  rw [Measure.volume_eq_prod, integral_prod _ hsec, ← MeasureTheory.integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun s => ?_)
  · refine Integrable.const_mul ?_ _
    refine (integrable_exp_neg_mul_sq (b := 1 / (4 * α₁)) (by positivity)).mono' ?_
      (Eventually.of_forall fun s => ?_)
    · unfold decayProfile
      exact (Continuous.div (by fun_prop) (by fun_prop)
        fun q => by positivity).aestronglyMeasurable
    · unfold decayProfile
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (Real.exp_pos _).le (by
        linarith [sq_nonneg (2 * π * (etaDir (etaX A ξ) (etaY A ξ) θ + s * ξ 2))])
  · have := norm_tail_integral_le h hS hα.pos (hα.lo θ) (hα.hi θ) s
      (etaDir (etaX A ξ) (etaY A ξ) θ + s * ξ 2)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [bpWeight, genPhase, inner_anisoDir, etaDir]

/-- The symbol is the exact Gaussian one up to a small multiple of `1 / √(freqSq)`. -/
theorem norm_bpSymbol_sub_le (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    ‖bpSymbol α ψ A ξ - ((∫ θ in (0 : ℝ)..(2 * π), π / √(1 / 4 + π ^ 2 * ξ 2 ^ 2) *
        Real.exp (-(π ^ 2 / (2 * α θ * (1 / 4 + π ^ 2 * ξ 2 ^ 2))) *
          etaDir (etaX A ξ) (etaY A ξ) θ ^ 2) : ℝ) : ℂ)‖ ≤
      tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) / √(freqSq A ξ) := by
  have h1 := hα.pos₁
  have hψc := h.smooth.continuous
  have hη0 : ∀ l, 0 ≤ 1 - ψ l := fun l => by linarith [h.le_one l]
  have hη1 : ∀ l, 1 - ψ l ≤ 1 := fun l => by linarith [h.nonneg l]
  have hall : ∀ {χ : ℝ → ℝ}, Continuous χ → (∀ l, 0 ≤ χ l) → (∀ l, χ l ≤ 1) →
      Integrable (fun p => (bpWeight α χ p : ℂ) * genPhase (anisoDir A) ξ p) paramMeasure :=
    fun hc h0 h1 => integrable_genWeight_phase
      (fun p => mul_nonneg (Real.exp_pos _).le (h0 _)) (hα.continuous_bpWeight hc)
      (hα.integrable_bpWeight hc h0 h1) (continuous_anisoDir A) ξ
  have hi1 := hall (χ := fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have hi2 := hall (χ := fun l => 1 - ψ l) (continuous_const.sub hψc) hη0 hη1
  have hsplit : bpSymbol α ψ A ξ =
      genSymbol (bpWeight α fun _ => 1) (anisoDir A) ξ -
        genSymbol (bpWeight α fun l => 1 - ψ l) (anisoDir A) ξ := by
    unfold bpSymbol genSymbol
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [bpWeight]; push_cast; ring
  have hg : genSymbol (bpWeight α fun _ => 1) (anisoDir A) ξ =
      ((∫ θ in (0 : ℝ)..(2 * π), π / √(1 / 4 + π ^ 2 * ξ 2 ^ 2) *
        Real.exp (-(π ^ 2 / (2 * α θ * (1 / 4 + π ^ 2 * ξ 2 ^ 2))) *
          etaDir (etaX A ξ) (etaY A ξ) θ ^ 2) : ℝ) : ℂ) := by
    unfold genSymbol paramMeasure at *
    rw [integral_prod _ hi1]
    simp_rw [hα.integral_gauss_section A ξ]
    rw [integral_complex_ofReal, intervalIntegral.integral_of_le (by positivity)]
  rw [hsplit, hg, sub_sub_cancel_left, norm_neg]
  have hdi := integrable_decayProfile (p := 1 / (4 * α₁)) (by positivity)
    (etaX A ξ) (etaY A ξ) (ξ 2)
  unfold genSymbol paramMeasure at *
  rw [integral_prod _ hi2]
  refine (norm_integral_le_of_norm_le (hdi.integral_prod_left.const_mul (tailConst α₀ α₁ S M))
    (Eventually.of_forall fun θ => hα.norm_tail_section_le h hS A ξ θ)).trans ?_
  have hT : 0 ≤ tailConst α₀ α₁ S M := by
    have := h.M_nonneg; unfold tailConst tailPoly; positivity
  rw [MeasureTheory.integral_const_mul, ← integral_prod _ hdi, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (integral_decayProfile_le (by positivity) _ _ _) hT

/-- Two-sided bound for the exact Gaussian symbol. -/
theorem gauss_symbol_bounds (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    gaussConst α₀ / √(freqSq A ξ) ≤
      ∫ θ in (0 : ℝ)..(2 * π), π / √(1 / 4 + π ^ 2 * ξ 2 ^ 2) *
        Real.exp (-(π ^ 2 / (2 * α θ * (1 / 4 + π ^ 2 * ξ 2 ^ 2))) *
          etaDir (etaX A ξ) (etaY A ξ) θ ^ 2) ∧
    ∫ θ in (0 : ℝ)..(2 * π), π / √(1 / 4 + π ^ 2 * ξ 2 ^ 2) *
        Real.exp (-(π ^ 2 / (2 * α θ * (1 / 4 + π ^ 2 * ξ 2 ^ 2))) *
          etaDir (etaX A ξ) (etaY A ξ) θ ^ 2) ≤
      3 * π ^ 2 * √(4 + 2 * α₁) / √(freqSq A ξ) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have ha0 := hα.pos
  have ha1 := hα.pos₁
  set D : ℝ := 1 / 4 + π ^ 2 * ξ 2 ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set x := etaX A ξ
  set y := etaY A ξ
  have hr0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hQ : freqSq A ξ = 1 + (x ^ 2 + y ^ 2) + ξ 2 ^ 2 := rfl
  have hQ0 := freqSq_pos A ξ
  have hc := hα.cont
  have hne : ∀ θ, 2 * α θ * D ≠ 0 := fun θ => by have := hα.pos' θ; positivity
  have hcont : Continuous fun θ => Real.exp (-(π ^ 2 / (2 * α θ * D)) * etaDir x y θ ^ 2) := by
    fun_prop (disch := intro θ; exact hne θ)
  have hcB : ∀ B : ℝ, Continuous fun θ => Real.exp (-B * etaDir x y θ ^ 2) := fun B => by fun_prop
  rw [intervalIntegral.integral_const_mul]
  constructor
  · set B : ℝ := π ^ 2 / (2 * α₀ * D) with hB
    have hB0 : 0 ≤ B := by positivity
    have hlow : 2 / (Real.exp 1 * √(1 + B * (x ^ 2 + y ^ 2))) ≤
        ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-(π ^ 2 / (2 * α θ * D)) * etaDir x y θ ^ 2) := by
      refine (angular_gaussian_rotated_lower hB0 x y).trans ?_
      refine intervalIntegral.integral_mono_on (by positivity)
        ((hcB B).intervalIntegrable (μ := volume) _ _)
        (hcont.intervalIntegrable (μ := volume) _ _) fun θ _ => Real.exp_le_exp.2 ?_
      have : π ^ 2 / (2 * α θ * D) ≤ B :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          have := hα.lo θ; gcongr)
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (etaDir x y θ))
      unfold etaDir at this ⊢
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    have hs : √D * √(1 + B * (x ^ 2 + y ^ 2)) ≤ π * (√(1 + 1 / (2 * α₀)) * √(freqSq A ξ)) := by
      rw [← Real.sqrt_mul hD0.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have e : D * (1 + B * (x ^ 2 + y ^ 2)) = D + π ^ 2 * (1 / (2 * α₀) * (x ^ 2 + y ^ 2)) := by
        rw [hB]; field_simp
      have hk : 0 < 1 / (2 * α₀) := by positivity
      rw [e, hQ, hD]
      have : 1 / 4 ≤ π ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg π) (mul_nonneg hk.le (sq_nonneg (ξ 2))),
        mul_nonneg (sq_nonneg π) hr0, mul_nonneg (sq_nonneg π) hk.le]
    have h1 : 0 < √D := Real.sqrt_pos.2 hD0
    have h2 : 0 < √(1 + B * (x ^ 2 + y ^ 2)) := Real.sqrt_pos.2 (by positivity)
    have h3 : 0 < √(freqSq A ξ) := Real.sqrt_pos.2 hQ0
    calc gaussConst α₀ / √(freqSq A ξ)
        = 2 * π / (Real.exp 1 * (π * (√(1 + 1 / (2 * α₀)) * √(freqSq A ξ)))) := by
          unfold gaussConst; field_simp
      _ ≤ 2 * π / (Real.exp 1 * (√D * √(1 + B * (x ^ 2 + y ^ 2)))) := by gcongr
      _ = _ := by field_simp
  · set B : ℝ := π ^ 2 / (2 * α₁ * D) with hB
    have hB0 : 0 ≤ B := by positivity
    have hup : ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-(π ^ 2 / (2 * α θ * D)) * etaDir x y θ ^ 2) ≤
        3 * π / √(1 + B * (x ^ 2 + y ^ 2)) := by
      refine le_trans ?_ (angular_upper hB0 x y)
      refine intervalIntegral.integral_mono_on (by positivity)
        (hcont.intervalIntegrable (μ := volume) _ _)
        ((hcB B).intervalIntegrable (μ := volume) _ _) fun θ _ => Real.exp_le_exp.2 ?_
      have : B ≤ π ^ 2 / (2 * α θ * D) :=
        div_le_div_of_nonneg_left (by positivity) (by have := hα.pos' θ; positivity) (by
          have := hα.hi θ; gcongr)
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (etaDir x y θ))
      linarith
    refine (mul_le_mul_of_nonneg_left hup (by positivity)).trans ?_
    have hs : √(freqSq A ξ) ≤ √(4 + 2 * α₁) * (√D * √(1 + B * (x ^ 2 + y ^ 2))) := by
      rw [← Real.sqrt_mul hD0.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have e : D * (1 + B * (x ^ 2 + y ^ 2)) = D + π ^ 2 * (x ^ 2 + y ^ 2) / (2 * α₁) := by
        rw [hB]; field_simp
      have e2 : (4 + 2 * α₁) * (π ^ 2 * (x ^ 2 + y ^ 2) / (2 * α₁)) =
          π ^ 2 * (x ^ 2 + y ^ 2) + 4 * (π ^ 2 * (x ^ 2 + y ^ 2) / (2 * α₁)) := by
        field_simp; ring
      have h4 : 0 ≤ π ^ 2 * (x ^ 2 + y ^ 2) / (2 * α₁) := by positivity
      have hp1 : 1 ≤ π ^ 2 := by nlinarith
      rw [e, mul_add, e2, hQ, hD]
      nlinarith [mul_nonneg (by linarith : 0 ≤ π ^ 2 - 1) hr0,
        mul_nonneg (by linarith : 0 ≤ π ^ 2 - 1) (sq_nonneg (ξ 2)),
        mul_nonneg ha1.le (mul_nonneg (sq_nonneg π) (sq_nonneg (ξ 2)))]
    have h1 : 0 < √D := Real.sqrt_pos.2 hD0
    have h2 : 0 < √(1 + B * (x ^ 2 + y ^ 2)) := Real.sqrt_pos.2 (by positivity)
    have h3 : 0 < √(freqSq A ξ) := Real.sqrt_pos.2 hQ0
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h3]
    calc π * (3 * π) * √(freqSq A ξ)
        ≤ π * (3 * π) * (√(4 + 2 * α₁) * (√D * √(1 + B * (x ^ 2 + y ^ 2)))) := by gcongr
      _ = _ := by ring

/-- **Ellipticity of order `-1` with the cut-off in the launch slope.** If the tail constant is at
most half of the Gaussian constant, the real part of the symbol is at least the other half. -/
theorem bpSymbol_re_lower (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    gaussConst α₀ / 2 / √(freqSq A ξ) ≤ (bpSymbol α ψ A ξ).re := by
  have h1 := (Complex.abs_re_le_norm _).trans (hα.norm_bpSymbol_sub_le h hS A ξ)
  have h2 := (hα.gauss_symbol_bounds A ξ).1
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  have h3 := (abs_le.1 h1).1
  have h4 := div_le_div_of_nonneg_right hsmall (Real.sqrt_nonneg (freqSq A ξ))
  have h5 : gaussConst α₀ / √(freqSq A ξ) = gaussConst α₀ / 2 / √(freqSq A ξ) +
    gaussConst α₀ / 2 / √(freqSq A ξ) := by ring
  linarith

/-- The matching upper bound of order `-1`, for every radius `S ≥ 0`. -/
theorem norm_bpSymbol_le (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    ‖bpSymbol α ψ A ξ‖ ≤ (3 * π ^ 2 * √(4 + 2 * α₁) +
      tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁))) / √(freqSq A ξ) := by
  have h1 := hα.norm_bpSymbol_sub_le h hS A ξ
  have h2 := hα.gauss_symbol_bounds A ξ
  have h3 := (norm_sub_norm_le _ _).trans h1
  rw [Complex.norm_real, Real.norm_of_nonneg
    ((div_nonneg (gaussConst_pos hα.pos).le (Real.sqrt_nonneg _)).trans h2.1)] at h3
  rw [add_div]; linarith [h2.2]

end BendBounds

/-! ## The operator in launch variables -/

/-- The frozen curve launched from `0` with horizontal direction `θ` and slope `l`, bent upwards by
`α(θ) t²`: `(t A (cos θ, sin θ), l t + α(θ) t²)`. -/
def bentCurve (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ × ℝ) : E3 :=
  !₂[p.2.2 * (A 0 0 * Real.cos p.1 + A 0 1 * Real.sin p.1),
    p.2.2 * (A 1 0 * Real.cos p.1 + A 1 1 * Real.sin p.1), p.2.1 * p.2.2 + α p.1 * p.2.2 ^ 2]

/-- **The frozen conjugated normal operator, in launch variables.** The launch weight
`e^{-l²/(2 α(θ))} ψ(l)` depends only on the launch `(θ, l)`, so the operator is made of ray
integrals; `e^{-(l t + α(θ) t²)}` is the conjugation factor `e^{-(change of depth)}`. -/
def launchOp (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (f : E3 → ℂ) (z : E3) : ℂ :=
  ∫ p, ((Real.exp (-(p.2.1 ^ 2 / (2 * α p.1))) * ψ p.2.1 *
    Real.exp (-(p.2.1 * p.2.2 + α p.1 * p.2.2 ^ 2)) : ℝ) : ℂ) * f (z + bentCurve α A p)
    ∂paramMeasure

/-- The change of variables `l ↦ s = l + α(θ) t`. -/
def straighten (α : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1 + α p.1 * p.2.2, p.2.2)

theorem measurePreserving_straighten {α : ℝ → ℝ} (hα : Continuous α) :
    MeasurePreserving (straighten α) paramMeasure paramMeasure := by
  have h1 : ∀ a : ℝ, MeasurePreserving (fun q : ℝ × ℝ => (q.1 + a * q.2, q.2))
      (volume.prod volume) (volume.prod volume) := by
    intro a
    have h2 : MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.2 + a * q.1))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id (volume : Measure ℝ)).skew_product
        (g := fun t l => l + a * t) (by fun_prop)
        (Eventually.of_forall fun t => map_add_right_eq_self volume (a * t))
    exact (Measure.measurePreserving_swap.comp h2).comp Measure.measurePreserving_swap
  exact (MeasurePreserving.id _).skew_product (g := fun θ (q : ℝ × ℝ) => (q.1 + α θ * q.2, q.2))
    (by fun_prop) (Eventually.of_forall fun θ => (h1 (α θ)).map_eq)

/-- **Straightening.** With this Gaussian the cross term disappears, and the operator is the line
family with weight `bpWeight`. -/
theorem launchOp_eq_genOp {α₀ α₁ : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {f : E3 → ℂ} (hf : Continuous f) (z : E3) :
    launchOp α ψ A f z = genOp (bpWeight α ψ) (anisoDir A) f z := by
  have hm := measurePreserving_straighten hα.cont
  have hF : Continuous fun p : ℝ × ℝ × ℝ =>
      (bpWeight α ψ p : ℂ) * f (z + p.2.2 • anisoDir A p.1 p.2.1) := by
    have hD : Continuous fun p : ℝ × ℝ × ℝ => anisoDir A p.1 p.2.1 :=
      (continuous_anisoDir A).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
    exact (Complex.continuous_ofReal.comp (hα.continuous_bpWeight hψ)).mul
      (hf.comp (continuous_const.add ((continuous_snd.comp continuous_snd).smul hD)))
  have key := integral_map (μ := paramMeasure) hm.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hm.map_eq] at key
  unfold launchOp genOp
  rw [key]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have h0 := hα.pos' p.1
  simp only [bpWeight, straighten]
  have e1 : p.2.1 + α p.1 * p.2.2 - α p.1 * p.2.2 = p.2.1 := by ring
  have e2 : Real.exp (-((p.2.1 + α p.1 * p.2.2) ^ 2 / (2 * α p.1)) - α p.1 / 2 * p.2.2 ^ 2) =
      Real.exp (-(p.2.1 ^ 2 / (2 * α p.1))) *
        Real.exp (-(p.2.1 * p.2.2 + α p.1 * p.2.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have e3 : bentCurve α A p = p.2.2 • anisoDir A p.1 (p.2.1 + α p.1 * p.2.2) := by
    ext i; fin_cases i <;> simp [bentCurve, anisoDir]; ring
  rw [e1, e2, e3]
  congr 2; ring

/-- **Plancherel form:** `⟨f, N f⟩ = ∫ σ(ξ) ‖𝓕 f ξ‖² dξ`. -/
theorem launchOp_quadratic_form {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    Integrable (fun ξ => bpSymbol α ψ A ξ * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) ∧
      ∫ z, conj (f z) * launchOp α ψ A f z =
        ∫ ξ, bpSymbol α ψ A ξ * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hc := h.smooth.continuous
  have h0 : ∀ p, 0 ≤ bpWeight α ψ p := fun p => mul_nonneg (Real.exp_pos _).le (h.nonneg _)
  have hi := hα.integrable_bpWeight hc h.nonneg h.le_one
  refine ⟨integrable_genSymbol_mul h0 (hα.continuous_bpWeight hc) hi (continuous_anisoDir A) f, ?_⟩
  simp_rw [launchOp_eq_genOp hα hc A f.continuous]
  exact gen_quadratic_form_eq h0 (hα.continuous_bpWeight hc) hi (continuous_anisoDir A) f

/-- **Frozen ellipticity with a cut-off that ray data allow.** For every Schwartz `f`,
`Re ⟨f, N f⟩ ≥ c ∫ ‖𝓕 f‖² / √(1 + ‖ξ‖²)`, with `c` depending only on `α₀` and `A`. -/
theorem launchOp_elliptic {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    gaussConst α₀ / 2 / √(1 + frobSq A) * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α ψ A f z).re := by
  obtain ⟨hi, he⟩ := launchOp_quadratic_form hα h A f
  have hF : 0 ≤ frobSq A := by unfold frobSq; positivity
  have hg := gaussConst_pos hα.pos
  rw [he, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi,
    ← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity)
    (Complex.reCLM.integrable_comp hi) (Eventually.of_forall fun ξ => ?_)
  simp only [Complex.reCLM_apply, Complex.re_mul_ofReal]
  have h1 := hα.bpSymbol_re_lower h hS hsmall A ξ
  have h2 : gaussConst α₀ / 2 / (√(1 + frobSq A) * √(1 + ‖ξ‖ ^ 2)) ≤
      gaussConst α₀ / 2 / √(freqSq A ξ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (freqSq_pos A ξ))
      (Real.sqrt_le_sqrt (freqSq_le A ξ))
  calc gaussConst α₀ / 2 / √(1 + frobSq A) * (‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2))
      = gaussConst α₀ / 2 / (√(1 + frobSq A) * √(1 + ‖ξ‖ ^ 2)) * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans h1) (sq_nonneg _)

/-! ## Compactly supported cut-offs exist -/

/-- One constant `M` serves the dilates of a fixed bump for all radii `S ≥ 1`. -/
theorem exists_slopeCutoff : ∃ M : ℝ, ∀ S : ℝ, 1 ≤ S → ∃ ψ : ℝ → ℝ, SlopeCutoff S M ψ ∧
    ContDiff ℝ ∞ ψ ∧ ∀ l, 2 * S ≤ |l| → ψ l = 0 := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hB : ContDiff ℝ ∞ B := B.contDiff
  have hB1 : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hB2 : ContDiff ℝ ∞ (deriv (deriv B)) := (contDiff_infty_iff_deriv.1 hB1).2
  obtain ⟨M₁, h1⟩ := B.hasCompactSupport.deriv.exists_bound_of_continuous hB1.continuous
  obtain ⟨M₂, h2⟩ := B.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hB2.continuous
  refine ⟨max M₁ M₂, fun S hS => ⟨fun l => B (S⁻¹ * l), ?_, hB.comp (by fun_prop), ?_⟩⟩
  · have hS0 : 0 < S := by linarith
    have hi0 : 0 ≤ S⁻¹ := by positivity
    have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS
    have hd : deriv (fun l => B (S⁻¹ * l)) = fun l => S⁻¹ * deriv B (S⁻¹ * l) := by
      funext l; simpa using deriv_comp_mul_left S⁻¹ B l
    have hd2 : deriv (fun l => S⁻¹ * deriv B (S⁻¹ * l)) =
        fun l => S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l)) := by
      funext l
      rw [deriv_const_mul_field, deriv_comp_mul_left S⁻¹ (deriv B) l, smul_eq_mul]
    refine ⟨contDiff_infty.1 (hB.comp (by fun_prop)) 2, fun l => B.nonneg,
      fun l => B.le_one, fun l hl => ?_, fun l => ?_, fun l => ?_⟩
    · refine B.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_nonneg hi0]
      change S⁻¹ * |l| ≤ 1
      rw [inv_mul_le_iff₀ hS0]; linarith
    · rw [hd, abs_mul, abs_of_nonneg hi0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hi1).trans ((h1 _).trans (le_max_left _ _))
    · rw [hd, hd2, abs_mul, abs_mul, abs_of_nonneg hi0]
      refine (mul_le_of_le_one_left (by positivity) hi1).trans ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) hi1).trans ((h2 _).trans (le_max_right _ _))
  · intro l hl
    have hS0 : 0 < S := by linarith
    refine B.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    change 2 ≤ S⁻¹ * |l|
    rw [le_inv_mul_iff₀ hS0]; linarith

/-- **Headline.** For all bendings with `α₀ ≤ α ≤ α₁` and all large radii `S` there is ONE
`C_c^∞` launch cut-off `ψ`, equal to `1` on `[-S, S]` and `0` off `(-2S, 2S)`, for which the frozen
operator is elliptic of order `-1` for every frame `A`. -/
theorem exists_launch_cutoff_elliptic {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)),
        gaussConst α₀ / 2 / √(1 + frobSq A) * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
          (∫ z, conj (f z) * launchOp α ψ A f z).re := by
  have hα₁ : 0 < α₁ := hα₀.trans_le h01
  obtain ⟨M, hM⟩ := exists_slopeCutoff
  have hlim : Tendsto (fun S => tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ => S ^ 2 / (8 * α₁)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (tailPoly α₁ M * √(π / (α₀ / 8)))
    simpa [tailConst, Function.comp_def] using h2.mul_const (decayConst (1 / (4 * α₁)))
  have hev := (hlim.eventually (ge_mem_nhds (half_pos (gaussConst_pos hα₀)))).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 hev
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨hsmall, hS1⟩ := hS₀ S hS
  obtain ⟨ψ, hψ, hs, h0⟩ := hM S hS1
  exact ⟨ψ, hs, fun l => ⟨hψ.nonneg l, hψ.le_one l⟩, hψ.eq_one, h0, fun α hα A f =>
    launchOp_elliptic hα hψ (by linarith) hsmall A f⟩

end MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
