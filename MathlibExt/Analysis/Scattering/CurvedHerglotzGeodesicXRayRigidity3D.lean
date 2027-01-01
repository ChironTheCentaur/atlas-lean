/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

/-!
# Curved-Metric 3D Herglotz Geodesic X-Ray Rigidity

Proves coordinate-free **geodesic X-ray injectivity for arbitrary (also non-radial) functions on a
radial metric**, on arbitrary-amplitude (non-near-flat) `C²` Herglotz radial balls
`(B_R, n₀(‖x‖)² |dx|²)`: any continuous function
`f : EuclideanSpace ℝ (Fin 3) → ℝ` whose Riemannian arc-length integral
`∫₀¹ f(c.γ t) n₀(‖c.γ t‖) ‖c.γ' t‖ dt` vanishes along every minimizing `C¹` boundary-to-boundary
curve `c` in `(B_R, n₀(‖x‖)² |dx|²)` must vanish identically on `Metric.closedBall 0 R`.

## Proof strategy (Fourier–Abel–Volterra with square-root algebraic cancellation)

1. **Plane-slice Fourier decoupling:** On any 2D equatorial plane `span {e₁, e₂}`, explicit rotated
   Clairaut minimizing geodesics `γ_{p, φ₀}` yield the even-symmetric angular ray integral; taking
   cosine/sine Fourier modes `a_k(r), b_k(r)` in `φ₀ ∈ [0, 2π]` cancels the `± sin(k ψ)` cross terms
   and yields the real Abel–Volterra equation
   `∫_p^P (cos(k Ψ(p, u)) / √(u² - p²)) H(u) du = 0` for `u = ρ(r) ∈ [ε, P]`.
2. **Smooth kernel factorization:** Substituting `w = √(p² cos²β + u² sin²β)` expresses
   `Ψ(p, u) = √(u² - p²) B(p, u)` with `B(p, u)` uniformly bounded and Lipschitz on `[ε, P]²`.
   Applying the Abel transform `∫_s^P (2p / √(p² - s²)) (·) dp` via Fubini and
   `p = √(s² cos²α + u² sin²α)`
   yields `∫_s^P A_k(s, u) H(u) du = 0` with `A_k(s, s) = 1` and
   `A_k(s, u) = (2/π) ∫₀^{π/2} cos(k √(u² - s²) cos α · B(p(s, u, α), u)) dα`.
3. **Derivative-free Lipschitz Volterra–Gronwall inversion:** The elementary identity
   `|cos x - cos y| ≤ (1/2) |x² - y²|` eliminates the square root `√(u² - s²)` algebraically,
   proving `s ↦ A_k(s, u)` is uniformly `M_k`-Lipschitz on `[ε, u]` with zero differentiation under
   the integral sign. Difference quotients give `|H(s)| ≤ M_k ∫_s^P |H(u)| du`, whence Gronwall's
   inequality forces `H ≡ 0` on `[ε, P]` for every `ε > 0`.
4. **Parseval & 3D closure:** Vanishing of all `a_k(r), b_k(r)` forces `f = 0` on every circle of
   radius `r ∈ (0, R]` via `tsum_sq_fourierCoeffOn`, hence on every 2D equatorial disk, hence on
   the entire 3D closed ball `B_R` (including `0` by continuity).

## References

* V. G. Romanov, *Integral Geometry and Inverse Problems for Hyperbolic Equations*, Springer,
  1974.
* N. L. Gerver, V. M. Markushevich, *Determination of a seismic wave velocity from the travel-time
  curve*, Geophys. J. R. astr. Soc. 11 (1966), 165–173.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

/-! ## Section 1: Elementary cosine-difference & square-root-mix Lipschitz bounds -/

/-- Algebraic square-root cancellation inequality: `|cos x - cos y| ≤ (1/2) |x² - y²|`. -/
theorem abs_cos_sub_cos_le_half_sq (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ (1 / 2 : ℝ) * |x ^ 2 - y ^ 2| := by
  rw [Real.cos_sub_cos]
  have h1 : |-2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2)| =
      2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by
    rw [abs_mul, abs_mul]; norm_num
  rw [h1]
  have hs1 : |Real.sin ((x + y) / 2)| ≤ |(x + y) / 2| := Real.abs_sin_le_abs
  have hs2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have hprod : 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| ≤
      2 * |(x + y) / 2| * |(x - y) / 2| := by
    have hmul := mul_le_mul hs1 hs2 (abs_nonneg _) (abs_nonneg _)
    linarith
  refine hprod.trans ?_
  have hr : 2 * |(x + y) / 2| * |(x - y) / 2| = (1 / 2 : ℝ) * |x ^ 2 - y ^ 2| := by
    rw [abs_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring,
      abs_mul]
    ring
  exact hr.le

/-- Weighted Pythagorean blend `√(a² cos²θ + b² sin²θ)`. -/
def sqrtMix (a b θ : ℝ) : ℝ :=
  √(a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2)

theorem sqrtMix_nonneg (a b θ : ℝ) : 0 ≤ sqrtMix a b θ := sqrt_nonneg _

theorem continuous_sqrtMix (a b : ℝ) : Continuous (sqrtMix a b) :=
  ((continuous_const.mul (Real.continuous_cos.pow 2)).add
    (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt

theorem sqrtMix_sq {a b θ : ℝ} :
    sqrtMix a b θ ^ 2 = a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
  unfold sqrtMix
  exact sq_sqrt (by positivity)

theorem le_sqrtMix {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ≤ sqrtMix a b θ := by
  have hsq : a ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
    have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.sin θ)]
  exact le_sqrt_of_sq_le hsq

theorem sqrtMix_le {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : sqrtMix a b θ ≤ b := by
  have hsq : a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 ≤ b ^ 2 := by
    have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ)]
  exact sqrt_le_iff.2 ⟨ha.trans hab, hsq⟩

theorem abs_sqrtMix_sub_le {a₁ a₂ b θ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : a₁ ≤ b) (hb₂ : a₂ ≤ b) :
    |sqrtMix a₁ b θ - sqrtMix a₂ b θ| ≤ |a₁ - a₂| := by
  have hw₁ : a₁ ≤ sqrtMix a₁ b θ := le_sqrtMix ha₁.le hb₁
  have hw₂ : a₂ ≤ sqrtMix a₂ b θ := le_sqrtMix ha₂.le hb₂
  have hsum_pos : 0 < sqrtMix a₁ b θ + sqrtMix a₂ b θ := by linarith
  have hdiff : (sqrtMix a₁ b θ - sqrtMix a₂ b θ) * (sqrtMix a₁ b θ + sqrtMix a₂ b θ) =
      (a₁ - a₂) * (a₁ + a₂) * Real.cos θ ^ 2 := by
    have h1 := sqrtMix_sq (a := a₁) (b := b) (θ := θ)
    have h2 := sqrtMix_sq (a := a₂) (b := b) (θ := θ)
    nlinarith
  have hprod : |sqrtMix a₁ b θ - sqrtMix a₂ b θ| * (sqrtMix a₁ b θ + sqrtMix a₂ b θ) ≤
      |a₁ - a₂| * (sqrtMix a₁ b θ + sqrtMix a₂ b θ) := by
    calc |sqrtMix a₁ b θ - sqrtMix a₂ b θ| * (sqrtMix a₁ b θ + sqrtMix a₂ b θ)
        = |(sqrtMix a₁ b θ - sqrtMix a₂ b θ) * (sqrtMix a₁ b θ + sqrtMix a₂ b θ)| := by
          rw [abs_mul, abs_of_pos hsum_pos]
      _ = |(a₁ - a₂) * (a₁ + a₂) * Real.cos θ ^ 2| := by rw [hdiff]
      _ = |a₁ - a₂| * (a₁ + a₂) * Real.cos θ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < a₁ + a₂),
            abs_of_nonneg (sq_nonneg (Real.cos θ))]
      _ ≤ |a₁ - a₂| * (a₁ + a₂) * 1 := by
          have hc : Real.cos θ ^ 2 ≤ 1 := by
            have := Real.sin_sq_add_cos_sq θ; nlinarith [sq_nonneg (Real.sin θ)]
          exact mul_le_mul_of_nonneg_left hc (by positivity)
      _ = |a₁ - a₂| * (a₁ + a₂) := mul_one _
      _ ≤ |a₁ - a₂| * (sqrtMix a₁ b θ + sqrtMix a₂ b θ) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  exact le_of_mul_le_mul_right hprod hsum_pos

/-! ## Section 2: Circle Fourier uniqueness via Parseval -/

/-- A continuous function on `[0, 2π]` whose cosine and sine Fourier integrals all vanish is
identically zero on `[0, 2π]`. -/
theorem eq_zero_of_fourier_cos_sin_eq_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 (2 * π)))
    (hcos : ∀ k : ℕ, ∫ φ in (0 : ℝ)..2 * π, g φ * Real.cos (k * φ) = 0)
    (hsin : ∀ k : ℕ, ∫ φ in (0 : ℝ)..2 * π, g φ * Real.sin (k * φ) = 0) :
    ∀ φ ∈ Icc (0 : ℝ) (2 * π), g φ = 0 := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let f : ℝ → ℂ := fun φ => (g φ : ℂ)
  have hf_cont : ContinuousOn f (Icc 0 (2 * π)) :=
    Complex.continuous_ofReal.continuousOn.comp hg (mapsTo_univ _ _)
  have hcoeff : ∀ n : ℤ, fourierCoeffOn h2pi f n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral, sub_zero]
    suffices hint : ∫ x in (0 : ℝ)..2 * π,
        fourier (-n) (x : AddCircle (2 * π)) • f x = 0 by
      rw [hint, smul_zero]
    have hrew : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * π)) • f x =
        ((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
      intro x
      rw [fourier_coe_apply, smul_eq_mul]
      have harg : (2 * ↑π * Complex.I * ↑(-n) * ↑x / ↑(2 * π) : ℂ) =
          ↑(-((n : ℝ) * x)) * Complex.I := by
        have hpi : (2 * (π : ℂ)) ≠ 0 := by
          norm_cast; exact h2pi.ne'
        push_cast
        field_simp [hpi]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      simp only [f, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    simp_rw [hrew]
    have hi1 : IntervalIntegrable (fun x => ((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ))
        volume 0 (2 * π) :=
      (Complex.continuous_ofReal.continuousOn.comp
        (hg.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
        (mapsTo_univ _ _)).intervalIntegrable_of_Icc h2pi.le
    have hi2 : IntervalIntegrable
        (fun x => Complex.I * ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (hg.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
        (mapsTo_univ _ _)).intervalIntegrable_of_Icc h2pi.le).const_mul Complex.I
    have hre1 : (∫ x in (0 : ℝ)..2 * π, ((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)) =
        ((∫ x in (0 : ℝ)..2 * π, g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_of_le h2pi.le]
      exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (((hg.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
          |>.intervalIntegrable_of_Icc (μ := volume) h2pi.le).1)
    have hre2 : (∫ x in (0 : ℝ)..2 * π, ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) =
        ((∫ x in (0 : ℝ)..2 * π, g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_of_le h2pi.le]
      exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (((hg.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
          |>.intervalIntegrable_of_Icc (μ := volume) h2pi.le).1)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hre1, hre2]
    have hncos : ∫ x in (0 : ℝ)..2 * π, g x * Real.cos ((n : ℝ) * x) = 0 := by
      rcases Int.natAbs_eq n with hn | hn
      · rw [hn]; simpa using hcos n.natAbs
      · rw [hn]
        simpa [Real.cos_neg] using hcos n.natAbs
    have hnsin : ∫ x in (0 : ℝ)..2 * π, g x * Real.sin ((n : ℝ) * x) = 0 := by
      rcases Int.natAbs_eq n with hn | hn
      · rw [hn]; simpa using hsin n.natAbs
      · rw [hn]
        have h1 : (fun x => g x * Real.sin ((-(n.natAbs : ℝ)) * x)) =
            fun x => -(g x * Real.sin ((n.natAbs : ℝ) * x)) := by
          ext x; rw [neg_mul, Real.sin_neg, mul_neg]
        simpa [h1, intervalIntegral.integral_neg] using congrArg Neg.neg (hsin n.natAbs)
    rw [hncos, hnsin]
    simp
  have hL2 : MemLp f 2 (volume.restrict (Ioc 0 (2 * π))) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    refine MemLp.of_bound (hf_cont.mono Ioc_subset_Icc_self |>.aestronglyMeasurable
      measurableSet_Ioc) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  have hpars := tsum_sq_fourierCoeffOn h2pi hL2
  simp_rw [hcoeff, norm_zero, zero_pow two_ne_zero, tsum_zero] at hpars
  rw [sub_zero, smul_eq_mul] at hpars
  have hint0 : ∫ x in (0 : ℝ)..2 * π, ‖f x‖ ^ 2 = 0 := by
    have hinv : ((2 * π)⁻¹ : ℝ) ≠ 0 := inv_ne_zero h2pi.ne'
    exact (mul_eq_zero.1 hpars.symm).resolve_left hinv
  have hsq_cont : ContinuousOn (fun x => g x ^ 2) (Icc 0 (2 * π)) := hg.pow 2
  have hsq_int : ∫ x in (0 : ℝ)..2 * π, g x ^ 2 = 0 := by
    simpa [f, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hint0
  have hzero : ∀ φ ∈ Icc (0 : ℝ) (2 * π), g φ ^ 2 = 0 := by
    intro φ hφ
    by_contra hne
    have hpos : 0 < g φ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hsq_cont φ hφ) (g φ ^ 2 / 2)
      (half_pos hpos)
    let a := max 0 (φ - δ / 2)
    let b := min (2 * π) (φ + δ / 2)
    have hab : a < b :=
      max_lt (lt_min h2pi (by linarith [hφ.1, hδpos]))
        (lt_min (by linarith [hφ.2, hδpos]) (by linarith [hδpos]))
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb2 : b ≤ 2 * π := min_le_left _ _
    have hsub_int : ∫ x in a..b, (g φ ^ 2 / 2) ≤ ∫ x in a..b, g x ^ 2 := by
      refine intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_const (μ := volume) (c := g φ ^ 2 / 2))
        ((hsq_cont.mono (Icc_subset_Icc ha0 hb2)).intervalIntegrable_of_Icc hab.le) fun x hx => ?_
      have hxI : x ∈ Icc 0 (2 * π) := ⟨ha0.trans hx.1, hx.2.trans hb2⟩
      have hdist : dist x φ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (φ - δ / 2), hx.1],
          by linarith [min_le_right (2 * π) (φ + δ / 2), hx.2]⟩
      have hlt := hδ hxI hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    have hlow_pos : 0 < ∫ x in a..b, g x ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub_int
      have : 0 < (b - a) * (g φ ^ 2 / 2) := mul_pos (sub_pos.2 hab) (half_pos hpos)
      linarith
    have hle_tot : ∫ x in a..b, g x ^ 2 ≤ ∫ x in (0 : ℝ)..2 * π, g x ^ 2 := by
      have hi_0a :=
        (hsq_cont.mono (Icc_subset_Icc_right (hab.le.trans hb2))).intervalIntegrable_of_Icc
          (μ := volume) ha0
      have hi_ab :=
        (hsq_cont.mono (Icc_subset_Icc ha0 hb2)).intervalIntegrable_of_Icc (μ := volume) hab.le
      have hi_b2 :=
        (hsq_cont.mono (Icc_subset_Icc_left (ha0.trans hab.le))).intervalIntegrable_of_Icc
          (μ := volume) hb2
      have h0a_nn : 0 ≤ ∫ x in (0 : ℝ)..a, g x ^ 2 :=
        intervalIntegral.integral_nonneg ha0 fun x _ => sq_nonneg _
      have hb2_nn : 0 ≤ ∫ x in b..2 * π, g x ^ 2 :=
        intervalIntegral.integral_nonneg hb2 fun x _ => sq_nonneg _
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi_0a.trans hi_ab) hi_b2
      linarith
    linarith
  intro φ hφ
  exact sq_eq_zero_iff.1 (hzero φ hφ)

/-! ## Section 3: Smooth kernel factorization `Ψ(p, u) = √(u² - p²) B(p, u)` & Lipschitz `A_k` -/

/-- Phase-angle integral in the `w = ρ(r)` variable. -/
def psiKern (q : ℝ → ℝ) (p u : ℝ) : ℝ :=
  ∫ w in p..u, p / (q w * √(w ^ 2 - p ^ 2))

/-- Smooth factor `B(p, u)` satisfying `psiKern q p u = √(u² - p²) * betaKern q p u`. -/
def betaKern (q : ℝ → ℝ) (p u : ℝ) : ℝ :=
  ∫ β in (0 : ℝ)..π / 2,
    p * Real.cos β / (sqrtMix p u β * q (sqrtMix p u β))

/-- Abel-transformed cosine kernel `A_k(s, u)` on `[ε, P]`. -/
def abelCosKern (q : ℝ → ℝ) (k : ℕ) (s u : ℝ) : ℝ :=
  (2 / π) * ∫ α in (0 : ℝ)..π / 2,
    Real.cos ((k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s u α) u)

theorem abelCosKern_diag (q : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    abelCosKern q k s s = 1 := by
  unfold abelCosKern
  simp only [sub_self, sqrt_zero, mul_zero, zero_mul, Real.cos_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  field_simp [pi_ne_zero]

/-- Exact substitution `w = √(p² cos²β + u² sin²β)` proving `Ψ(p, u) = √(u² - p²) B(p, u)`. -/
theorem psiKern_eq_sqrt_mul_betaKern {q : ℝ → ℝ} {ε P p u : ℝ}
    (hε : 0 < ε) (hp : ε ≤ p) (hpu : p < u) (hu : u ≤ P)
    (_hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w) :
    psiKern q p u = √(u ^ 2 - p ^ 2) * betaKern q p u := by
  have hp0 : 0 < p := hε.trans_le hp
  have hu0 : 0 < u := hp0.trans hpu
  have hdiff : 0 < u ^ 2 - p ^ 2 := by nlinarith
  let w : ℝ → ℝ := fun β => sqrtMix p u β
  let w' : ℝ → ℝ := fun β => (u ^ 2 - p ^ 2) * Real.sin β * Real.cos β / w β
  have hw_cont : ContinuousOn w (uIcc 0 (π / 2)) := (continuous_sqrtMix p u).continuousOn
  have hw_in : ∀ β : ℝ, w β ∈ Icc p u := fun β =>
    ⟨le_sqrtMix hp0.le hpu.le, sqrtMix_le hp0.le hpu.le⟩
  have hw_pos : ∀ β : ℝ, 0 < w β := fun β => hp0.trans_le (hw_in β).1
  have hw_deriv : ∀ β ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt w (w' β) β := by
    intro β _
    have hsq_pos : 0 < p ^ 2 * Real.cos β ^ 2 + u ^ 2 * Real.sin β ^ 2 := by
      have h1 : 0 < w β ^ 2 := sq_pos_of_pos (hw_pos β)
      rwa [show w β ^ 2 = _ from sqrtMix_sq] at h1
    have hd1 : HasDerivAt (fun t => p ^ 2 * Real.cos t ^ 2 + u ^ 2 * Real.sin t ^ 2)
        (2 * (u ^ 2 - p ^ 2) * Real.sin β * Real.cos β) β := by
      have hc := ((Real.hasDerivAt_cos β).pow 2).const_mul (p ^ 2)
      have hs := ((Real.hasDerivAt_sin β).pow 2).const_mul (u ^ 2)
      convert hc.add hs using 1; ring
    have hsqd := hd1.sqrt hsq_pos.ne'
    have hval : 2 * (u ^ 2 - p ^ 2) * Real.sin β * Real.cos β /
        (2 * √(p ^ 2 * Real.cos β ^ 2 + u ^ 2 * Real.sin β ^ 2)) = w' β := by
      dsimp [w', w, sqrtMix]; field_simp [(sqrt_pos.2 hsq_pos).ne']
    rwa [hval] at hsqd
  have hw'_nn : ∀ β ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ w' β := by
    intro β hβ
    have hs : 0 ≤ Real.sin β := (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).le
    have hc : 0 ≤ Real.cos β :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).le
    exact div_nonneg (by positivity) (hw_pos β).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := w) (f' := w') (g := fun x => p / (q x * √(x ^ 2 - p ^ 2)))
    (a := 0) (b := π / 2) hw_cont
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hw_deriv)
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hw'_nn)
  have hw0 : w 0 = p := by
    simp [w, sqrtMix, Real.cos_zero, Real.sin_zero, sqrt_sq hp0.le]
  have hwpi : w (π / 2) = u := by
    simp [w, sqrtMix, Real.cos_pi_div_two, Real.sin_pi_div_two, sqrt_sq hu0.le]
  rw [hw0, hwpi] at hsub
  rw [psiKern, ← hsub, betaKern, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
  have hsin_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])
  have hsq_eq : w β ^ 2 - p ^ 2 = (u ^ 2 - p ^ 2) * Real.sin β ^ 2 := by
    have h1 := sqrtMix_sq (a := p) (b := u) (θ := β)
    have hsc := Real.sin_sq_add_cos_sq β
    dsimp only [w]
    nlinarith
  have hrt_eq : √(w β ^ 2 - p ^ 2) = √(u ^ 2 - p ^ 2) * Real.sin β := by
    rw [hsq_eq, sqrt_mul hdiff.le, sqrt_sq hsin_pos.le]
  have hqw_pos : 0 < q (w β) := hq_pos _ ⟨hp.trans (hw_in β).1, (hw_in β).2.trans hu⟩
  have hwne : sqrtMix p u β ≠ 0 := (hw_pos β).ne'
  have hqwne : q (sqrtMix p u β) ≠ 0 := hqw_pos.ne'
  simp only [Function.comp_apply, w', w, hrt_eq]
  have hrt_diff : 0 < √(u ^ 2 - p ^ 2) := sqrt_pos.2 hdiff
  have hsq_rt : u ^ 2 - p ^ 2 = √(u ^ 2 - p ^ 2) ^ 2 := (sq_sqrt hdiff.le).symm
  rw [hsq_rt]
  field_simp [hqwne, hwne, hsin_pos.ne', hrt_diff.ne']
  rw [sqrt_sq hrt_diff.le]

/-- Uniform bound and Lipschitz estimate for `betaKern q` on `[ε, P]`. -/
theorem betaKern_bound_and_lipschitz {q : ℝ → ℝ} {ε P Lq : ℝ}
    (hε : 0 < ε) (hεP : ε ≤ P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|) :
    ∃ CB LB : ℝ, 0 ≤ CB ∧ 0 ≤ LB ∧
      (∀ p ∈ Icc ε P, ∀ u ∈ Icc ε P, p ≤ u → |betaKern q p u| ≤ CB) ∧
      (∀ p₁ ∈ Icc ε P, ∀ p₂ ∈ Icc ε P, ∀ u ∈ Icc ε P, p₁ ≤ u → p₂ ≤ u →
        |betaKern q p₁ u - betaKern q p₂ u| ≤ LB * |p₁ - p₂|) := by
  obtain ⟨w_min, hw_min, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨ε, left_mem_Icc.2 hεP⟩ hq_cont
  obtain ⟨w_max, hw_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨ε, left_mem_Icc.2 hεP⟩ hq_cont
  set qmin := q w_min
  set qmax := q w_max
  have hqmin_pos : 0 < qmin := hq_pos w_min hw_min
  have hq_ge : ∀ w ∈ Icc ε P, qmin ≤ q w := fun w hw => hmin hw
  have hq_le : ∀ w ∈ Icc ε P, q w ≤ qmax := fun w hw => hmax hw
  have hqmax_pos : 0 < qmax := hqmin_pos.trans_le (hq_le w_min hw_min)
  have hP0 : 0 < P := hε.trans_le hεP
  let CB : ℝ := (π / 2) * (P / (ε * qmin))
  let LB : ℝ := (π / 2) * (1 / (ε * qmin) + P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2))
  refine ⟨CB, LB, by positivity, by positivity, ?_, ?_⟩
  · intro p hp u hu hpu
    unfold betaKern
    have hcont : ContinuousOn
        (fun β => p * Real.cos β / (sqrtMix p u β * q (sqrtMix p u β))) (Icc 0 (π / 2)) := by
      have hw_c : ContinuousOn (fun β => sqrtMix p u β) (Icc 0 (π / 2)) :=
        (continuous_sqrtMix p u).continuousOn
      have hw_m : MapsTo (fun β => sqrtMix p u β) (Icc 0 (π / 2)) (Icc ε P) := fun β _ =>
        ⟨hp.1.trans (le_sqrtMix (hε.trans_le hp.1).le hpu),
          (sqrtMix_le (hε.trans_le hp.1).le hpu).trans hu.2⟩
      refine (continuousOn_const.mul Real.continuous_cos.continuousOn).div
        (hw_c.mul (hq_cont.comp hw_c hw_m)) fun β hβ => ?_
      have h1 : 0 < sqrtMix p u β :=
        (hε.trans_le hp.1).trans_le (le_sqrtMix (hε.trans_le hp.1).le hpu)
      have h2 : 0 < q (sqrtMix p u β) := hq_pos _ (hw_m hβ)
      exact (mul_pos h1 h2).ne'
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := 0) (b := π / 2)
      (f := fun β => p * Real.cos β / (sqrtMix p u β * q (sqrtMix p u β))) (by positivity)
    refine hle.trans ?_
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
      (hcont.abs.intervalIntegrable_of_Icc (by positivity))
      (intervalIntegrable_const (μ := volume) (c := P / (ε * qmin))) fun β hβ => by
        have hwI : sqrtMix p u β ∈ Icc ε P :=
          ⟨hp.1.trans (le_sqrtMix (hε.trans_le hp.1).le hpu),
            (sqrtMix_le (hε.trans_le hp.1).le hpu).trans hu.2⟩
        have h1 : ε ≤ sqrtMix p u β := hwI.1
        have h2 : qmin ≤ q (sqrtMix p u β) := hq_ge _ hwI
        have hden : ε * qmin ≤ sqrtMix p u β * q (sqrtMix p u β) :=
          mul_le_mul h1 h2 hqmin_pos.le (hε.le.trans h1)
        have hnum : |p * Real.cos β| ≤ P := by
          rw [abs_mul, abs_of_pos (hε.trans_le hp.1)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (hε.trans_le hp.1).le).trans
            (by linarith [hp.2])
        rw [abs_div, abs_of_pos (mul_pos (hε.trans_le h1) (hqmin_pos.trans_le h2))]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  · intro p₁ hp₁ p₂ hp₂ u hu hpu₁ hpu₂
    unfold betaKern
    have hcont : ∀ p ∈ Icc ε P, p ≤ u → ContinuousOn
        (fun β => p * Real.cos β / (sqrtMix p u β * q (sqrtMix p u β))) (Icc 0 (π / 2)) := by
      intro p hp hpu
      have hw_c : ContinuousOn (fun β => sqrtMix p u β) (Icc 0 (π / 2)) :=
        (continuous_sqrtMix p u).continuousOn
      have hw_m : MapsTo (fun β => sqrtMix p u β) (Icc 0 (π / 2)) (Icc ε P) := fun β _ =>
        ⟨hp.1.trans (le_sqrtMix (hε.trans_le hp.1).le hpu),
          (sqrtMix_le (hε.trans_le hp.1).le hpu).trans hu.2⟩
      refine (continuousOn_const.mul Real.continuous_cos.continuousOn).div
        (hw_c.mul (hq_cont.comp hw_c hw_m)) fun β hβ => ?_
      exact (mul_pos (hε.trans_le (hw_m hβ).1) (hq_pos _ (hw_m hβ))).ne'
    have hi1 := (hcont p₁ hp₁ hpu₁).intervalIntegrable_of_Icc (μ := volume) (by positivity)
    have hi2 := (hcont p₂ hp₂ hpu₂).intervalIntegrable_of_Icc (μ := volume) (by positivity)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity)).trans ?_
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
      (((hcont p₁ hp₁ hpu₁).sub (hcont p₂ hp₂ hpu₂)).abs.intervalIntegrable_of_Icc (by positivity))
      (intervalIntegrable_const (μ := volume)
        (c := (1 / (ε * qmin) + P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2)) * |p₁ - p₂|))
      fun β hβ => by
        set w₁ := sqrtMix p₁ u β
        set w₂ := sqrtMix p₂ u β
        have hw₁I : w₁ ∈ Icc ε P :=
          ⟨hp₁.1.trans (le_sqrtMix (hε.trans_le hp₁.1).le hpu₁),
            (sqrtMix_le (hε.trans_le hp₁.1).le hpu₁).trans hu.2⟩
        have hw₂I : w₂ ∈ Icc ε P :=
          ⟨hp₂.1.trans (le_sqrtMix (hε.trans_le hp₂.1).le hpu₂),
            (sqrtMix_le (hε.trans_le hp₂.1).le hpu₂).trans hu.2⟩
        have hw₁_pos : 0 < w₁ := hε.trans_le hw₁I.1
        have hw₂_pos : 0 < w₂ := hε.trans_le hw₂I.1
        have hq₁_pos : 0 < q w₁ := hq_pos w₁ hw₁I
        have hq₂_pos : 0 < q w₂ := hq_pos w₂ hw₂I
        have hdw : |w₁ - w₂| ≤ |p₁ - p₂| :=
          abs_sqrtMix_sub_le (hε.trans_le hp₁.1) (hε.trans_le hp₂.1) hpu₁ hpu₂
        have hdq : |q w₁ - q w₂| ≤ Lq * |p₁ - p₂| :=
          (hq_lip w₁ hw₁I w₂ hw₂I).trans (mul_le_mul_of_nonneg_left hdw hLq)
        have hsplit : p₁ * Real.cos β / (w₁ * q w₁) - p₂ * Real.cos β / (w₂ * q w₂) =
            (p₁ - p₂) * Real.cos β / (w₁ * q w₁) +
              p₂ * Real.cos β * ((w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)) /
                (w₁ * q w₁ * (w₂ * q w₂)) := by
          field_simp [hw₁_pos.ne', hw₂_pos.ne', hq₁_pos.ne', hq₂_pos.ne']; ring
        simp only [Pi.sub_apply]
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        have ht1 : |(p₁ - p₂) * Real.cos β / (w₁ * q w₁)| ≤ 1 / (ε * qmin) * |p₁ - p₂| := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos hw₁_pos hq₁_pos), one_div_mul_eq_div]
          have hnum : |p₁ - p₂| * |Real.cos β| ≤ |p₁ - p₂| := by
            simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (abs_nonneg (p₁ - p₂))
          have hden : ε * qmin ≤ w₁ * q w₁ :=
            mul_le_mul hw₁I.1 (hq_ge w₁ hw₁I) hqmin_pos.le hw₁_pos.le
          exact div_le_div₀ (abs_nonneg _) hnum (by positivity) hden
        have ht2 : |p₂ * Real.cos β * ((w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)) /
              (w₁ * q w₁ * (w₂ * q w₂))| ≤
            P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2) * |p₁ - p₂| := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (hε.trans_le hp₂.1),
            abs_of_pos (mul_pos (mul_pos hw₁_pos hq₁_pos) (mul_pos hw₂_pos hq₂_pos))]
          have hmid : |(w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)| ≤ (qmax + P * Lq) * |p₁ - p₂| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_sub_comm w₂ w₁, abs_sub_comm (q w₂) (q w₁),
              abs_of_pos hq₂_pos, abs_of_pos hw₁_pos]
            have ha : |w₁ - w₂| * q w₂ ≤ |p₁ - p₂| * qmax :=
              mul_le_mul hdw (hq_le w₂ hw₂I) hq₂_pos.le (abs_nonneg _)
            have hb : w₁ * |q w₁ - q w₂| ≤ P * (Lq * |p₁ - p₂|) :=
              mul_le_mul hw₁I.2 hdq (abs_nonneg _) (hε.le.trans hεP)
            linarith
          have hnum : p₂ * |Real.cos β| * |(w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)| ≤
              P * (qmax + P * Lq) * |p₁ - p₂| := by
            have h1 : p₂ * |Real.cos β| ≤ P :=
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (hε.trans_le hp₂.1).le).trans
                (by linarith [hp₂.2])
            have h2 := mul_le_mul h1 hmid (abs_nonneg _) (hε.le.trans hεP)
            linarith
          have hden : ε ^ 2 * qmin ^ 2 ≤ w₁ * q w₁ * (w₂ * q w₂) := by
            have hd1 : ε * qmin ≤ w₁ * q w₁ :=
              mul_le_mul hw₁I.1 (hq_ge w₁ hw₁I) hqmin_pos.le hw₁_pos.le
            have hd2 : ε * qmin ≤ w₂ * q w₂ :=
              mul_le_mul hw₂I.1 (hq_ge w₂ hw₂I) hqmin_pos.le hw₂_pos.le
            have hmul := mul_le_mul hd1 hd2 (by positivity) (mul_pos hw₁_pos hq₁_pos).le
            linarith
          have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
          linarith [show P * (qmax + P * Lq) * |p₁ - p₂| / (ε ^ 2 * qmin ^ 2) =
            P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2) * |p₁ - p₂| by ring]
        linarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    calc ∫ β in (0 : ℝ)..π / 2,
            |p₁ * Real.cos β / (sqrtMix p₁ u β * q (sqrtMix p₁ u β)) -
              p₂ * Real.cos β / (sqrtMix p₂ u β * q (sqrtMix p₂ u β))|
        ≤ (π / 2) * ((1 / (ε * qmin) + P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2)) * |p₁ - p₂|) :=
          hmono
      _ = LB * |p₁ - p₂| := by ring

/-- Derivative-free Lipschitz estimate for `s ↦ abelCosKern q k s u` on `[ε, u]`, uniform in `u`. -/
theorem abelCosKern_lipschitz_fst {q : ℝ → ℝ} {ε P Lq : ℝ} (k : ℕ)
    (hε : 0 < ε) (hεP : ε ≤ P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|) :
    ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ s₁ s₂ u : ℝ, ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u → u ≤ P →
      |abelCosKern q k s₁ u - abelCosKern q k s₂ u| ≤ Mk * (s₂ - s₁) := by
  obtain ⟨CB, LB, hCB, hLB, hB_bd, hB_lip⟩ :=
    betaKern_bound_and_lipschitz hε hεP hLq hq_cont hq_pos hq_lip
  have hP0 : 0 < P := hε.trans_le hεP
  let Mk : ℝ := (k : ℝ) ^ 2 * (P * CB ^ 2 + P ^ 2 * CB * LB)
  refine ⟨Mk, by positivity, fun s₁ s₂ u hs₁ hs₁₂ hs₂u huP => ?_⟩
  have hcont_s : ∀ s ∈ Icc ε u, ContinuousOn
      (fun α => Real.cos ((k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s u α) u))
      (Icc 0 (π / 2)) := by
    intro s hs
    have hB_cont : ContinuousOn (fun α => betaKern q (sqrtMix s u α) u) (Icc 0 (π / 2)) := by
      refine Metric.continuousOn_iff.2 fun α _ δ hδ => ?_
      have hsm_c : Continuous (fun a => sqrtMix s u a) := continuous_sqrtMix s u
      obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.1 hsm_c.continuousAt (δ / (LB + 1))
        (div_pos hδ (by linarith))
      refine ⟨η, hηpos, fun α' _ hα' => ?_⟩
      have hs0 : 0 < s := hε.trans_le hs.1
      have hp1I : sqrtMix s u α' ∈ Icc ε P :=
        ⟨hs.1.trans (le_sqrtMix hs0.le hs.2), (sqrtMix_le hs0.le hs.2).trans huP⟩
      have hp2I : sqrtMix s u α ∈ Icc ε P :=
        ⟨hs.1.trans (le_sqrtMix hs0.le hs.2), (sqrtMix_le hs0.le hs.2).trans huP⟩
      have h1 := hB_lip _ hp1I _ hp2I u ⟨hs.1.trans hs.2, huP⟩
        (sqrtMix_le hs0.le hs.2) (sqrtMix_le hs0.le hs.2)
      have h2 : |sqrtMix s u α' - sqrtMix s u α| < δ / (LB + 1) := by
        simpa [Real.dist_eq] using hη hα'
      rw [Real.dist_eq]
      calc |betaKern q (sqrtMix s u α') u - betaKern q (sqrtMix s u α) u|
          ≤ LB * |sqrtMix s u α' - sqrtMix s u α| := h1
        _ ≤ LB * (δ / (LB + 1)) := mul_le_mul_of_nonneg_left h2.le hLB
        _ < (LB + 1) * (δ / (LB + 1)) := mul_lt_mul_of_pos_right (by linarith)
            (div_pos hδ (by linarith))
        _ = δ := mul_div_cancel₀ δ (by linarith)
    refine Real.continuous_cos.continuousOn.comp
      ((continuousOn_const.mul Real.continuous_cos.continuousOn).mul hB_cont) (mapsTo_univ _ _)
  have hi1 :=
    (hcont_s s₁ ⟨hs₁, hs₁₂.trans hs₂u⟩).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  have hi2 :=
    (hcont_s s₂ ⟨hs₁.trans hs₁₂, hs₂u⟩).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  unfold abelCosKern
  rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity))
    (by positivity)).trans ?_
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
    (((hcont_s s₁ ⟨hs₁, hs₁₂.trans hs₂u⟩).sub
      (hcont_s s₂ ⟨hs₁.trans hs₁₂, hs₂u⟩)).abs.intervalIntegrable_of_Icc (by positivity))
    (intervalIntegrable_const (μ := volume) (c := Mk * (s₂ - s₁))) fun α _ => by
      set p₁ := sqrtMix s₁ u α
      set p₂ := sqrtMix s₂ u α
      set B₁ := betaKern q p₁ u
      set B₂ := betaKern q p₂ u
      have hs₁_pos : 0 < s₁ := hε.trans_le hs₁
      have hs₂_pos : 0 < s₂ := hε.trans_le (hs₁.trans hs₁₂)
      have hp₁I : p₁ ∈ Icc ε P :=
        ⟨hs₁.trans (le_sqrtMix hs₁_pos.le (hs₁₂.trans hs₂u)),
          (sqrtMix_le hs₁_pos.le (hs₁₂.trans hs₂u)).trans huP⟩
      have hp₂I : p₂ ∈ Icc ε P :=
        ⟨(hs₁.trans hs₁₂).trans (le_sqrtMix hs₂_pos.le hs₂u),
          (sqrtMix_le hs₂_pos.le hs₂u).trans huP⟩
      have huI : u ∈ Icc ε P := ⟨(hs₁.trans hs₁₂).trans hs₂u, huP⟩
      have hB₁_bd : |B₁| ≤ CB := hB_bd p₁ hp₁I u huI (sqrtMix_le hs₁_pos.le (hs₁₂.trans hs₂u))
      have hB₂_bd : |B₂| ≤ CB := hB_bd p₂ hp₂I u huI (sqrtMix_le hs₂_pos.le hs₂u)
      have hdp : |p₁ - p₂| ≤ s₂ - s₁ := by
        have h := abs_sqrtMix_sub_le hs₁_pos hs₂_pos (hs₁₂.trans hs₂u) hs₂u (θ := α)
        rwa [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.2 hs₁₂)] at h
      have hdB : |B₁ - B₂| ≤ LB * (s₂ - s₁) :=
        (hB_lip p₁ hp₁I p₂ hp₂I u huI (sqrtMix_le hs₁_pos.le (hs₁₂.trans hs₂u))
          (sqrtMix_le hs₂_pos.le hs₂u)).trans (mul_le_mul_of_nonneg_left hdp hLB)
      have hcos := abs_cos_sub_cos_le_half_sq
        ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * B₁)
        ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * B₂)
      refine hcos.trans ?_
      have hsq1 : ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * B₁) ^ 2 =
          (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₁ ^ 2) * B₁ ^ 2) := by
        have hnn : 0 ≤ u ^ 2 - s₁ ^ 2 := by nlinarith [hs₁_pos]
        have h := sq_sqrt hnn
        calc ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * B₁) ^ 2
            = (k : ℝ) ^ 2 * Real.cos α ^ 2 * (√(u ^ 2 - s₁ ^ 2) ^ 2 * B₁ ^ 2) := by ring
          _ = (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₁ ^ 2) * B₁ ^ 2) := by rw [h]
      have hsq2 : ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * B₂) ^ 2 =
          (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₂ ^ 2) * B₂ ^ 2) := by
        have hnn : 0 ≤ u ^ 2 - s₂ ^ 2 := by nlinarith [hs₂_pos]
        have h := sq_sqrt hnn
        calc ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * B₂) ^ 2
            = (k : ℝ) ^ 2 * Real.cos α ^ 2 * (√(u ^ 2 - s₂ ^ 2) ^ 2 * B₂ ^ 2) := by ring
          _ = (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₂ ^ 2) * B₂ ^ 2) := by rw [h]
      rw [hsq1, hsq2, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ 2 * Real.cos α ^ 2)]
      have hc_le : Real.cos α ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq α; nlinarith [sq_nonneg (Real.sin α)]
      have hcore : |(u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2| ≤
          (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * (s₂ - s₁) := by
        have hsp : (u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2 =
            (s₂ ^ 2 - s₁ ^ 2) * B₁ ^ 2 + (u ^ 2 - s₂ ^ 2) * ((B₁ - B₂) * (B₁ + B₂)) := by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ?_
        have h1 : |(s₂ ^ 2 - s₁ ^ 2) * B₁ ^ 2| ≤ 2 * P * CB ^ 2 * (s₂ - s₁) := by
          rw [abs_mul, show s₂ ^ 2 - s₁ ^ 2 = (s₂ + s₁) * (s₂ - s₁) by ring, abs_mul,
            abs_of_pos (by linarith), abs_of_nonneg (sub_nonneg.2 hs₁₂),
            abs_of_nonneg (sq_nonneg _)]
          have hB1sq : B₁ ^ 2 ≤ CB ^ 2 := by
            rw [← sq_abs B₁]; exact pow_le_pow_left₀ (abs_nonneg _) hB₁_bd 2
          have hs_sum : s₂ + s₁ ≤ 2 * P := by linarith
          have hm1 : (s₂ + s₁) * B₁ ^ 2 ≤ 2 * P * CB ^ 2 :=
            mul_le_mul hs_sum hB1sq (sq_nonneg _) (by linarith)
          nlinarith [sub_nonneg.2 hs₁₂]
        have h2 : |(u ^ 2 - s₂ ^ 2) * ((B₁ - B₂) * (B₁ + B₂))| ≤
            2 * P ^ 2 * CB * LB * (s₂ - s₁) := by
          have hu_nn : 0 ≤ u ^ 2 - s₂ ^ 2 := by nlinarith [hs₂_pos]
          have hu_le : u ^ 2 - s₂ ^ 2 ≤ P ^ 2 := by nlinarith [sq_nonneg s₂]
          rw [abs_mul, abs_mul, abs_of_nonneg hu_nn]
          have hsumB : |B₁ + B₂| ≤ 2 * CB := by
            calc |B₁ + B₂| ≤ |B₁| + |B₂| := abs_add_le _ _
              _ ≤ CB + CB := add_le_add hB₁_bd hB₂_bd
              _ = 2 * CB := by ring
          have hmul1 : |B₁ - B₂| * |B₁ + B₂| ≤ (LB * (s₂ - s₁)) * (2 * CB) :=
            mul_le_mul hdB hsumB (abs_nonneg _) (by positivity)
          have hmul2 : (u ^ 2 - s₂ ^ 2) * (|B₁ - B₂| * |B₁ + B₂|) ≤
              P ^ 2 * ((LB * (s₂ - s₁)) * (2 * CB)) :=
            mul_le_mul hu_le hmul1 (by positivity) (sq_nonneg P)
          linarith
        linarith
      have hfin : (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * Real.cos α ^ 2 *
            |(u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2|) ≤
          (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * 1 *
            ((2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * (s₂ - s₁))) := by
        have hm1 : (k : ℝ) ^ 2 * Real.cos α ^ 2 ≤ (k : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hc_le (sq_nonneg _)
        have hm2 := mul_le_mul hm1 hcore (abs_nonneg _) (by positivity)
        linarith
      calc (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * Real.cos α ^ 2 *
              |(u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2|)
          ≤ (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * 1 *
              ((2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * (s₂ - s₁))) := hfin
        _ = Mk * (s₂ - s₁) := by dsimp only [Mk]; ring
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc (2 / π) * ∫ α in (0 : ℝ)..π / 2,
          |Real.cos ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * betaKern q (sqrtMix s₁ u α) u) -
            Real.cos ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * betaKern q (sqrtMix s₂ u α) u)|
      ≤ (2 / π) * ((π / 2) * (Mk * (s₂ - s₁))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = Mk * (s₂ - s₁) := by field_simp [pi_ne_zero]


/-! ## Section 4: Abel–Fubini transform & derivative-free Gronwall Volterra uniqueness -/

theorem abs_sqrtMix_sub_snd_le {p u₁ u₂ θ : ℝ} (hp : 0 < p) (hu₁ : p ≤ u₁) (hu₂ : p ≤ u₂) :
    |sqrtMix p u₁ θ - sqrtMix p u₂ θ| ≤ |u₁ - u₂| := by
  have hw₁ : p ≤ sqrtMix p u₁ θ := le_sqrtMix hp.le hu₁
  have hw₂ : p ≤ sqrtMix p u₂ θ := le_sqrtMix hp.le hu₂
  have hsum_pos : 0 < sqrtMix p u₁ θ + sqrtMix p u₂ θ := by linarith
  have hw₁_sin : u₁ * |Real.sin θ| ≤ sqrtMix p u₁ θ := by
    have hsq : (u₁ * |Real.sin θ|) ^ 2 ≤ p ^ 2 * Real.cos θ ^ 2 + u₁ ^ 2 * Real.sin θ ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (p * Real.cos θ)]
    exact le_sqrt_of_sq_le hsq
  have hw₂_sin : u₂ * |Real.sin θ| ≤ sqrtMix p u₂ θ := by
    have hsq : (u₂ * |Real.sin θ|) ^ 2 ≤ p ^ 2 * Real.cos θ ^ 2 + u₂ ^ 2 * Real.sin θ ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (p * Real.cos θ)]
    exact le_sqrt_of_sq_le hsq
  have hdiff : (sqrtMix p u₁ θ - sqrtMix p u₂ θ) * (sqrtMix p u₁ θ + sqrtMix p u₂ θ) =
      (u₁ - u₂) * (u₁ + u₂) * Real.sin θ ^ 2 := by
    have h1 := sqrtMix_sq (a := p) (b := u₁) (θ := θ)
    have h2 := sqrtMix_sq (a := p) (b := u₂) (θ := θ)
    nlinarith
  have hprod : |sqrtMix p u₁ θ - sqrtMix p u₂ θ| * (sqrtMix p u₁ θ + sqrtMix p u₂ θ) ≤
      |u₁ - u₂| * (sqrtMix p u₁ θ + sqrtMix p u₂ θ) := by
    calc |sqrtMix p u₁ θ - sqrtMix p u₂ θ| * (sqrtMix p u₁ θ + sqrtMix p u₂ θ)
        = |(sqrtMix p u₁ θ - sqrtMix p u₂ θ) * (sqrtMix p u₁ θ + sqrtMix p u₂ θ)| := by
          rw [abs_mul, abs_of_pos hsum_pos]
      _ = |(u₁ - u₂) * (u₁ + u₂) * Real.sin θ ^ 2| := by rw [hdiff]
      _ = |u₁ - u₂| * ((u₁ + u₂) * |Real.sin θ|) * |Real.sin θ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < u₁ + u₂), abs_pow, sq]; ring
      _ ≤ |u₁ - u₂| * (sqrtMix p u₁ θ + sqrtMix p u₂ θ) * 1 := by
          have hs1 : (u₁ + u₂) * |Real.sin θ| ≤ sqrtMix p u₁ θ + sqrtMix p u₂ θ := by linarith
          have hs2 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
          have hm1 : |u₁ - u₂| * ((u₁ + u₂) * |Real.sin θ|) ≤
              |u₁ - u₂| * (sqrtMix p u₁ θ + sqrtMix p u₂ θ) :=
            mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
          exact mul_le_mul hm1 hs2 (abs_nonneg _) (by positivity)
      _ = |u₁ - u₂| * (sqrtMix p u₁ θ + sqrtMix p u₂ θ) := mul_one _
  exact le_of_mul_le_mul_right hprod hsum_pos

/-- Joint Lipschitz estimate for `(p, u) ↦ betaKern q p u` on `ε ≤ p ≤ u ≤ P`. -/
theorem betaKern_joint_lipschitz {q : ℝ → ℝ} {ε P Lq : ℝ}
    (hε : 0 < ε) (hεP : ε ≤ P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|) :
    ∃ LB2 : ℝ, 0 ≤ LB2 ∧
      ∀ p₁ u₁ p₂ u₂ : ℝ, ε ≤ p₁ → p₁ ≤ u₁ → u₁ ≤ P → ε ≤ p₂ → p₂ ≤ u₂ → u₂ ≤ P →
        |betaKern q p₁ u₁ - betaKern q p₂ u₂| ≤ LB2 * (|p₁ - p₂| + |u₁ - u₂|) := by
  obtain ⟨w_min, hw_min, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨ε, left_mem_Icc.2 hεP⟩ hq_cont
  obtain ⟨w_max, hw_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨ε, left_mem_Icc.2 hεP⟩ hq_cont
  set qmin := q w_min
  set qmax := q w_max
  have hqmin_pos : 0 < qmin := hq_pos w_min hw_min
  have hq_ge : ∀ w ∈ Icc ε P, qmin ≤ q w := fun w hw => hmin hw
  have hq_le : ∀ w ∈ Icc ε P, q w ≤ qmax := fun w hw => hmax hw
  have hqmax_pos : 0 < qmax := hqmin_pos.trans_le (hq_le w_min hw_min)
  have hP0 : 0 < P := hε.trans_le hεP
  let C1 : ℝ := 1 / (ε * qmin) + P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2)
  let LB2 : ℝ := (π / 2) * C1
  refine ⟨LB2, by positivity, fun p₁ u₁ p₂ u₂ hp₁ hpu₁ hu₁ hp₂ hpu₂ hu₂ => ?_⟩
  unfold betaKern
  have hcont : ∀ p u : ℝ, ε ≤ p → p ≤ u → u ≤ P → ContinuousOn
      (fun β => p * Real.cos β / (sqrtMix p u β * q (sqrtMix p u β))) (Icc 0 (π / 2)) := by
    intro p u hp hpu hu
    have hw_c : ContinuousOn (fun β => sqrtMix p u β) (Icc 0 (π / 2)) :=
      (continuous_sqrtMix p u).continuousOn
    have hw_m : MapsTo (fun β => sqrtMix p u β) (Icc 0 (π / 2)) (Icc ε P) := fun β _ =>
      ⟨hp.trans (le_sqrtMix (hε.trans_le hp).le hpu),
        (sqrtMix_le (hε.trans_le hp).le hpu).trans hu⟩
    refine (continuousOn_const.mul Real.continuous_cos.continuousOn).div
      (hw_c.mul (hq_cont.comp hw_c hw_m)) fun β hβ => ?_
    exact (mul_pos (hε.trans_le (hw_m hβ).1) (hq_pos _ (hw_m hβ))).ne'
  have hi1 := (hcont p₁ u₁ hp₁ hpu₁ hu₁).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  have hi2 := (hcont p₂ u₂ hp₂ hpu₂ hu₂).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity)).trans ?_
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
    (((hcont p₁ u₁ hp₁ hpu₁ hu₁).sub
      (hcont p₂ u₂ hp₂ hpu₂ hu₂)).abs.intervalIntegrable_of_Icc (by positivity))
    (intervalIntegrable_const (μ := volume) (c := C1 * (|p₁ - p₂| + |u₁ - u₂|))) fun β _ => by
      set w₁ := sqrtMix p₁ u₁ β
      set w₂ := sqrtMix p₂ u₂ β
      have hw₁I : w₁ ∈ Icc ε P :=
        ⟨hp₁.trans (le_sqrtMix (hε.trans_le hp₁).le hpu₁),
          (sqrtMix_le (hε.trans_le hp₁).le hpu₁).trans hu₁⟩
      have hw₂I : w₂ ∈ Icc ε P :=
        ⟨hp₂.trans (le_sqrtMix (hε.trans_le hp₂).le hpu₂),
          (sqrtMix_le (hε.trans_le hp₂).le hpu₂).trans hu₂⟩
      have hw₁_pos : 0 < w₁ := hε.trans_le hw₁I.1
      have hw₂_pos : 0 < w₂ := hε.trans_le hw₂I.1
      have hq₁_pos : 0 < q w₁ := hq_pos w₁ hw₁I
      have hq₂_pos : 0 < q w₂ := hq_pos w₂ hw₂I
      -- Triangle bound `|w₁ - w₂| ≤ |p₁ - p₂| + |u₁ - u₂|` via `min p₁ p₂` or direct `max u₁ u₂`
      have hdw : |w₁ - w₂| ≤ |p₁ - p₂| + |u₁ - u₂| := by
        set umax := max u₁ u₂
        have hm1 : |sqrtMix p₁ u₁ β - sqrtMix p₁ umax β| ≤ |u₁ - umax| :=
          abs_sqrtMix_sub_snd_le (hε.trans_le hp₁) hpu₁ (hpu₁.trans (le_max_left _ _))
        have hm2 : |sqrtMix p₁ umax β - sqrtMix p₂ umax β| ≤ |p₁ - p₂| :=
          abs_sqrtMix_sub_le (hε.trans_le hp₁) (hε.trans_le hp₂)
            (hpu₁.trans (le_max_left _ _)) (hpu₂.trans (le_max_right _ _))
        have hm3 : |sqrtMix p₂ umax β - sqrtMix p₂ u₂ β| ≤ |umax - u₂| :=
          abs_sqrtMix_sub_snd_le (hε.trans_le hp₂) (hpu₂.trans (le_max_right _ _)) hpu₂
        have hsum_u : |u₁ - umax| + |umax - u₂| = |u₁ - u₂| := by
          dsimp only [umax]
          rcases le_total u₁ u₂ with h12 | h21
          · rw [max_eq_right h12, sub_self, abs_zero, add_zero]
          · rw [max_eq_left h21, sub_self, abs_zero, zero_add]
        have htri : |w₁ - w₂| ≤ |sqrtMix p₁ u₁ β - sqrtMix p₁ umax β| +
            |sqrtMix p₁ umax β - sqrtMix p₂ umax β| + |sqrtMix p₂ umax β - sqrtMix p₂ u₂ β| := by
          calc |w₁ - w₂| = |(w₁ - sqrtMix p₁ umax β) +
                ((sqrtMix p₁ umax β - sqrtMix p₂ umax β) + (sqrtMix p₂ umax β - w₂))| := by ring_nf
            _ ≤ |w₁ - sqrtMix p₁ umax β| +
                |(sqrtMix p₁ umax β - sqrtMix p₂ umax β) + (sqrtMix p₂ umax β - w₂)| :=
                abs_add_le _ _
            _ ≤ |w₁ - sqrtMix p₁ umax β| +
                (|sqrtMix p₁ umax β - sqrtMix p₂ umax β| + |sqrtMix p₂ umax β - w₂|) := by
                linarith [abs_add_le (sqrtMix p₁ umax β - sqrtMix p₂ umax β)
                  (sqrtMix p₂ umax β - w₂)]
            _ = _ := by ring
        linarith
      have hdq : |q w₁ - q w₂| ≤ Lq * (|p₁ - p₂| + |u₁ - u₂|) :=
        (hq_lip w₁ hw₁I w₂ hw₂I).trans (mul_le_mul_of_nonneg_left hdw hLq)
      have hsplit : p₁ * Real.cos β / (w₁ * q w₁) - p₂ * Real.cos β / (w₂ * q w₂) =
          (p₁ - p₂) * Real.cos β / (w₁ * q w₁) +
            p₂ * Real.cos β * ((w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)) /
              (w₁ * q w₁ * (w₂ * q w₂)) := by
        field_simp [hw₁_pos.ne', hw₂_pos.ne', hq₁_pos.ne', hq₂_pos.ne']; ring
      simp only [Pi.sub_apply]
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have ht1 : |(p₁ - p₂) * Real.cos β / (w₁ * q w₁)| ≤
          1 / (ε * qmin) * (|p₁ - p₂| + |u₁ - u₂|) := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hw₁_pos hq₁_pos), one_div_mul_eq_div]
        have hnum : |p₁ - p₂| * |Real.cos β| ≤ |p₁ - p₂| + |u₁ - u₂| := by
          have h1 : |p₁ - p₂| * |Real.cos β| ≤ |p₁ - p₂| := by
            simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (abs_nonneg (p₁ - p₂))
          linarith [abs_nonneg (u₁ - u₂)]
        have hden : ε * qmin ≤ w₁ * q w₁ :=
          mul_le_mul hw₁I.1 (hq_ge w₁ hw₁I) hqmin_pos.le hw₁_pos.le
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      have ht2 : |p₂ * Real.cos β * ((w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)) /
            (w₁ * q w₁ * (w₂ * q w₂))| ≤
          P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2) * (|p₁ - p₂| + |u₁ - u₂|) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (hε.trans_le hp₂),
          abs_of_pos (mul_pos (mul_pos hw₁_pos hq₁_pos) (mul_pos hw₂_pos hq₂_pos))]
        have hmid : |(w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)| ≤
            (qmax + P * Lq) * (|p₁ - p₂| + |u₁ - u₂|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_sub_comm w₂ w₁, abs_sub_comm (q w₂) (q w₁),
            abs_of_pos hq₂_pos, abs_of_pos hw₁_pos]
          have ha : |w₁ - w₂| * q w₂ ≤ (|p₁ - p₂| + |u₁ - u₂|) * qmax :=
            mul_le_mul hdw (hq_le w₂ hw₂I) hq₂_pos.le (by positivity)
          have hb : w₁ * |q w₁ - q w₂| ≤ P * (Lq * (|p₁ - p₂| + |u₁ - u₂|)) :=
            mul_le_mul hw₁I.2 hdq (abs_nonneg _) (hε.le.trans hεP)
          linarith
        have hnum : p₂ * |Real.cos β| * |(w₂ - w₁) * q w₂ + w₁ * (q w₂ - q w₁)| ≤
            P * (qmax + P * Lq) * (|p₁ - p₂| + |u₁ - u₂|) := by
          have h1 : p₂ * |Real.cos β| ≤ P :=
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (hε.trans_le hp₂).le).trans
              (by linarith [hpu₂.trans hu₂])
          have h2 := mul_le_mul h1 hmid (abs_nonneg _) (hε.le.trans hεP)
          linarith
        have hden : ε ^ 2 * qmin ^ 2 ≤ w₁ * q w₁ * (w₂ * q w₂) := by
          have hd1 : ε * qmin ≤ w₁ * q w₁ :=
            mul_le_mul hw₁I.1 (hq_ge w₁ hw₁I) hqmin_pos.le hw₁_pos.le
          have hd2 : ε * qmin ≤ w₂ * q w₂ :=
            mul_le_mul hw₂I.1 (hq_ge w₂ hw₂I) hqmin_pos.le hw₂_pos.le
          have hmul := mul_le_mul hd1 hd2 (by positivity) (mul_pos hw₁_pos hq₁_pos).le
          linarith
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
        linarith [show P * (qmax + P * Lq) * (|p₁ - p₂| + |u₁ - u₂|) / (ε ^ 2 * qmin ^ 2) =
          P * (qmax + P * Lq) / (ε ^ 2 * qmin ^ 2) * (|p₁ - p₂| + |u₁ - u₂|) by ring]
      dsimp only [C1]; linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc ∫ β in (0 : ℝ)..π / 2,
          |p₁ * Real.cos β / (sqrtMix p₁ u₁ β * q (sqrtMix p₁ u₁ β)) -
            p₂ * Real.cos β / (sqrtMix p₂ u₂ β * q (sqrtMix p₂ u₂ β))|
      ≤ (π / 2) * (C1 * (|p₁ - p₂| + |u₁ - u₂|)) := hmono
    _ = LB2 * (|p₁ - p₂| + |u₁ - u₂|) := by dsimp only [LB2]; ring

/-- Continuity of `u ↦ abelCosKern q k s u` on `[s, P]`. -/
theorem abelCosKern_continuousOn_snd {q : ℝ → ℝ} {ε P Lq s : ℝ} (k : ℕ)
    (hε : 0 < ε) (hLq : 0 ≤ Lq) (hs : s ∈ Icc ε P)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|) :
    ContinuousOn (fun u => abelCosKern q k s u) (Icc s P) := by
  have hεP : ε ≤ P := hs.1.trans hs.2
  obtain ⟨CB, _, hCB, _, hB_bd, _⟩ :=
    betaKern_bound_and_lipschitz hε hεP hLq hq_cont hq_pos hq_lip
  obtain ⟨LB2, hLB2, hB_jlip⟩ :=
    betaKern_joint_lipschitz hε hεP hLq hq_cont hq_pos hq_lip
  have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ |x - y| := fun x y => by
    rw [Real.cos_sub_cos, abs_mul, abs_mul]
    have h1 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h1]
    have hs1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
    have hm := mul_le_mul hs1 hs2 (abs_nonneg _) zero_le_one
    rw [one_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hm
    linarith
  refine Metric.continuousOn_iff.2 fun u hu δ hδ => ?_
  have hrt_c : ContinuousOn (fun v => √(v ^ 2 - s ^ 2)) (Icc s P) :=
    ((continuousOn_id.pow 2).sub continuousOn_const).sqrt
  have hP0 : 0 < P := hε.trans_le hεP
  obtain ⟨η₁, hη₁pos, hη₁⟩ := Metric.continuousWithinAt_iff.1 (hrt_c u hu)
    (δ / (2 * ((k : ℝ) * CB + 1))) (div_pos hδ (by positivity))
  let η : ℝ := min η₁ (δ / (4 * ((k : ℝ) * P * LB2 + 1)))
  have hηpos : 0 < η := lt_min hη₁pos (div_pos hδ (by positivity))
  refine ⟨η, hηpos, fun v hv hvu => ?_⟩
  have hvu_lt1 : dist v u < η₁ := hvu.trans_le (min_le_left _ _)
  have hvu_lt2 : |v - u| < δ / (4 * ((k : ℝ) * P * LB2 + 1)) := by
    rw [← Real.dist_eq]; exact hvu.trans_le (min_le_right _ _)
  have hrt_lt : |√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)| < δ / (2 * ((k : ℝ) * CB + 1)) := by
    simpa [Real.dist_eq] using hη₁ hv hvu_lt1
  have hs0 : 0 < s := hε.trans_le hs.1
  have hcont_w : ∀ w ∈ Icc s P, ContinuousOn
      (fun α => Real.cos ((k : ℝ) * √(w ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s w α) w))
      (Icc 0 (π / 2)) := by
    intro w hw
    have hB_c : ContinuousOn (fun α => betaKern q (sqrtMix s w α) w) (Icc 0 (π / 2)) := by
      refine Metric.continuousOn_iff.2 fun α _ ε' hε' => ?_
      have hsm : Continuous (fun a => sqrtMix s w a) := continuous_sqrtMix s w
      obtain ⟨r, hrpos, hr⟩ := Metric.continuousAt_iff.1 hsm.continuousAt
        (ε' / (LB2 + 1)) (div_pos hε' (by linarith))
      refine ⟨r, hrpos, fun α' _ hα' => ?_⟩
      rw [Real.dist_eq]
      have h1 := hB_jlip (sqrtMix s w α') w (sqrtMix s w α) w
        (hs.1.trans (le_sqrtMix hs0.le hw.1)) (sqrtMix_le hs0.le hw.1) hw.2
        (hs.1.trans (le_sqrtMix hs0.le hw.1)) (sqrtMix_le hs0.le hw.1) hw.2
      rw [sub_self, abs_zero, add_zero] at h1
      have h2 : |sqrtMix s w α' - sqrtMix s w α| < ε' / (LB2 + 1) := by
        simpa [Real.dist_eq] using hr hα'
      calc |betaKern q (sqrtMix s w α') w - betaKern q (sqrtMix s w α) w|
          ≤ LB2 * |sqrtMix s w α' - sqrtMix s w α| := h1
        _ ≤ LB2 * (ε' / (LB2 + 1)) := mul_le_mul_of_nonneg_left h2.le hLB2
        _ < (LB2 + 1) * (ε' / (LB2 + 1)) := mul_lt_mul_of_pos_right (by linarith)
            (div_pos hε' (by linarith))
        _ = ε' := mul_div_cancel₀ ε' (by linarith)
    exact Real.continuous_cos.continuousOn.comp
      ((continuousOn_const.mul Real.continuous_cos.continuousOn).mul hB_c) (mapsTo_univ _ _)
  rw [Real.dist_eq]
  unfold abelCosKern
  have hi_v := (hcont_w v hv).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  have hi_u := (hcont_w u hu).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  rw [← mul_sub, ← intervalIntegral.integral_sub hi_v hi_u, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity))
    (by positivity)).trans_lt ?_
  let Mbound : ℝ := (k : ℝ) * CB * |√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)| +
    2 * (k : ℝ) * P * LB2 * |v - u|
  have hMlt : Mbound < δ := by
    have ht1 : (k : ℝ) * CB * |√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)| < δ / 2 := by
      calc (k : ℝ) * CB * |√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)|
          ≤ (k : ℝ) * CB * (δ / (2 * ((k : ℝ) * CB + 1))) :=
            mul_le_mul_of_nonneg_left hrt_lt.le (by positivity)
        _ < ((k : ℝ) * CB + 1) * (δ / (2 * ((k : ℝ) * CB + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
        _ = δ / 2 := by field_simp [(by positivity : (k : ℝ) * CB + 1 ≠ 0)]
    have ht2 : 2 * (k : ℝ) * P * LB2 * |v - u| < δ / 2 := by
      calc 2 * (k : ℝ) * P * LB2 * |v - u|
          ≤ 2 * (k : ℝ) * P * LB2 * (δ / (4 * ((k : ℝ) * P * LB2 + 1))) :=
            mul_le_mul_of_nonneg_left hvu_lt2.le (by positivity)
        _ < 2 * ((k : ℝ) * P * LB2 + 1) * (δ / (4 * ((k : ℝ) * P * LB2 + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
        _ = δ / 2 := by field_simp [(by positivity : (k : ℝ) * P * LB2 + 1 ≠ 0)]; ring
    dsimp only [Mbound]; linarith
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
    (((hcont_w v hv).sub (hcont_w u hu)).abs.intervalIntegrable_of_Icc (by positivity))
    (intervalIntegrable_const (μ := volume) (c := Mbound)) fun α _ => by
      set pv := sqrtMix s v α
      set pu := sqrtMix s u α
      set Bv := betaKern q pv v
      set Bu := betaKern q pu u
      have hBu_bd : |Bu| ≤ CB := hB_bd pu ⟨hs.1.trans (le_sqrtMix hs0.le hu.1),
        (sqrtMix_le hs0.le hu.1).trans hu.2⟩ u ⟨hs.1.trans hu.1, hu.2⟩ (sqrtMix_le hs0.le hu.1)
      have hdp : |pv - pu| ≤ |v - u| := abs_sqrtMix_sub_snd_le hs0 hv.1 hu.1
      have hdB : |Bv - Bu| ≤ 2 * LB2 * |v - u| := by
        have h1 := hB_jlip pv v pu u
          (hs.1.trans (le_sqrtMix hs0.le hv.1)) (sqrtMix_le hs0.le hv.1) hv.2
          (hs.1.trans (le_sqrtMix hs0.le hu.1)) (sqrtMix_le hs0.le hu.1) hu.2
        have h2 : |pv - pu| + |v - u| ≤ 2 * |v - u| := by linarith
        calc |Bv - Bu| ≤ LB2 * (|pv - pu| + |v - u|) := h1
          _ ≤ LB2 * (2 * |v - u|) := mul_le_mul_of_nonneg_left h2 hLB2
          _ = 2 * LB2 * |v - u| := by ring
      have hrtv_le : √(v ^ 2 - s ^ 2) ≤ P :=
        sqrt_le_iff.2 ⟨hε.le.trans hεP, by nlinarith [hs0.le.trans hv.1, hv.2, sq_nonneg s]⟩
      refine (hcos_lip _ _).trans ?_
      have hsp : (k : ℝ) * √(v ^ 2 - s ^ 2) * Real.cos α * Bv -
            (k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * Bu =
          (k : ℝ) * Real.cos α * (√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)) * Bu +
            (k : ℝ) * √(v ^ 2 - s ^ 2) * Real.cos α * (Bv - Bu) := by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(k : ℝ) * Real.cos α * (√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)) * Bu| ≤
          (k : ℝ) * CB * |√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        have hc : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
        have ha : (k : ℝ) * |Real.cos α| ≤ (k : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k)
        have hb := mul_le_mul ha (le_rfl : |√(v ^ 2 - s ^ 2) - √(u ^ 2 - s ^ 2)| ≤ _)
          (abs_nonneg _) (Nat.cast_nonneg k)
        have hd := mul_le_mul hb hBu_bd (abs_nonneg _) (by positivity)
        linarith
      have h2 : |(k : ℝ) * √(v ^ 2 - s ^ 2) * Real.cos α * (Bv - Bu)| ≤
          2 * (k : ℝ) * P * LB2 * |v - u| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
          abs_of_nonneg (sqrt_nonneg _)]
        have hc : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
        have ha : (k : ℝ) * √(v ^ 2 - s ^ 2) * |Real.cos α| ≤ (k : ℝ) * P := by
          calc (k : ℝ) * √(v ^ 2 - s ^ 2) * |Real.cos α|
              ≤ (k : ℝ) * √(v ^ 2 - s ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hc (by positivity)
            _ = (k : ℝ) * √(v ^ 2 - s ^ 2) := mul_one _
            _ ≤ (k : ℝ) * P := mul_le_mul_of_nonneg_left hrtv_le (Nat.cast_nonneg k)
        have hb := mul_le_mul ha hdB (abs_nonneg _) (by positivity)
        linarith
      dsimp only [Mbound]; linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc (2 / π) * ∫ α in (0 : ℝ)..π / 2,
          |Real.cos ((k : ℝ) * √(v ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s v α) v) -
            Real.cos ((k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s u α) u)|
      ≤ (2 / π) * ((π / 2) * Mbound) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = Mbound := by field_simp [pi_ne_zero]
    _ < δ := hMlt

/-- Elementary `arcsin` antiderivative proving integrability and exact integral `π` of the
Abel kernel `2 p / (√(p² - s²) √(u² - p²))` on `(s, u)`. -/
theorem abel_weight_integrable_and_integral {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    IntegrableOn (fun p => 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) (Ioo s u) ∧
      ∫ p in Ioo s u, 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) = π :=
  ⟨(abel_kernel_integrableOn hs.le).mono_set Ioo_subset_Ioc_self, by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsu.le]
    exact abel_kernel_eq_pi hs.le hsu⟩

/-- Exact inner Abel integral via `p = √(s² cos²α + u² sin²α)`:
`∫_{s}^{u} (2 p / (√(p² - s²) √(u² - p²))) cos(k Ψ(p, u)) dp = π * abelCosKern q k s u`. -/
theorem abel_inner_integral {q : ℝ → ℝ} {ε P s u : ℝ} (k : ℕ)
    (hε : 0 < ε) (hs : ε ≤ s) (hsu : s < u) (_hu : u ≤ P)
    (_hq_cont : ContinuousOn q (Icc ε P)) (_hq_pos : ∀ w ∈ Icc ε P, 0 < q w) :
    ∫ p in Ioo s u,
        (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
          Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) =
      π * abelCosKern q k s u := by
  have hs0 : 0 < s := hε.trans_le hs
  have hu0 : 0 < u := hs0.trans hsu
  have hdiff : 0 < u ^ 2 - s ^ 2 := by nlinarith
  let p : ℝ → ℝ := fun α => sqrtMix s u α
  let p' : ℝ → ℝ := fun α => (u ^ 2 - s ^ 2) * Real.sin α * Real.cos α / p α
  have hp_cont : ContinuousOn p (uIcc 0 (π / 2)) := (continuous_sqrtMix s u).continuousOn
  have hp_in : ∀ α : ℝ, p α ∈ Icc s u := fun α =>
    ⟨le_sqrtMix hs0.le hsu.le, sqrtMix_le hs0.le hsu.le⟩
  have hp_pos : ∀ α : ℝ, 0 < p α := fun α => hs0.trans_le (hp_in α).1
  have hp_deriv : ∀ α ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt p (p' α) α := by
    intro α _
    have hsq_pos : 0 < s ^ 2 * Real.cos α ^ 2 + u ^ 2 * Real.sin α ^ 2 := by
      have h1 : 0 < p α ^ 2 := sq_pos_of_pos (hp_pos α)
      rwa [show p α ^ 2 = _ from sqrtMix_sq] at h1
    have hd1 : HasDerivAt (fun t => s ^ 2 * Real.cos t ^ 2 + u ^ 2 * Real.sin t ^ 2)
        (2 * (u ^ 2 - s ^ 2) * Real.sin α * Real.cos α) α := by
      have hc := ((Real.hasDerivAt_cos α).pow 2).const_mul (s ^ 2)
      have hs' := ((Real.hasDerivAt_sin α).pow 2).const_mul (u ^ 2)
      convert hc.add hs' using 1; ring
    have hsqd := hd1.sqrt hsq_pos.ne'
    have hval : 2 * (u ^ 2 - s ^ 2) * Real.sin α * Real.cos α /
        (2 * √(s ^ 2 * Real.cos α ^ 2 + u ^ 2 * Real.sin α ^ 2)) = p' α := by
      dsimp [p', p, sqrtMix]; field_simp [(sqrt_pos.2 hsq_pos).ne']
    rwa [hval] at hsqd
  have hp'_nn : ∀ α ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ p' α := by
    intro α hα
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])).le
    have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩).le
    exact div_nonneg (by positivity) (hp_pos α).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := p) (f' := p')
    (g := fun x => (2 * x / (√(x ^ 2 - s ^ 2) * √(u ^ 2 - x ^ 2))) *
      Real.cos ((k : ℝ) * √(u ^ 2 - x ^ 2) * betaKern q x u))
    (a := 0) (b := π / 2) hp_cont
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hp_deriv)
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hp'_nn)
  have hp0 : p 0 = s := by simp [p, sqrtMix, Real.cos_zero, Real.sin_zero, sqrt_sq hs0.le]
  have hppi : p (π / 2) = u := by
    simp [p, sqrtMix, Real.cos_pi_div_two, Real.sin_pi_div_two, sqrt_sq hu0.le]
  rw [hp0, hppi, intervalIntegral.integral_of_le hsu.le, integral_Ioc_eq_integral_Ioo] at hsub
  rw [← hsub]
  unfold abelCosKern
  have hpi : π * ((2 / π) * ∫ α in (0 : ℝ)..π / 2,
      Real.cos ((k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s u α) u)) =
      ∫ α in (0 : ℝ)..π / 2,
        2 * Real.cos ((k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s u α) u) := by
    rw [← mul_assoc, mul_div_cancel₀ 2 pi_ne_zero, ← intervalIntegral.integral_const_mul]
  rw [hpi, intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩
  have hsq1 : p α ^ 2 - s ^ 2 = (u ^ 2 - s ^ 2) * Real.sin α ^ 2 := by
    have h1 := sqrtMix_sq (a := s) (b := u) (θ := α)
    have hsc := Real.sin_sq_add_cos_sq α
    dsimp only [p]; nlinarith
  have hsq2 : u ^ 2 - p α ^ 2 = (u ^ 2 - s ^ 2) * Real.cos α ^ 2 := by
    have h1 := sqrtMix_sq (a := s) (b := u) (θ := α)
    have hsc := Real.sin_sq_add_cos_sq α
    dsimp only [p]; nlinarith
  have hrt1 : √(p α ^ 2 - s ^ 2) = √(u ^ 2 - s ^ 2) * Real.sin α := by
    rw [hsq1, sqrt_mul hdiff.le, sqrt_sq hsin_pos.le]
  have hrt2 : √(u ^ 2 - p α ^ 2) = √(u ^ 2 - s ^ 2) * Real.cos α := by
    rw [hsq2, sqrt_mul hdiff.le, sqrt_sq hcos_pos.le]
  have hrt_diff : 0 < √(u ^ 2 - s ^ 2) := sqrt_pos.2 hdiff
  have hsq_rt : u ^ 2 - s ^ 2 = √(u ^ 2 - s ^ 2) ^ 2 := (sq_sqrt hdiff.le).symm
  simp only [Function.comp_apply, p', hrt1, hrt2]
  have harg : (k : ℝ) * (√(u ^ 2 - s ^ 2) * Real.cos α) * betaKern q (p α) u =
      (k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s u α) u := by
    dsimp only [p]; ring
  rw [harg, hsq_rt]
  field_simp [(hp_pos α).ne', hsin_pos.ne', hcos_pos.ne', hrt_diff.ne']
  rw [sqrt_sq hrt_diff.le]

/-- **Main Abel–Volterra–Gronwall uniqueness theorem.**
If `H` is continuous on `[ε, P]` and `∫_p^P (cos(k Ψ(p, u)) / √(u² - p²)) H(u) du = 0` for all
`p ∈ [ε, P)`, then `H = 0` on `[ε, P]`. -/
theorem volterra_abel_cos_eq_zero {q H : ℝ → ℝ} {ε P Lq : ℝ} (k : ℕ)
    (hε : 0 < ε) (hεP : ε < P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    (hH_cont : ContinuousOn H (Icc ε P))
    (hH_zero : ∀ p ∈ Ico ε P,
      ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0) :
    ∀ s ∈ Icc ε P, H s = 0 := by
  obtain ⟨Hmax, hHmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  have hHmax_nn : 0 ≤ Hmax := (norm_nonneg (H ε)).trans (hHmax ε (left_mem_Icc.2 hεP.le))
  obtain ⟨LB2, hLB2, hB_jlip⟩ :=
    betaKern_joint_lipschitz hε hεP.le hLq hq_cont hq_pos hq_lip
  -- Step 1: Abel-Fubini transform giving `∫_s^P abelCosKern q k s u * H u du = 0` for `s ∈ [ε, P]`
  have hAbel : ∀ s ∈ Icc ε P, ∫ u in s..P, abelCosKern q k s u * H u = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hsP
    · simp
    · let μ := volume.restrict (Ioo s P)
      let K : ℝ → ℝ → ℝ := fun p u =>
        if p < u then
          (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
            Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u
        else 0
      -- Joint continuity of `betaKern` on `s < p < u < P` gives `AEStronglyMeasurable`
      have hB_cont_tri : ContinuousOn (fun z : ℝ × ℝ => betaKern q z.1 z.2)
          {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P} := by
        refine Metric.continuousOn_iff.2 fun z hz δ hδ => ?_
        refine ⟨δ / (2 * (LB2 + 1)), div_pos hδ (by linarith), fun z' hz' hzz' => ?_⟩
        rw [Real.dist_eq]
        have h1 := hB_jlip z'.1 z'.2 z.1 z.2
          (hs.1.trans hz'.1.le) hz'.2.1.le hz'.2.2.le
          (hs.1.trans hz.1.le) hz.2.1.le hz.2.2.le
        have hd1 : |z'.1 - z.1| < δ / (2 * (LB2 + 1)) := by
          rw [← Real.dist_eq]; exact (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
        have hd2 : |z'.2 - z.2| < δ / (2 * (LB2 + 1)) := by
          rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (by rwa [← Prod.dist_eq])
        calc |betaKern q z'.1 z'.2 - betaKern q z.1 z.2|
            ≤ LB2 * (|z'.1 - z.1| + |z'.2 - z.2|) := h1
          _ ≤ LB2 * (δ / (2 * (LB2 + 1)) + δ / (2 * (LB2 + 1))) :=
              mul_le_mul_of_nonneg_left (by linarith) hLB2
          _ < (LB2 + 1) * (δ / (LB2 + 1)) := by
              have : δ / (2 * (LB2 + 1)) + δ / (2 * (LB2 + 1)) = δ / (LB2 + 1) := by
                field_simp [(by linarith : LB2 + 1 ≠ 0)]; ring
              rw [this]
              exact mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by linarith))
          _ = δ := mul_div_cancel₀ δ (by linarith)
      have hK_aesm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
        let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P}
        have hT_open : IsOpen T :=
          (isOpen_lt continuous_const continuous_fst).inter
            ((isOpen_lt continuous_fst continuous_snd).inter
              (isOpen_lt continuous_snd continuous_const))
        let gT : ℝ × ℝ → ℝ := fun z =>
          (2 * z.1 / (√(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2))) *
            Real.cos ((k : ℝ) * √(z.2 ^ 2 - z.1 ^ 2) * betaKern q z.1 z.2) * H z.2
        have hgT_cont : ContinuousOn gT T := by
          unfold gT
          have hden : ∀ z ∈ T, √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2) ≠ 0 := fun z hz => by
            have hs0 : 0 < s := hε.trans_le hs.1
            have h1 : 0 < z.1 ^ 2 - s ^ 2 := by nlinarith [hz.1]
            have h2 : 0 < z.2 ^ 2 - z.1 ^ 2 := by nlinarith [hz.1, hz.2.1]
            exact (mul_pos (sqrt_pos.2 h1) (sqrt_pos.2 h2)).ne'
          have hnum_c : ContinuousOn (fun z : ℝ × ℝ => 2 * z.1) T :=
            continuousOn_const.mul continuous_fst.continuousOn
          have hden_c : ContinuousOn
              (fun z : ℝ × ℝ => √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2)) T :=
            (((continuous_fst.pow 2).sub continuous_const).sqrt.mul
              (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt)).continuousOn
          have hcos_c : ContinuousOn
              (fun z : ℝ × ℝ =>
                Real.cos ((k : ℝ) * √(z.2 ^ 2 - z.1 ^ 2) * betaKern q z.1 z.2)) T :=
            Real.continuous_cos.continuousOn.comp
              (((continuousOn_const.mul
                (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt).continuousOn)).mul
                hB_cont_tri) (mapsTo_univ _ _)
          have hH_c : ContinuousOn (fun z : ℝ × ℝ => H z.2) T :=
            hH_cont.comp continuous_snd.continuousOn fun z hz =>
              ⟨hs.1.trans (hz.1.trans hz.2.1).le, hz.2.2.le⟩
          exact ((hnum_c.div hden_c hden).mul hcos_c).mul hH_c
        have hEq_ae : Function.uncurry K =ᵐ[μ.prod μ] T.indicator gT := by
          have hmem : ∀ᵐ z ∂(μ.prod μ), z ∈ Ioo s P ×ˢ Ioo s P := by
            rw [Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
          filter_upwards [hmem] with z hz
          simp only [Function.uncurry, K, Set.indicator, T, Set.mem_ofPred_eq, gT]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd ⟨hz.1.1, h1, hz.2.2⟩ h2
          · exact absurd h2.2.1 h1
          · rfl
        have hmeas : AEStronglyMeasurable (T.indicator gT) (μ.prod μ) :=
          (aestronglyMeasurable_indicator_iff hT_open.measurableSet).2
            (hgT_cont.aestronglyMeasurable hT_open.measurableSet)
        exact hmeas.congr hEq_ae.symm
      have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
        rw [MeasureTheory.integrable_prod_iff' hK_aesm]
        have hcol : ∀ u ∈ Ioo s P, Integrable (fun p => K p u) μ ∧
            ∫ p, ‖K p u‖ ∂μ ≤ π * Hmax := by
          intro u hu
          have hab := abel_weight_integrable_and_integral (hε.trans_le hs.1) hu.1
          let dom : ℝ → ℝ := fun p =>
            (Ioo s u).indicator
              (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p
          have hdom_int : Integrable dom μ := by
            change IntegrableOn (fun p => (Ioo s u).indicator
              (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p) (Ioo s P)
            rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
              inter_eq_left.2 (Ioo_subset_Ioo_right hu.2.le)]
            exact hab.1.mul_const Hmax
          have hK_meas_p : AEStronglyMeasurable (fun p => K p u) μ := by
            let gP : ℝ → ℝ := fun p =>
              (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
                Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u
            have hB_p : ContinuousOn (fun p => betaKern q p u) (Ioo s u) := by
              refine Metric.continuousOn_iff.2 fun p hp δ hδ => ?_
              refine ⟨δ / (LB2 + 1), div_pos hδ (by linarith), fun p' hp' hpp' => ?_⟩
              rw [Real.dist_eq]
              have h1 := hB_jlip p' u p u (hs.1.trans hp'.1.le) hp'.2.le hu.2.le
                (hs.1.trans hp.1.le) hp.2.le hu.2.le
              rw [sub_self, abs_zero, add_zero] at h1
              have h2 : |p' - p| < δ / (LB2 + 1) := by simpa [Real.dist_eq] using hpp'
              calc |betaKern q p' u - betaKern q p u| ≤ LB2 * |p' - p| := h1
                _ ≤ LB2 * (δ / (LB2 + 1)) := mul_le_mul_of_nonneg_left h2.le hLB2
                _ < (LB2 + 1) * (δ / (LB2 + 1)) := mul_lt_mul_of_pos_right (by linarith)
                    (div_pos hδ (by linarith))
                _ = δ := mul_div_cancel₀ δ (by linarith)
            have hgP_c : ContinuousOn gP (Ioo s u) := by
              unfold gP
              have hden : ∀ p ∈ Ioo s u, √(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2) ≠ 0 := fun p hp =>
                (mul_pos (sqrt_pos.2 (by nlinarith [hε.trans_le hs.1, hp.1]))
                  (sqrt_pos.2 (by nlinarith [hε.trans_le hs.1, hp.1, hp.2]))).ne'
              have h1 : ContinuousOn (fun p => 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)))
                  (Ioo s u) :=
                (continuousOn_const.mul continuousOn_id).div
                  ((((continuousOn_id.pow 2).sub continuousOn_const).sqrt).mul
                    (((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt))) hden
              have h2 : ContinuousOn
                  (fun p => Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)) (Ioo s u) :=
                Real.continuous_cos.continuousOn.comp
                  ((continuousOn_const.mul
                    ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)).mul hB_p)
                  (mapsTo_univ _ _)
              exact (h1.mul h2).mul continuousOn_const
            have hEq : (fun p => K p u) =ᵐ[μ] (Ioo s u).indicator gP := by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
              simp only [K, Set.indicator, mem_Ioo, gP]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd ⟨hp.1, h1⟩ h2
              · exact absurd h2.2 h1
              · rfl
            have hmP : AEStronglyMeasurable ((Ioo s u).indicator gP) μ :=
              ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
                (hgP_c.aestronglyMeasurable measurableSet_Ioo)).mono_measure
                Measure.restrict_le_self
            exact hmP.congr hEq.symm
          have hbd : ∀ᵐ p ∂μ, ‖K p u‖ ≤ dom p := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
            simp only [K, dom, Set.indicator, mem_Ioo]
            split_ifs with h1 h2 h2
            · rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hw_nn : 0 ≤ 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) :=
                div_nonneg (by linarith [hε.trans_le hs.1, hp.1]) (by positivity)
              rw [abs_of_nonneg hw_nn]
              have hHu : |H u| ≤ Hmax := by
                simpa [Real.norm_eq_abs] using hHmax u ⟨hs.1.trans hu.1.le, hu.2.le⟩
              have hc : |Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)| ≤ 1 :=
                Real.abs_cos_le_one _
              have hm1 : 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) *
                  |Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)| ≤
                  2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) := by
                simpa using mul_le_mul_of_nonneg_left hc hw_nn
              exact mul_le_mul hm1 hHu (abs_nonneg _) hw_nn
            · exact absurd ⟨hp.1, h1⟩ h2
            · exact absurd h2.2 h1
            · simp
          have hint_p : Integrable (fun p => K p u) μ := hdom_int.mono' hK_meas_p hbd
          refine ⟨hint_p, ?_⟩
          have hle := MeasureTheory.integral_mono_ae hint_p.norm hdom_int hbd
          refine hle.trans ?_
          have hdom_eq : ∫ p, dom p ∂μ = π * Hmax := by
            dsimp only [dom, μ]
            rw [MeasureTheory.integral_indicator measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hu.2.le),
              MeasureTheory.integral_mul_const, hab.2]
          exact hdom_eq.le
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact (hcol u hu).1
        · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := π * Hmax)).mono'
            (hK_aesm.prod_swap.norm.integral_prod_right') ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
          exact (hcol u hu).2
      have hswap := MeasureTheory.integral_integral_swap hK_int
      -- LHS (`∫ p, ∫ u, K p u`) is `0` because the inner `u`-integral vanishes on `(s, P)`
      have hLHS : ∫ p, ∫ u, K p u ∂μ ∂μ = 0 := by
        refine MeasureTheory.integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        have hinner : ∫ u, K p u ∂μ =
            (2 * p / √(p ^ 2 - s ^ 2)) *
              ∫ u in Ioo p P,
                (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u := by
          rw [← MeasureTheory.integral_const_mul]
          dsimp only [μ]
          have hind : ∫ u in Ioo s P, K p u = ∫ u in Ioo p P,
              (2 * p / √(p ^ 2 - s ^ 2)) *
                ((Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u) := by
            have hsub_eq : ∫ u in Ioo s P, K p u =
                ∫ u in Ioo s P, (Ioo p P).indicator
                  (fun u => (2 * p / √(p ^ 2 - s ^ 2)) *
                    ((Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)) u := by
              refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
              simp only [K, Set.indicator, mem_Ioo]
              split_ifs with h1 h2 h2
              · rw [psiKern_eq_sqrt_mul_betaKern hε (hs.1.trans hp.1.le) h1 hu.2.le hq_cont hq_pos]
                have harg : (k : ℝ) * (√(u ^ 2 - p ^ 2) * betaKern q p u) =
                    (k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u := by ring
                rw [harg]; ring
              · exact absurd ⟨h1, hu.2⟩ h2
              · exact absurd h2.1 h1
              · rfl
            rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
              inter_eq_right.2 (Ioo_subset_Ioo_left hp.1.le)]
          exact hind
        simp only [Pi.zero_apply]; rw [hinner, hH_zero p ⟨hs.1.trans hp.1.le, hp.2⟩, mul_zero]
      -- RHS (`∫ u, ∫ p, K p u`) equals `π * ∫ u in s..P, abelCosKern q k s u * H u`
      have hRHS : ∫ u, ∫ p, K p u ∂μ ∂μ = π * ∫ u in s..P, abelCosKern q k s u * H u := by
        rw [intervalIntegral.integral_of_le hsP.le, integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hinner : ∫ p in Ioo s P, K p u =
            (∫ p in Ioo s u,
              (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
                Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)) * H u := by
          rw [← MeasureTheory.integral_mul_const]
          have hsub_eq : ∫ p in Ioo s P, K p u =
              ∫ p in Ioo s P, (Ioo s u).indicator
                (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
                  Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u) p := by
            refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
            simp only [K, Set.indicator, mem_Ioo]
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd ⟨hp.1, h1⟩ h2
            · exact absurd h2.2 h1
            · rfl
          rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
            inter_eq_right.2 (Ioo_subset_Ioo_right hu.2.le)]
        dsimp only [μ]
        rw [hinner, abel_inner_integral k hε hs.1 hu.1 hu.2.le hq_cont hq_pos]
        ring
      have hprod0 : π * ∫ u in s..P, abelCosKern q k s u * H u = 0 := by linarith
      exact (mul_eq_zero.1 hprod0).resolve_left pi_ne_zero
  -- Step 2: Difference-quotient inequality `|H s| ≤ Mk * ∫ u in s..P, |H u|` for `s ∈ [ε, P)`
  obtain ⟨Mk, hMk_nn, hA_lip⟩ :=
    abelCosKern_lipschitz_fst k hε hεP.le hLq hq_cont hq_pos hq_lip
  have hH_le : ∀ s ∈ Ico ε P, |H s| ≤ Mk * ∫ u in s..P, |H u| := by
    intro s hs
    have hAH_cont : ContinuousOn (fun u => abelCosKern q k s u * H u) (Icc s P) :=
      (abelCosKern_continuousOn_snd k hε hLq ⟨hs.1, hs.2.le⟩ hq_cont hq_pos hq_lip).mul
        (hH_cont.mono (Icc_subset_Icc_left hs.1))
    -- Show `|H s| ≤ Mk * ∫ u in s..P, |H u| + η` for every `η > 0`
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hAH_cont s ⟨le_rfl, hs.2.le⟩) η hη
    let s₂ := min P (s + δ / 2)
    have hs₂_gt : s < s₂ := lt_min hs.2 (by linarith)
    have hs₂_le : s₂ ≤ P := min_le_left _ _
    have hs₂_mem : s₂ ∈ Icc ε P := ⟨hs.1.trans hs₂_gt.le, hs₂_le⟩
    have hdiff_zero : (∫ u in s..s₂, abelCosKern q k s u * H u) =
        ∫ u in s₂..P, (abelCosKern q k s₂ u - abelCosKern q k s u) * H u := by
      have hi1 := (hAH_cont.mono (Icc_subset_Icc_right hs₂_le)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_gt.le
      have hi2 := (hAH_cont.mono (Icc_subset_Icc_left hs₂_gt.le)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [hAbel s ⟨hs.1, hs.2.le⟩] at hsplit
      have hAH2_cont : ContinuousOn (fun u => abelCosKern q k s₂ u * H u) (Icc s₂ P) :=
        (abelCosKern_continuousOn_snd k hε hLq hs₂_mem hq_cont hq_pos hq_lip).mul
          (hH_cont.mono (Icc_subset_Icc_left hs₂_mem.1))
      have hi2' := hAH2_cont.intervalIntegrable_of_Icc (μ := volume) hs₂_le
      have hsub := intervalIntegral.integral_sub hi2' hi2
      rw [hAbel s₂ hs₂_mem, zero_sub] at hsub
      have hcongr : ∫ u in s₂..P, (abelCosKern q k s₂ u * H u - abelCosKern q k s u * H u) =
          ∫ u in s₂..P, (abelCosKern q k s₂ u - abelCosKern q k s u) * H u :=
        intervalIntegral.integral_congr fun u _ => by ring
      linarith
    have hRHS_bd : |∫ u in s..s₂, abelCosKern q k s u * H u| ≤
        Mk * (s₂ - s) * ∫ u in s..P, |H u| := by
      rw [hdiff_zero]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hs₂_le).trans ?_
      have hAH2_cont : ContinuousOn (fun u => abelCosKern q k s₂ u * H u) (Icc s₂ P) :=
        (abelCosKern_continuousOn_snd k hε hLq hs₂_mem hq_cont hq_pos hq_lip).mul
          (hH_cont.mono (Icc_subset_Icc_left hs₂_mem.1))
      have hsub_cont : ContinuousOn
          (fun u => (abelCosKern q k s₂ u - abelCosKern q k s u) * H u) (Icc s₂ P) :=
        (hAH2_cont.sub (hAH_cont.mono (Icc_subset_Icc_left hs₂_gt.le))).congr fun u _ => by
          dsimp only [Pi.sub_apply]; ring
      have hH_abs_i2 := (hH_cont.abs.mono (Icc_subset_Icc_left hs₂_mem.1)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_le
      have hmon1 := intervalIntegral.integral_mono_on hs₂_le
        (hsub_cont.abs.intervalIntegrable_of_Icc (μ := volume) hs₂_le)
        (hH_abs_i2.const_mul (Mk * (s₂ - s))) fun u hu => by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hA_lip s s₂ u hs.1 hs₂_gt.le hu.1 hu.2) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hmon1
      have hH_abs_i1 := (hH_cont.abs.mono (Icc_subset_Icc hs.1 hs₂_le)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_gt.le
      have hle_tot : ∫ u in s₂..P, |H u| ≤ ∫ u in s..P, |H u| := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals hH_abs_i1 hH_abs_i2
        have hnn : 0 ≤ ∫ u in s..s₂, |H u| :=
          intervalIntegral.integral_nonneg hs₂_gt.le fun _ _ => abs_nonneg _
        linarith
      exact hmon1.trans (mul_le_mul_of_nonneg_left hle_tot (by positivity))
    have hLHS_bd : |(∫ u in s..s₂, abelCosKern q k s u * H u) - (s₂ - s) * H s| ≤
        η * (s₂ - s) := by
      have hconst : (s₂ - s) * H s = ∫ _ in s..s₂, H s := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst, ← intervalIntegral.integral_sub
        ((hAH_cont.mono (Icc_subset_Icc_right hs₂_le)).intervalIntegrable_of_Icc
          (μ := volume) hs₂_gt.le)
        (intervalIntegrable_const (μ := volume) (c := H s))]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hs₂_gt.le).trans ?_
      have hmon := intervalIntegral.integral_mono_on hs₂_gt.le
        (((hAH_cont.mono (Icc_subset_Icc_right hs₂_le)).sub
          continuousOn_const).abs.intervalIntegrable_of_Icc (μ := volume) hs₂_gt.le)
        (intervalIntegrable_const (μ := volume) (c := η)) fun u hu => by
          have huI : u ∈ Icc s P := ⟨hu.1, hu.2.trans hs₂_le⟩
          have hdist : dist u s < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
            linarith [min_le_right P (s + δ / 2), hu.2]
          have hlt := hδ huI hdist
          rw [abelCosKern_diag, one_mul, Real.dist_eq] at hlt
          exact hlt.le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmon
      exact hmon
    have hstep : (s₂ - s) * |H s| ≤ (s₂ - s) * ((Mk * ∫ u in s..P, |H u|) + η) := by
      have h1 : (s₂ - s) * |H s| = |(s₂ - s) * H s| := by
        rw [abs_mul, abs_of_pos (sub_pos.2 hs₂_gt)]
      have h2 : |(s₂ - s) * H s| ≤
          |(∫ u in s..s₂, abelCosKern q k s u * H u) - (s₂ - s) * H s| +
            |∫ u in s..s₂, abelCosKern q k s u * H u| := by
        have := abs_add_le ((s₂ - s) * H s - ∫ u in s..s₂, abelCosKern q k s u * H u)
          (∫ u in s..s₂, abelCosKern q k s u * H u)
        rw [sub_add_cancel, abs_sub_comm] at this
        exact this
      have hring : η * (s₂ - s) + Mk * (s₂ - s) * ∫ u in s..P, |H u| =
          (s₂ - s) * ((Mk * ∫ u in s..P, |H u|) + η) := by ring
      linarith
    exact le_of_mul_le_mul_left hstep (sub_pos.2 hs₂_gt)
  -- Step 3: Gronwall on `G(t) = ∫ u in (P - t)..P, |H_clamp u|` over `[0, P - ε]`
  let Hc : ℝ → ℝ := fun u => |H (max ε (min P u))|
  have hHc_cont : Continuous Hc := by
    refine (hH_cont.abs.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun u => ?_)
    exact ⟨le_max_left _ _, max_le hεP.le (min_le_left _ _)⟩
  have hHc_eq : ∀ u ∈ Icc ε P, Hc u = |H u| := fun u hu => by
    dsimp only [Hc]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let G : ℝ → ℝ := fun t => ∫ u in (P - t)..P, Hc u
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (Hc (P - t)) t := by
    intro t
    have hF : HasDerivAt (fun x => ∫ u in P..x, Hc u) (Hc (P - t)) (P - t) :=
      intervalIntegral.integral_hasDerivAt_right (hHc_cont.intervalIntegrable _ _)
        (hHc_cont.stronglyMeasurableAtFilter _ _) hHc_cont.continuousAt
    have hlin : HasDerivAt (fun r : ℝ => P - r) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub P
    have hneg := (hF.comp t hlin).neg
    have hfun : G = fun r => -(∫ u in P..(P - r), Hc u) := by
      ext r; dsimp only [G]; rw [intervalIntegral.integral_symm]
    rw [hfun]
    have hval : -(Hc (P - t) * -1) = Hc (P - t) := by ring
    rwa [hval] at hneg
  have hG_zero : ∀ t ∈ Icc (0 : ℝ) (P - ε), G t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := Mk)
      (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hG_deriv t).hasDerivWithinAt)
      (by simp [G]) ?_
    intro t ht
    have hPt : P - t ∈ Ioc ε P := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hG_nn : 0 ≤ G t :=
      intervalIntegral.integral_nonneg (by linarith [ht.1]) fun _ _ => abs_nonneg _
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg hG_nn]
    rw [min_eq_right hPt.2, max_eq_right hPt.1.le]
    have hcongr : G t = ∫ u in (P - t)..P, |H u| := by
      dsimp only [G]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by linarith [ht.1])] at hu
      exact hHc_eq u ⟨hPt.1.le.trans hu.1, hu.2⟩
    rw [hcongr]
    rcases eq_or_lt_of_le hPt.2 with hEq | hLt
    · -- `t = 0`: `H P = 0` by continuity of `H` and `hH_le` as `s → P⁻`
      have hHP : |H P| = 0 := by
        refine le_antisymm ?_ (abs_nonneg _)
        refine le_of_forall_pos_le_add fun η hη => ?_
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1
          (hH_cont.abs P ⟨hεP.le, le_rfl⟩) (η / 2) (half_pos hη)
        let s' := max ε (P - min (δ / 2) (η / (2 * (Mk * Hmax + 1))))
        have hmin_pos : 0 < min (δ / 2) (η / (2 * (Mk * Hmax + 1))) :=
          lt_min (half_pos hδpos) (div_pos hη (by positivity))
        have hs'_lt : s' < P := max_lt hεP (by linarith)
        have hs'_ge : ε ≤ s' := le_max_left _ _
        have hdist : dist s' P < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs'_lt.le)]
          linarith [le_max_right ε (P - min (δ / 2) (η / (2 * (Mk * Hmax + 1)))),
            min_le_left (δ / 2) (η / (2 * (Mk * Hmax + 1)))]
        have h1 := hδ ⟨hs'_ge, hs'_lt.le⟩ hdist
        rw [Real.dist_eq, abs_lt] at h1
        have h2 := hH_le s' ⟨hs'_ge, hs'_lt⟩
        have h3 : ∫ u in s'..P, |H u| ≤ (P - s') * Hmax := by
          have hm := intervalIntegral.integral_mono_on hs'_lt.le
            ((hH_cont.abs.mono (Icc_subset_Icc_left hs'_ge)).intervalIntegrable_of_Icc hs'_lt.le)
            (intervalIntegrable_const (μ := volume) (c := Hmax)) fun u hu => by
              simpa [Real.norm_eq_abs] using hHmax u ⟨hs'_ge.trans hu.1, hu.2⟩
          rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
        have h4 : Mk * ((P - s') * Hmax) ≤ η / 2 := by
          have hPs' : P - s' ≤ η / (2 * (Mk * Hmax + 1)) := by
            linarith [le_max_right ε (P - min (δ / 2) (η / (2 * (Mk * Hmax + 1)))),
              min_le_right (δ / 2) (η / (2 * (Mk * Hmax + 1)))]
          calc Mk * ((P - s') * Hmax) = (Mk * Hmax) * (P - s') := by ring
            _ ≤ (Mk * Hmax) * (η / (2 * (Mk * Hmax + 1))) :=
                mul_le_mul_of_nonneg_left hPs' (by positivity)
            _ ≤ (Mk * Hmax + 1) * (η / (2 * (Mk * Hmax + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_pos hη (by positivity)).le
            _ = η / 2 := by field_simp [(by positivity : Mk * Hmax + 1 ≠ 0)]
        have h23 : |H s'| ≤ Mk * ((P - s') * Hmax) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 hMk_nn)
        linarith
      rw [hEq, hHP, intervalIntegral.integral_same, mul_zero]
    · exact hH_le (P - t) ⟨hPt.1.le, hLt⟩
  -- Deduce `H s = 0` for all `s ∈ [ε, P]`
  intro s hs
  rcases eq_or_lt_of_le hs.2 with hsEq | hsP
  · rw [hsEq]
    -- At `s = P`, use `H` continuous and `H u = 0` for `u ∈ [ε, P)`
    have hzero_lt : ∀ u ∈ Ico ε P, H u = 0 := fun u hu => by
      have hG0 := hG_zero (P - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hcongr : ∫ v in u..P, |H v| = 0 := by
        have h1 : G (P - u) = ∫ v in u..P, |H v| := by
          dsimp only [G]; rw [sub_sub_cancel]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_le hu.2.le] at hv
          exact hHc_eq v ⟨hu.1.trans hv.1, hv.2⟩
        linarith
      have hle := hH_le u hu
      rw [hcongr, mul_zero] at hle
      exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
    by_contra hne
    have hpos : 0 < |H P| := abs_pos.2 hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hH_cont P ⟨hεP.le, le_rfl⟩)
      (|H P| / 2) (half_pos hpos)
    let u := max ε (P - δ / 2)
    have hu_mem : u ∈ Ico ε P := ⟨le_max_left _ _, max_lt hεP (by linarith)⟩
    have hdist : dist u P < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu_mem.2.le)]
      linarith [le_max_right ε (P - δ / 2)]
    have h1 := hδ ⟨hu_mem.1, hu_mem.2.le⟩ hdist
    rw [hzero_lt u hu_mem, Real.dist_eq, zero_sub, abs_neg] at h1
    linarith
  · have hG0 := hG_zero (P - s) ⟨by linarith, by linarith [hs.1]⟩
    have hcongr : ∫ v in s..P, |H v| = 0 := by
      have h1 : G (P - s) = ∫ v in s..P, |H v| := by
        dsimp only [G]; rw [sub_sub_cancel]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le hsP.le] at hv
        exact hHc_eq v ⟨hs.1.trans hv.1, hv.2⟩
      linarith
    have hle := hH_le s ⟨hs.1, hsP⟩
    rw [hcongr, mul_zero] at hle
    exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))

/-! ## Section 5: Explicit minimizing Clairaut geodesics & 2D Fourier decoupling -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Riemannian geodesic X-ray line integral of `f` along a `C¹` curve `(γ, γ')` in
`(B_R, n(‖x‖)² |dx|²)`. Notice `geodesicXRayIntegral n (fun _ => 1) γ γ' = radialLen n γ γ'`. -/
def geodesicXRayIntegral (n : ℝ → ℝ) (f : V → ℝ) (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (γ t) * n ‖γ t‖ * ‖γ' t‖

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem geodesicXRayIntegral_one (n : ℝ → ℝ) (γ γ' : ℝ → V) :
    geodesicXRayIntegral n (fun _ => 1) γ γ' = radialLen n γ γ' := by
  simp [geodesicXRayIntegral, radialLen]

theorem exists_clairaut_radial_inv {n ρ' : ℝ → ℝ} {R p : ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π) :
    let r_p := turn n R p
    let Φ := rayAngle n R p / 2
    let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
    let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
    ∃ r_rad : ℝ → ℝ,
      (∀ β ∈ Icc 0 Φ, r_rad β ∈ Icc r_p R ∧ ψ (r_rad β) = β) ∧
      (∀ r ∈ Icc r_p R, r_rad (ψ r) = r) ∧
      ContinuousOn r_rad (Icc 0 Φ) ∧
      r_rad 0 = r_p ∧ r_rad Φ = R ∧
      (∀ β ∈ Icc 0 Φ, HasDerivWithinAt r_rad (g_rad (r_rad β)) (Icc 0 Φ) β) := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, -, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p with hrpdef
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith⟩
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s with hψdef
  have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
  have hψ_R : ψ R = Φ := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
      rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r z => 1 / (r * √(z ^ 2 - p ^ 2)))]
    have hmul : (2 * p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        ∫ r in Ioo r_p R, p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      rw [show 2 * p * (∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    rw [hmul]
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]; exact hp.2
    have hsq : 0 < √(rhoE n R s ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
    exact (mul_pos hs0 hsq).ne'
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hAi.mono_set (Ioc_subset_Ioc_right hr.2)))
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r := fun r hr => by
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hsq : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
      rw [rhoE_eq hrI]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [hfψdef]; positivity
  have hψ_mono : StrictMonoOn ψ (Icc r_p R) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := f_ψ) (convex_Icc r_p R) hψ_cont
      (fun r hr => by rw [interior_Icc] at hr; exact (hψ_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; exact hfψ_pos r ⟨hr.1, hr.2.le⟩)
  obtain ⟨r_rad, hr_mem, hrr_inv, hr_mono, hr_cont⟩ :=
    exists_strictMono_inv hrp.2.le hψ_cont hψ_mono
  rw [hψ_0, hψ_R] at hr_mem hr_mono hr_cont
  have hr_0 : r_rad 0 = r_p := by rw [← hψ_0]; exact hrr_inv r_p ⟨le_rfl, hrp.2.le⟩
  have hr_Φ : r_rad Φ = R := by rw [← hψ_R]; exact hrr_inv R ⟨hrp.2.le, le_rfl⟩
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p with hgraddef
  have hgrad_0 : g_rad r_p = 0 := by
    simp [hgraddef, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  have hr_deriv : ∀ β ∈ Icc 0 Φ, HasDerivWithinAt r_rad (g_rad (r_rad β)) (Icc 0 Φ) β := by
    intro β hβ
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
    · rw [hr_0, hgrad_0, hasDerivWithinAt_iff_tendsto_slope]
      have hset : Icc (0 : ℝ) Φ \ {0} = Ioc 0 Φ := by
        ext z; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
      rw [hset]
      have hup_tendsto : Tendsto
          (fun b => R * √(rhoE n R (r_rad b) ^ 2 - p ^ 2) / p) (𝓝[Ioc 0 Φ] 0) (𝓝 0) := by
        have h1 : Tendsto (fun b => R * √(rhoE n R (r_rad b) ^ 2 - p ^ 2) / p)
            (𝓝[Icc 0 Φ] 0) (𝓝 (R * √(rhoE n R (r_rad 0) ^ 2 - p ^ 2) / p)) :=
          ((continuous_const.mul
            (((hcE.pow 2).sub continuous_const).sqrt)).div_const p).continuousAt
            |>.comp_continuousWithinAt (hr_cont 0 ⟨le_rfl, hΦI.1.le⟩)
        have hval : R * √(rhoE n R (r_rad 0) ^ 2 - p ^ 2) / p = 0 := by
          rw [hr_0, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]; simp
        rw [hval] at h1
        exact h1.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [slope_def_field, sub_zero, hr_0]
        exact div_nonneg (sub_nonneg.2 (hr_mem b (Ioc_subset_Icc_self hb)).1.1) hb.1.le
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [slope_def_field, sub_zero, hr_0]
        set r := r_rad b
        have hrI' : r ∈ Icc r_p R := (hr_mem b (Ioc_subset_Icc_self hb)).1
        have hrgt : r_p < r := by
          rw [← hr_0]; exact hr_mono ⟨le_rfl, hΦI.1.le⟩ (Ioc_subset_Icc_self hb) hb.1
        have hψb : ψ r = b := (hr_mem b (Ioc_subset_Icc_self hb)).2
        have hρgt : p < rho n r := by
          rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨(hrp.1.trans hrgt).le, hrI'.2⟩ hrgt
        have hrt_pos : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
          rw [rhoE_eq ⟨(hrp.1.trans hrgt).le, hrI'.2⟩]; exact sqrt_pos.2 (by nlinarith [hp.1])
        have hlow : (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) ≤ b := by
          rw [← hψb, hψdef]; dsimp only
          rw [intervalIntegral.integral_of_le hrI'.1, integral_Ioc_eq_integral_Ioo]
          have hconst : (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) =
              ∫ _ in Ioo r_p r, (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hrI'.1]
          rw [hconst]
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            ((hAi.mono_set (Ioc_subset_Ioc_right hrI'.2)).mono_set Ioo_subset_Ioc_self)
            measurableSet_Ioo fun s hs => ?_
          have hs0 : 0 < s := hrp.1.trans hs.1
          have hsI : s ∈ Icc 0 R := ⟨hs0.le, hs.2.le.trans hrI'.2⟩
          have hρs : p < rhoE n R s := by
            rw [rhoE_eq hsI, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hsI hs.1
          have hρle : rhoE n R s ≤ rhoE n R r := by
            rw [rhoE_eq hsI, rhoE_eq ⟨(hrp.1.trans hrgt).le, hrI'.2⟩]
            exact (hm ⟨hs0.le, hs.2.le.trans hrI'.2⟩ ⟨(hrp.1.trans hrgt).le, hrI'.2⟩ hs.2).le
          have hrt_le : √(rhoE n R s ^ 2 - p ^ 2) ≤ √(rhoE n R r ^ 2 - p ^ 2) :=
            sqrt_le_sqrt (by nlinarith [hp.1])
          have hden_le : s * √(rhoE n R s ^ 2 - p ^ 2) ≤ R * √(rhoE n R r ^ 2 - p ^ 2) :=
            mul_le_mul (hs.2.le.trans hrI'.2) hrt_le (sqrt_nonneg _) hR.le
          have hden_pos : 0 < s * √(rhoE n R s ^ 2 - p ^ 2) :=
            mul_pos hs0 (sqrt_pos.2 (by nlinarith [hp.1]))
          exact div_le_div_of_nonneg_left hp.1.le hden_pos hden_le
        rw [div_le_iff₀ hb.1]
        have h1 : (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) *
            (R * √(rhoE n R r ^ 2 - p ^ 2) / p) ≤ b * (R * √(rhoE n R r ^ 2 - p ^ 2) / p) :=
          mul_le_mul_of_nonneg_right hlow (by positivity)
        have hcancel : (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) *
            (R * √(rhoE n R r ^ 2 - p ^ 2) / p) = r - r_p := by
          field_simp [hp.1.ne', hR.ne', hrt_pos.ne']
        linarith
    · set r := r_rad β
      have hrI : r ∈ Icc r_p R := (hr_mem β hβ).1
      have hψβ : ψ r = β := (hr_mem β hβ).2
      have hrgt : r_p < r := by rw [← hr_0]; exact hr_mono ⟨le_rfl, hΦI.1.le⟩ hβ hβ0
      have hd_ψ : HasDerivWithinAt ψ (f_ψ r) (Icc r_p R) r :=
        (hψ_deriv r ⟨hrgt, hrI.2⟩).hasDerivWithinAt
      have hfψ_r : f_ψ r ≠ 0 := (hfψ_pos r ⟨hrgt, hrI.2⟩).ne'
      have hinv_eq : (f_ψ r)⁻¹ = g_rad r := by
        simp only [hfψdef, hgraddef]; field_simp
      rw [← hinv_eq]
      have hslope_ψ : Tendsto (slope ψ r) (𝓝[Icc r_p R \ {r}] r) (𝓝 (f_ψ r)) :=
        hasDerivWithinAt_iff_tendsto_slope.1 hd_ψ
      have hrad_tendsto : Tendsto r_rad (𝓝[Icc 0 Φ \ {β}] β) (𝓝[Icc r_p R \ {r}] r) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(hr_cont β hβ).mono_left (nhdsWithin_mono β sdiff_subset), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with b hb
        refine ⟨(hr_mem b hb.1).1, fun h => hb.2 ?_⟩
        have hb' : ψ (r_rad b) = b := (hr_mem b hb.1).2
        rw [h, hψβ] at hb'; exact hb'.symm
      have hinv_comp : Tendsto (fun b => (slope ψ r (r_rad b))⁻¹) (𝓝[Icc 0 Φ \ {β}] β)
          (𝓝 (f_ψ r)⁻¹) :=
        (hslope_ψ.comp hrad_tendsto).inv₀ hfψ_r
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine hinv_comp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb' : ψ (r_rad b) = b := (hr_mem b hb.1).2
      rw [slope_def_field, slope_def_field, hb', hψβ, inv_div]
  exact ⟨r_rad, hr_mem, hrr_inv, hr_cont, hr_0, hr_Φ, hr_deriv⟩

theorem clairaut_sym_radius_deriv {r_rad g_rad : ℝ → ℝ} {Φ r_p : ℝ}
    (hΦ0 : 0 < Φ) (hgrad_cont : Continuous g_rad) (hr_cont : ContinuousOn r_rad (Icc 0 Φ))
    (hr_0 : r_rad 0 = r_p) (hgrad_0 : g_rad r_p = 0)
    (hr_deriv : ∀ β ∈ Icc 0 Φ, HasDerivWithinAt r_rad (g_rad (r_rad β)) (Icc 0 Φ) β) :
    let R_sym : ℝ → ℝ := fun a => r_rad |a|
    let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
    ContinuousOn R_sym' (Icc (-Φ) Φ) ∧
      (∀ a ∈ Icc (-Φ) Φ, HasDerivWithinAt R_sym (R_sym' a) (Icc (-Φ) Φ) a) := by
  set R_sym : ℝ → ℝ := fun a => r_rad |a|
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  have hRsym'_cont : ContinuousOn R_sym' (Icc (-Φ) Φ) := by
    have hcont_pos : ContinuousOn R_sym' (Icc 0 Φ) :=
      (hgrad_cont.continuousOn.comp hr_cont (mapsTo_univ _ _)).congr fun a ha => by
        dsimp only [R_sym', Function.comp_apply]; rw [ite_eq_left ha.1]
    have hcont_neg : ContinuousOn R_sym' (Icc (-Φ) 0) := by
      have h1 : ContinuousOn (fun a => -(g_rad (r_rad (-a)))) (Icc (-Φ) 0) :=
        (hgrad_cont.continuousOn.comp (hr_cont.comp continuousOn_neg fun a ha =>
          ⟨by linarith [ha.2], by linarith [ha.1]⟩) (mapsTo_univ _ _)).neg
      refine h1.congr fun a ha => ?_
      dsimp only [R_sym']
      rcases eq_or_lt_of_le ha.2 with rfl | hneg
      · rw [ite_eq_left le_rfl, neg_zero, hr_0, hgrad_0, neg_zero]
      · rw [ite_eq_right (not_le.2 hneg)]
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦ0.le) hΦ0.le]
    intro a ha
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hnhds : Icc (-Φ) 0 ∈ 𝓝[Icc (-Φ) 0 ∪ Icc 0 Φ] a :=
        mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, hlt, fun z hz =>
          ⟨by rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦ0.le) hΦ0.le] at hz; exact hz.2.1,
            hz.1.le⟩⟩
      have ha1 : -Φ ≤ a := by
        rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦ0.le) hΦ0.le] at ha; exact ha.1
      exact (hcont_neg a ⟨ha1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    · exact (hcont_neg 0 ⟨neg_nonpos.2 hΦ0.le, le_rfl⟩).union (hcont_pos 0 ⟨le_rfl, hΦ0.le⟩)
    · have hnhds : Icc 0 Φ ∈ 𝓝[Icc (-Φ) 0 ∪ Icc 0 Φ] a :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hgt, fun z hz =>
          ⟨hz.1.le, by rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦ0.le) hΦ0.le] at hz
                       exact hz.2.2⟩⟩
      have ha2 : a ≤ Φ := by
        rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦ0.le) hΦ0.le] at ha; exact ha.2
      exact (hcont_pos a ⟨hgt.le, ha2⟩).mono_of_mem_nhdsWithin hnhds
  have hRsym_deriv : ∀ a ∈ Icc (-Φ) Φ, HasDerivWithinAt R_sym (R_sym' a) (Icc (-Φ) Φ) a := by
    intro a ha
    have hpos_d : ∀ b ∈ Icc 0 Φ, HasDerivWithinAt R_sym (g_rad (r_rad b)) (Icc 0 Φ) b := fun b hb =>
      (hr_deriv b hb).congr (fun z hz => by simp [R_sym, abs_of_nonneg hz.1])
        (by simp [R_sym, abs_of_nonneg hb.1])
    have hneg_d : ∀ b ∈ Icc (-Φ) 0,
        HasDerivWithinAt R_sym (-(g_rad (r_rad (-b)))) (Icc (-Φ) 0) b := fun b hb => by
      have h1 : HasDerivWithinAt (fun z => r_rad (-z)) (g_rad (r_rad (-b)) * (-1)) (Icc (-Φ) 0) b :=
        (hr_deriv (-b) ⟨by linarith [hb.2], by linarith [hb.1]⟩).comp b
          (hasDerivAt_neg b).hasDerivWithinAt fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [mul_neg_one] at h1
      exact h1.congr (fun z hz => by simp [R_sym, abs_of_nonpos hz.2])
        (by simp [R_sym, abs_of_nonpos hb.2])
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hnhds : Icc (-Φ) 0 ∈ 𝓝[Icc (-Φ) Φ] a :=
        mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, hlt, fun z hz => ⟨hz.2.1, hz.1.le⟩⟩
      dsimp only [R_sym']; rw [ite_eq_right (not_le.2 hlt)]
      exact (hneg_d a ⟨ha.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    · have hd1 : HasDerivWithinAt R_sym 0 (Icc (-Φ) 0) 0 := by
        simpa [neg_zero, hr_0, hgrad_0] using hneg_d 0 ⟨neg_nonpos.2 hΦ0.le, le_rfl⟩
      have hd2 : HasDerivWithinAt R_sym 0 (Icc 0 Φ) 0 := by
        simpa [hr_0, hgrad_0] using hpos_d 0 ⟨le_rfl, hΦ0.le⟩
      have hunion := hd1.union hd2
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦ0.le) hΦ0.le] at hunion
      simpa [R_sym', hr_0, hgrad_0] using hunion
    · have hnhds : Icc 0 Φ ∈ 𝓝[Icc (-Φ) Φ] a :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hgt, fun z hz => ⟨hz.1.le, hz.2.2⟩⟩
      dsimp only [R_sym']; rw [ite_eq_left hgt.le]
      exact (hpos_d a ⟨hgt.le, ha.2⟩).mono_of_mem_nhdsWithin hnhds
  exact ⟨hRsym'_cont, hRsym_deriv⟩

omit [CompleteSpace V] in
theorem exists_clairaut_admissible_curve {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let r_p := turn n R p
    let Φ := rayAngle n R p / 2
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    ∃ (x y : V) (c : AdmissibleRadialCurve R x y) (r_rad : ℝ → ℝ),
      ‖x‖ = R ∧ ‖y‖ = R ∧ angle x y = rayAngle n R p ∧
      (∀ r ∈ Icc r_p R, r_rad (ψ r) = r) ∧
      ContinuousOn r_rad (Icc 0 Φ) ∧
      (∀ a ∈ Icc (-Φ) Φ, r_rad |a| ∈ Icc r_p R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.γ t = r_rad |(2 * t - 1) * Φ| • u_dir ((2 * t - 1) * Φ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (r_rad |(2 * t - 1) * Φ|) ^ 2 / p) * (2 * Φ)) := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, -, -, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p with hrpdef
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith⟩
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  obtain ⟨r_rad, hr_mem, hrr_inv, hr_cont, hr_0, hr_Φ, hr_deriv⟩ :=
    exists_clairaut_radial_inv hR hn hρd hρ'c hρ'pos hp hπ
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p with hgraddef
  have hgrad_cont : Continuous g_rad :=
    (continuous_id.mul (((hcE.pow 2).sub continuous_const).sqrt)).div_const p
  have hgrad_0 : g_rad r_p = 0 := by
    simp [hgraddef, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  obtain ⟨hRsym'_cont, hRsym_deriv⟩ :=
    clairaut_sym_radius_deriv hΦI.1 hgrad_cont hr_cont hr_0 hgrad_0 hr_deriv
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  have hu₂₁ : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, hu₁₂]
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ a : ℝ, ‖w_dir a‖ = 1 := fun a => by
    have hsq : ‖w_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ a : ℝ, inner ℝ (u_dir a) (w_dir a) = 0 := fun a => by
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
    simp only [conj_trivial]; ring
  set x : V := R • u_dir (-Φ)
  set y : V := R • u_dir Φ
  have hx : ‖x‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hy : ‖y‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hang : angle x y = rayAngle n R p := by
    have hcos : inner ℝ x y = R ^ 2 * Real.cos (2 * Φ) := by
      dsimp only [x, y, u_dir]
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
      simp only [conj_trivial, Real.cos_neg, Real.sin_neg]
      have h1 : Real.cos Φ ^ 2 - Real.sin Φ ^ 2 = Real.cos (2 * Φ) := by
        linarith [Real.cos_two_mul Φ, Real.sin_sq_add_cos_sq Φ]
      rw [← h1]; ring
    have hca := cos_angle x y
    rw [hx, hy, hcos] at hca
    have hcos_eq : Real.cos (angle x y) = Real.cos (2 * Φ) := by
      rw [hca]; field_simp [hR.ne']
    have h1 := Real.injOn_cos ⟨angle_nonneg x y, angle_le_pi x y⟩
      ⟨by linarith [hΦI.1], by linarith [hΦI.2]⟩ hcos_eq
    linarith [hΦdef]
  set R_sym : ℝ → ℝ := fun a => r_rad |a|
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  have hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, R_sym a ∈ Icc r_p R := fun a ha =>
    (hr_mem |a| ⟨abs_nonneg a, abs_le.2 ha⟩).1
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  let γ : ℝ → V := fun t => R_sym (α t) • u_dir (α t)
  let γ' : ℝ → V := fun t => (2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t := by
    intro t ht
    have hα_d : HasDerivWithinAt α (2 * Φ) (Icc 0 1) t := by
      have h1 := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      exact (by convert h1 using 1; ring : HasDerivAt α (2 * Φ) t).hasDerivWithinAt
    have hR_d : HasDerivWithinAt (fun s => R_sym (α s)) (R_sym' (α t) * (2 * Φ)) (Icc 0 1) t :=
      (hRsym_deriv (α t) (hα_mem t ht)).comp t hα_d hα_mem
    have hu_d : HasDerivAt u_dir (w_dir (α t)) (α t) :=
      ((Real.hasDerivAt_cos (α t)).smul_const u₁).add ((Real.hasDerivAt_sin (α t)).smul_const u₂)
    have hu_comp : HasDerivWithinAt (fun s => u_dir (α s)) ((2 * Φ) • w_dir (α t)) (Icc 0 1) t :=
      hu_d.hasDerivWithinAt.scomp t hα_d (mapsTo_univ _ _)
    have hsmul := hR_d.smul hu_comp
    have heq : R_sym (α t) • (2 * Φ) • w_dir (α t) + (R_sym' (α t) * (2 * Φ)) • u_dir (α t) =
        γ' t := by
      dsimp only [γ']; module
    rwa [heq] at hsmul
  have hγ'_cont : ContinuousOn γ' (Icc 0 1) := by
    have hα_c : ContinuousOn α (Icc 0 1) :=
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
    have hR_c : ContinuousOn (fun t => R_sym (α t)) (Icc 0 1) :=
      (hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩).comp
        hα_c hα_mem
    have hR'_c : ContinuousOn (fun t => R_sym' (α t)) (Icc 0 1) := hRsym'_cont.comp hα_c hα_mem
    have hu_c : ContinuousOn (fun t => u_dir (α t)) (Icc 0 1) :=
      ((Real.continuous_cos.continuousOn.comp hα_c (mapsTo_univ _ _)).smul continuousOn_const).add
        ((Real.continuous_sin.continuousOn.comp hα_c (mapsTo_univ _ _)).smul continuousOn_const)
    have hw_c : ContinuousOn (fun t => w_dir (α t)) (Icc 0 1) :=
      (((Real.continuous_sin.continuousOn.comp hα_c (mapsTo_univ _ _)).neg).smul
        continuousOn_const).add
        ((Real.continuous_cos.continuousOn.comp hα_c (mapsTo_univ _ _)).smul continuousOn_const)
    exact continuousOn_const.smul ((hR'_c.smul hu_c).add (hR_c.smul hw_c))
  have hγ_rad : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = R_sym (α t) := fun t ht => by
    have hr0 : 0 < R_sym (α t) := hrp.1.trans_le (hRsym_mem (α t) (hα_mem t ht)).1
    change ‖R_sym (α t) • u_dir (α t)‖ = R_sym (α t)
    rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
  let c : AdmissibleRadialCurve R x y := {
    γ := γ
    γ' := γ'
    hasDeriv := hγ_deriv
    cont_deriv := hγ'_cont
    in_ball := fun t ht => by rw [hγ_rad t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).2
    start_eq := by
      change R_sym (α 0) • u_dir (α 0) = x
      have h0 : α 0 = -Φ := by simp [α]
      rw [h0]; simp only [R_sym, abs_neg, abs_of_pos hΦI.1]; rw [hΦdef, hr_Φ]
    end_eq := by
      change R_sym (α 1) • u_dir (α 1) = y
      have h1 : α 1 = Φ := by simp [α]; ring
      rw [h1]; simp only [R_sym, abs_of_pos hΦI.1]; rw [hΦdef, hr_Φ]
  }
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (r_rad |α t|) ^ 2 / p) * (2 * Φ) := by
    intro t ht
    set a := α t
    have ha : a ∈ Icc (-Φ) Φ := hα_mem t ht
    have hr_mem_t : R_sym a ∈ Icc r_p R := hRsym_mem a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le hr_mem_t.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hr_mem_t.2⟩
    have hρge : p ≤ rhoE n R (R_sym a) := by
      rw [rhoE_eq hrI, ← hρrp]
      rcases eq_or_lt_of_le hr_mem_t.1 with hEq | hLt
      · rw [← hEq]
      · exact (hm ⟨hrp.1.le, hrp.2.le⟩ hrI hLt).le
    have hR'_sq : R_sym' a ^ 2 = R_sym a ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
      have hsq : R_sym' a ^ 2 = g_rad (R_sym a) ^ 2 := by
        dsimp only [R_sym', R_sym]
        split_ifs with h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (lt_of_not_ge h0), neg_sq]
      rw [hsq, hgraddef, div_pow, mul_pow, sq_sqrt (by nlinarith [hp.1])]
    have hsum_sq : R_sym' a ^ 2 + R_sym a ^ 2 = (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
      rw [hR'_sq]; field_simp [hp.1.ne']; ring
    have hvec_norm : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ =
        R_sym a * rhoE n R (R_sym a) / p := by
      have hsq : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ ^ 2 =
          (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
        exact hsum_sq
      have hρpos : 0 < rhoE n R (R_sym a) := hp0.trans_le hρge
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have hγ'_norm : ‖γ' t‖ = (2 * Φ) * (R_sym a * rhoE n R (R_sym a) / p) := by
      change ‖(2 * Φ) • (R_sym' a • u_dir a + R_sym a • w_dir a)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hΦI.1]), hvec_norm]
    have hn_eq : n (R_sym a) = rhoE n R (R_sym a) / R_sym a := by
      rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
    change n ‖γ t‖ * ‖γ' t‖ = _
    rw [hγ_rad t ht, hγ'_norm, hn_eq]
    dsimp only [R_sym] at hr0 ⊢
    field_simp [hr0.ne', hp0.ne']
  exact ⟨x, y, c, r_rad, hx, hy, hang, hrr_inv, hr_cont, hRsym_mem,
    fun t _ => rfl, hspeed⟩

/-- **Explicit minimizing Clairaut geodesic with X-ray evaluation.**
Given a simple Herglotz radial index `n` on `[0, R]`, an orthonormal pair `(u₁, u₂)` in `V`,
a ray parameter `p ∈ (0, ρ(R))`, and a continuous function `f : V → ℝ` on `closedBall 0 R`,
there exist boundary points `x, y ∈ sphere 0 R` in `span {u₁, u₂}` and an admissible `C¹`
minimizing geodesic `c : AdmissibleRadialCurve R x y` (achieving `radialLen = radialBdryDist`)
whose geodesic X-ray integral equals the even-symmetrized radial integral along `(u₁, u₂)`. -/
theorem exists_minimizing_clairaut_xray {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R)) :
    ∃ (x y : V) (c : AdmissibleRadialCurve R x y),
      x ∈ Metric.sphere (0 : V) R ∧ y ∈ Metric.sphere (0 : V) R ∧
      radialLen n c.γ c.γ' = radialBdryDist n R x y ∧
      geodesicXRayIntegral n f c.γ c.γ' =
        ∫ r in Ioo (turn n R p) R,
          (f (r • (Real.cos (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • u₁ +
              Real.sin (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • u₂)) +
           f (r • (Real.cos (-(∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) • u₁ +
              Real.sin (-(∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) • u₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, -, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦ0 : 0 < Φ := by rw [hΦdef]; linarith
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s with hψdef
  have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
  have hψ_R : ψ R = Φ := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
      rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r z => 1 / (r * √(z ^ 2 - p ^ 2)))]
    have hmul : (2 * p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        ∫ r in Ioo r_p R, p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      rw [show 2 * p * (∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    exact hmul.symm
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]; exact hp.2
    exact (mul_pos hs0 (sqrt_pos.2 (by nlinarith [hp.1]))).ne'
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hAi.mono_set (Ioc_subset_Ioc_right hr.2)))
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r := fun r hr => by
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hsq : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
      rw [rhoE_eq hrI]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [hfψdef]; positivity
  have hψ_mono : StrictMonoOn ψ (Icc r_p R) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := f_ψ) (convex_Icc r_p R) hψ_cont
      (fun r hr => by rw [interior_Icc] at hr; exact (hψ_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; exact hfψ_pos r ⟨hr.1, hr.2.le⟩)
  obtain ⟨x, y, c, r_rad, hx, hy, hang, hrr_inv, hr_cont, hRsym_mem, hγ_eq, hspeed⟩ :=
    exists_clairaut_admissible_curve hR hn hρd hρ'c hρ'pos hp hπ hu₁ hu₂ hu₁₂
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  have eval_weighted : ∀ F : V → ℝ, ContinuousOn F (Metric.closedBall 0 R) →
      geodesicXRayIntegral n F c.γ c.γ' =
        ∫ r in Ioo r_p R,
          (F (r • u_dir (ψ r)) + F (r • u_dir (-(ψ r)))) *
            (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
    intro F hF
    let G : ℝ → ℝ := fun a => F (r_rad |a| • u_dir a) * (rhoE n R (r_rad |a|) ^ 2 / p)
    have hGcont : ContinuousOn G (Icc (-Φ) Φ) := by
      have h1 : ContinuousOn (fun a => r_rad |a|) (Icc (-Φ) Φ) :=
        hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
      have hu_c0 : ContinuousOn u_dir (Icc (-Φ) Φ) :=
        (Real.continuous_cos.continuousOn.smul continuousOn_const).add
          (Real.continuous_sin.continuousOn.smul continuousOn_const)
      have h2 : ContinuousOn (fun a => r_rad |a| • u_dir a) (Icc (-Φ) Φ) := h1.smul hu_c0
      have hmaps : MapsTo (fun a => r_rad |a| • u_dir a) (Icc (-Φ) Φ) (Metric.closedBall 0 R) := by
        intro a ha
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (hrp.1.trans_le (hRsym_mem a ha).1).le]
        exact (hRsym_mem a ha).2
      exact (hF.comp h2 hmaps).mul
        (((hcE.continuousOn.comp h1 (mapsTo_univ _ _)).pow 2).div_const p)
    unfold geodesicXRayIntegral
    have h1 : ∫ t in (0 : ℝ)..1, F (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖ =
        ∫ t in (0 : ℝ)..1, (G ∘ α) t * (2 * Φ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [mul_assoc, hspeed t ht, hγ_eq t ht]
      simp only [Function.comp_apply, G, α]; ring
    rw [h1]
    have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := α) (f' := fun _ => 2 * Φ) (g := G) (a := 0) (b := 1)
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring)
      (fun _ _ => by linarith)
    rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
    have hiL : IntervalIntegrable G volume (-Φ) 0 :=
      (hGcont.mono (Icc_subset_Icc_right hΦ0.le)).intervalIntegrable_of_Icc (neg_nonpos.2 hΦ0.le)
    have hiR : IntervalIntegrable G volume 0 Φ :=
      (hGcont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦ0.le))).intervalIntegrable_of_Icc hΦ0.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hflip : ∫ a in (-Φ)..0, G a = ∫ a in (0 : ℝ)..Φ, G (-a) := by
      have h1' : ∫ a in (-Φ)..0, G a =
          -(∫ a in (-Φ)..0, ((fun u => G (-u)) ∘ fun a => -a) a * (-1)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun a _ => by simp
      rw [h1']
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => G (-u))
        (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
        (fun _ _ => by norm_num)
      rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
    rw [hflip]
    have hiL' : IntervalIntegrable (fun a => G (-a)) volume 0 Φ :=
      ((hGcont.comp continuousOn_neg fun a ha => ⟨by linarith [ha.2], by linarith [ha.1]⟩).mono
        (Icc_subset_Icc_left le_rfl)).intervalIntegrable_of_Icc hΦ0.le
    rw [← intervalIntegral.integral_add hiL' hiR]
    have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := fun a => G (-a) + G a) (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
    rw [hψ_0, hψ_R] at hsub2
    rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hψ_nn : 0 ≤ ψ r := by
      rw [← hψ_0]; exact (hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1).le
    have hrr : r_rad (ψ r) = r := hrr_inv r ⟨hr.1.le, hr.2.le⟩
    simp only [Function.comp_apply, G, abs_neg, abs_of_nonneg hψ_nn, hrr, hfψdef, rhoE_eq hrI, rho]
    have hrt_pos : 0 < √((r * n r) ^ 2 - p ^ 2) := by
      have hρgt : p < r * n r := by rw [← rho, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
      exact sqrt_pos.2 (by nlinarith [hp.1])
    field_simp [hp0.ne', hr0.ne', hrt_pos.ne']
    ring
  have hlen : radialLen n c.γ c.γ' = radialBdryDist n R x y := by
    rw [radialBdryDist_eq_rayTime hR hn hρd hρ'c hρ'pos hanti hp hπ hx hy hang,
      ← geodesicXRayIntegral_one, eval_weighted (fun _ => 1) continuousOn_const,
      rayTime, setIntegral_rhoE hR.le hp.1.le (fun r z => z ^ 2 / (r * √(z ^ 2 - p ^ 2)))]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    rw [rhoE_eq hrI, rho]
    field_simp [hr0.ne']; ring
  exact ⟨x, y, c, by simpa [Metric.mem_sphere, dist_zero_right] using hx,
    by simpa [Metric.mem_sphere, dist_zero_right] using hy, hlen, eval_weighted f hf⟩

/-! ## Section 6: `C²` Herglotz 3D curved-metric geodesic X-ray injectivity & witness -/

/-- A simple Herglotz radial medium whose radial-momentum derivative `ρ' = (r n(r))'` is Lipschitz
on `[0, R]` (satisfied by every `C²` or `C^{1,1}` simple Herglotz radial refractive index). -/
structure IsC2SimpleHerglotzRadial (n : ℝ → ℝ) (R : ℝ) : Prop where
  simple : IsSimpleHerglotzRadial n R
  exists_rho_deriv_lip : ∃ ρ' : ℝ → ℝ,
    (∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r) ∧
      ContinuousOn ρ' (Icc 0 R) ∧ (∀ r ∈ Icc 0 R, 0 < ρ' r) ∧
      ∃ Lρ' ≥ 0, ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |ρ' r₁ - ρ' r₂| ≤ Lρ' * |r₁ - r₂|

theorem exists_rho_inv_q_lipschitz {n ρ' : ℝ → ℝ} {R Lρ' : ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hLρ'_nn : 0 ≤ Lρ')
    (hρ'_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |ρ' r₁ - ρ' r₂| ≤ Lρ' * |r₁ - r₂|) :
    let P := rho n R
    ∃ (ρinv : ℝ → ℝ) (Lq : ℝ),
      (∀ w ∈ Icc 0 P, ρinv w ∈ Icc 0 R ∧ rho n (ρinv w) = w) ∧
      (∀ r ∈ Icc 0 R, ρinv (rho n r) = r) ∧
      StrictMonoOn ρinv (Icc 0 P) ∧
      ContinuousOn ρinv (Icc 0 P) ∧
      0 ≤ Lq ∧
      ContinuousOn (fun w => ρinv w * ρ' (ρinv w)) (Icc 0 P) ∧
      (∀ w₁ ∈ Icc 0 P, ∀ w₂ ∈ Icc 0 P,
        |ρinv w₁ * ρ' (ρinv w₁) - ρinv w₂ * ρ' (ρinv w₂)| ≤ Lq * |w₁ - w₂|) := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  set P := rho n R
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  obtain ⟨ρinv, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont⟩ :=
    exists_strictMono_inv hR.le hρ_cont hm
  rw [rho_zero] at hρinv_mem hρinv_mono hρinv_cont
  obtain ⟨r_min, hr_min, hρ'min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR.le⟩ hρ'c
  obtain ⟨r_max, hr_max, hρ'max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hR.le⟩ hρ'c
  set cmin := ρ' r_min
  set cmax := ρ' r_max
  have hcmin_pos : 0 < cmin := hρ'pos r_min hr_min
  have hρ'_ge : ∀ r ∈ Icc 0 R, cmin ≤ ρ' r := fun r hr => hρ'min hr
  have hρ'_le : ∀ r ∈ Icc 0 R, ρ' r ≤ cmax := fun r hr => hρ'max hr
  have hcmax_pos : 0 < cmax := hcmin_pos.trans_le (hρ'_le r_min hr_min)
  have hρ_lower : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, r₁ ≤ r₂ →
      cmin * (r₂ - r₁) ≤ rho n r₂ - rho n r₁ := by
    intro r₁ hr₁ r₂ hr₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (rho n) ρ' hlt
        (hρ_cont.mono (Icc_subset_Icc hr₁.1 hr₂.2))
        fun r hr => (hρd r ⟨hr₁.1.trans hr.1.le, hr.2.le.trans hr₂.2⟩).hasDerivAt
          (Icc_mem_nhds (hr₁.1.trans_lt hr.1) (hr.2.trans_le hr₂.2))
      have hξI : ξ ∈ Icc 0 R := ⟨hr₁.1.trans hξ.1.le, hξ.2.le.trans hr₂.2⟩
      have heq : rho n r₂ - rho n r₁ = ρ' ξ * (r₂ - r₁) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right (hρ'_ge ξ hξI) (sub_nonneg.2 h12)
  have hρinv_lip : ∀ w₁ ∈ Icc 0 P, ∀ w₂ ∈ Icc 0 P,
      |ρinv w₁ - ρinv w₂| ≤ (1 / cmin) * |w₁ - w₂| := by
    intro w₁ hw₁ w₂ hw₂
    rcases le_total w₁ w₂ with h12 | h21
    · have hr12 : ρinv w₁ ≤ ρinv w₂ := hρinv_mono.monotoneOn hw₁ hw₂ h12
      have hlow := hρ_lower (ρinv w₁) (hρinv_mem w₁ hw₁).1 (ρinv w₂) (hρinv_mem w₂ hw₂).1 hr12
      rw [(hρinv_mem w₁ hw₁).2, (hρinv_mem w₂ hw₂).2] at hlow
      rw [abs_of_nonpos (sub_nonpos.2 hr12), abs_of_nonpos (sub_nonpos.2 h12), neg_sub, neg_sub,
        one_div_mul_eq_div, le_div_iff₀ hcmin_pos, mul_comm]
      exact hlow
    · have hr21 : ρinv w₂ ≤ ρinv w₁ := hρinv_mono.monotoneOn hw₂ hw₁ h21
      have hlow := hρ_lower (ρinv w₂) (hρinv_mem w₂ hw₂).1 (ρinv w₁) (hρinv_mem w₁ hw₁).1 hr21
      rw [(hρinv_mem w₁ hw₁).2, (hρinv_mem w₂ hw₂).2] at hlow
      rw [abs_of_nonneg (sub_nonneg.2 hr21), abs_of_nonneg (sub_nonneg.2 h21),
        one_div_mul_eq_div, le_div_iff₀ hcmin_pos, mul_comm]
      exact hlow
  let Lq : ℝ := (cmax + R * Lρ') / cmin
  have hLq_nn : 0 ≤ Lq := by positivity
  have hq_cont : ContinuousOn (fun w => ρinv w * ρ' (ρinv w)) (Icc 0 P) :=
    hρinv_cont.mul (hρ'c.comp hρinv_cont fun w hw => (hρinv_mem w hw).1)
  have hq_lip : ∀ w₁ ∈ Icc 0 P, ∀ w₂ ∈ Icc 0 P,
      |ρinv w₁ * ρ' (ρinv w₁) - ρinv w₂ * ρ' (ρinv w₂)| ≤ Lq * |w₁ - w₂| := by
    intro w₁ hw₁ w₂ hw₂
    set r₁ := ρinv w₁
    set r₂ := ρinv w₂
    have hr₁ : r₁ ∈ Icc 0 R := (hρinv_mem w₁ hw₁).1
    have hr₂ : r₂ ∈ Icc 0 R := (hρinv_mem w₂ hw₂).1
    have hdr : |r₁ - r₂| ≤ (1 / cmin) * |w₁ - w₂| := hρinv_lip w₁ hw₁ w₂ hw₂
    have hdρ' : |ρ' r₁ - ρ' r₂| ≤ Lρ' * ((1 / cmin) * |w₁ - w₂|) :=
      (hρ'_lip r₁ hr₁ r₂ hr₂).trans (mul_le_mul_of_nonneg_left hdr hLρ'_nn)
    have hsp : r₁ * ρ' r₁ - r₂ * ρ' r₂ = (r₁ - r₂) * ρ' r₁ + r₂ * (ρ' r₁ - ρ' r₂) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hρ'pos r₁ hr₁), abs_of_nonneg hr₂.1]
    have ht1 : |r₁ - r₂| * ρ' r₁ ≤ ((1 / cmin) * |w₁ - w₂|) * cmax :=
      mul_le_mul hdr (hρ'_le r₁ hr₁) (hρ'pos r₁ hr₁).le (by positivity)
    have ht2 : r₂ * |ρ' r₁ - ρ' r₂| ≤ R * (Lρ' * ((1 / cmin) * |w₁ - w₂|)) :=
      mul_le_mul hr₂.2 hdρ' (abs_nonneg _) hR.le
    have hsum : ((1 / cmin) * |w₁ - w₂|) * cmax + R * (Lρ' * ((1 / cmin) * |w₁ - w₂|)) =
        Lq * |w₁ - w₂| := by
      dsimp only [Lq]; field_simp [hcmin_pos.ne']
    linarith
  exact ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩

omit [CompleteSpace V] in
theorem plane_mode_continuousOn {R : ℝ} {e₁ e₂ : V} {f : V → ℝ} {trig : ℝ → ℝ}
    (hFpol_joint_cont : ContinuousOn
      (fun z : ℝ × ℝ => f (z.1 • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)))
      (Icc 0 R ×ˢ Icc 0 (2 * π)))
    (htrig_cont : Continuous trig) :
    ContinuousOn
      (fun r => ∫ φ in (0 : ℝ)..2 * π,
        f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ) (Icc 0 R) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hjoint : ContinuousOn
      (fun z : ℝ × ℝ => f (z.1 • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)) * trig z.2)
      (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
    hFpol_joint_cont.mul (htrig_cont.comp continuous_snd).continuousOn
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
  refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
    (div_pos hδ (by positivity))
  refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
  rw [Real.dist_eq]
  have hc_r : ContinuousOn
      (fun φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ) (Icc 0 (2 * π)) :=
    hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
  have hc_r' : ContinuousOn
      (fun φ => f (r' • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ) (Icc 0 (2 * π)) :=
    hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
  rw [← intervalIntegral.integral_sub (hc_r'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
    (hc_r.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
  have hmon := intervalIntegral.integral_mono_on h2pi.le
    ((hc_r'.sub hc_r).abs.intervalIntegrable_of_Icc h2pi.le)
    (intervalIntegrable_const (μ := volume) (c := δ / (2 * π + 1))) fun φ hφ => by
      have hd : dist (r', φ) (r, φ) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr'
      have hlt := hη (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd
      exact (by simpa [Real.dist_eq] using hlt.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
  calc ∫ φ in (0 : ℝ)..2 * π,
        |f (r' • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ -
          f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ|
      ≤ 2 * π * (δ / (2 * π + 1)) := hmon
    _ < (2 * π + 1) * (δ / (2 * π + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
    _ = δ := mul_div_cancel₀ δ (by positivity)

theorem plane_fourier_shift_combine {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * π)) (k : ℕ) (isSin : Bool) (δ : ℝ) :
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    ∫ φ₀ in (0 : ℝ)..2 * π, (g (φ₀ + δ) + g (φ₀ - δ)) * trig φ₀ =
      2 * Real.cos ((k : ℝ) * δ) * ∫ θ in (0 : ℝ)..2 * π, g θ * trig θ := by
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have htrig_per : Function.Periodic trig (2 * π) := by
    intro φ; dsimp only [trig]; split_ifs
    · rw [mul_add, Real.sin_add_nat_mul_two_pi]
    · rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hi_p : IntervalIntegrable (fun φ₀ => g (φ₀ + δ) * trig φ₀) volume 0 (2 * π) :=
    ((hg_cont.comp (continuous_id.add continuous_const)).mul htrig_cont).intervalIntegrable _ _
  have hi_m : IntervalIntegrable (fun φ₀ => g (φ₀ - δ) * trig φ₀) volume 0 (2 * π) :=
    ((hg_cont.comp (continuous_id.sub continuous_const)).mul htrig_cont).intervalIntegrable _ _
  have hadd_eq : ∫ φ₀ in (0 : ℝ)..2 * π, (g (φ₀ + δ) + g (φ₀ - δ)) * trig φ₀ =
      (∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ + δ) * trig φ₀) +
        ∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ - δ) * trig φ₀ := by
    rw [← intervalIntegral.integral_add hi_p hi_m]
    refine intervalIntegral.integral_congr fun φ₀ _ => by ring
  have hshift : ∀ s : ℝ, ∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ + s) * trig φ₀ =
      ∫ θ in (0 : ℝ)..2 * π, g θ * trig (θ - s) := fun s => by
    have h1 := intervalIntegral.integral_comp_add_right
      (f := fun θ => g θ * trig (θ - s)) (a := 0) (b := 2 * π) s
    have hper : Function.Periodic (fun θ => g θ * trig (θ - s)) (2 * π) := fun θ => by
      simp only [hg_per θ, show θ + 2 * π - s = (θ - s) + 2 * π by ring]; rw [htrig_per]
    have h2 := hper.intervalIntegral_add_eq s 0
    rw [zero_add] at h2
    rw [show (0 : ℝ) + s = s by ring, add_comm (2 * π) s] at h1
    have hcongr : ∫ x in (0 : ℝ)..2 * π, g (x + s) * trig (x + s - s) =
        ∫ x in (0 : ℝ)..2 * π, g (x + s) * trig x :=
      intervalIntegral.integral_congr fun x _ => by rw [add_sub_cancel_right]
    linarith
  have hshift_m : ∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ - δ) * trig φ₀ =
      ∫ θ in (0 : ℝ)..2 * π, g θ * trig (θ + δ) := by
    simpa [sub_eq_add_neg] using hshift (-δ)
  dsimp only
  rw [hadd_eq, hshift δ, hshift_m]
  have hi1 : IntervalIntegrable (fun θ => g θ * trig (θ - δ)) volume 0 (2 * π) :=
    (hg_cont.mul (htrig_cont.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => g θ * trig (θ + δ)) volume 0 (2 * π) :=
    (hg_cont.mul (htrig_cont.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi1 hi2]
  have hcomb : ∀ θ : ℝ,
      g θ * trig (θ - δ) + g θ * trig (θ + δ) =
        (2 * Real.cos ((k : ℝ) * δ)) * (g θ * trig θ) := fun θ => by
    dsimp only [trig]; split_ifs
    · rw [mul_sub, mul_add, Real.sin_sub, Real.sin_add]; ring
    · rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hcomb, intervalIntegral.integral_const_mul]; rfl

theorem plane_mode_radial_eq_zero {n ρ' : ℝ → ℝ} {R p : ℝ} {e₁ e₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        geodesicXRayIntegral n f c.γ c.γ' = 0)
    (k : ℕ) (isSin : Bool) :
    let r_p := turn n R p
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r =>
      ∫ φ in (0 : ℝ)..2 * π, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ
    ∫ r in Ioo r_p R,
      (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r = 0 := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, hTi, -, -⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  let Fpol : ℝ → ℝ → ℝ := fun r φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Fpol r φ * trig φ
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hFpol_per : ∀ r : ℝ, Function.Periodic (Fpol r) (2 * π) := fun r φ => by
    simp only [Fpol, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hdir_norm : ∀ φ : ℝ, ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1 := fun φ => by
    have hsq : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hFpol_joint_cont : ContinuousOn (fun z : ℝ × ℝ => Fpol z.1 z.2)
      (Icc 0 R ×ˢ Icc 0 (2 * π)) := by
    have hmap_c : Continuous (fun z : ℝ × ℝ => z.1 • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)) :=
      continuous_fst.smul (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
    refine hf.comp hmap_c.continuousOn fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1, hdir_norm,
      mul_one]
    exact hz.1.2
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  have hray_zero : ∀ φ₀ : ℝ,
      ∫ r in Ioo r_p R,
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) = 0 := by
    intro φ₀
    let u₁ : V := Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂
    let u₂ : V := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
    have hu₁ : ‖u₁‖ = 1 := hdir_norm φ₀
    have hu₂ : ‖u₂‖ = 1 := by
      have hsq : ‖u₂‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
        linarith [Real.sin_sq_add_cos_sq φ₀]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
    have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
      have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
      simp only [conj_trivial]; ring
    obtain ⟨x, y, c, hx, hy, hmin, heval⟩ :=
      exists_minimizing_clairaut_xray hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂ hf
    have h0 := hxray x hx y hy c hmin
    rw [heval] at h0
    have hrot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
        Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
      dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hcongr : ∫ r in Ioo r_p R,
          (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) =
        ∫ r in Ioo r_p R,
          (f (r • (Real.cos (ψ r) • u₁ + Real.sin (ψ r) • u₂)) +
           f (r • (Real.cos (-(ψ r)) • u₁ + Real.sin (-(ψ r)) • u₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      rw [hrot (ψ r), hrot (-(ψ r)), ← sub_eq_add_neg]
    rw [hcongr]; exact h0
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let W : ℝ → ℝ := fun r => n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)
  let G2 : ℝ → ℝ → ℝ := fun φ₀ r => (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * W r * trig φ₀
  have hW_int : IntegrableOn W (Ioo r_p R) := by
    have h1 : IntegrableOn
        (fun r => (1 / 2 : ℝ) * (2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2))))
        (Ioo r_p R) := (hTi.mono_set Ioo_subset_Ioc_self).const_mul (1 / 2 : ℝ)
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioo
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    dsimp only [W]; rw [rhoE_eq hrI, rho]; field_simp [hr0.ne']
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p)
      (b := R) (f := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hG2_int : Integrable (Function.uncurry G2) (μφ.prod μr) := by
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hFpol_joint_cont
    have hMf_all : ∀ r ∈ Icc 0 R, ∀ φ : ℝ, |Fpol r φ| ≤ Mf := by
      intro r hr φ
      let k0 : ℤ := ⌊φ / (2 * π)⌋
      let φ' := φ - (k0 : ℝ) * (2 * π)
      have hφ' : φ' ∈ Icc 0 (2 * π) := by
        have hf1 := Int.floor_le (φ / (2 * π))
        have hf2 := Int.lt_floor_add_one (φ / (2 * π))
        exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
          by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
      have hper : Fpol r φ' = Fpol r φ := by
        simp only [Fpol, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      simpa [Real.norm_eq_abs, hper] using hMf (r, φ') ⟨hr, hφ'⟩
    have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf_all 0 ⟨le_rfl, hR.le⟩ 0)
    have hG2_aesm : AEStronglyMeasurable (Function.uncurry G2) (μφ.prod μr) := by
      have hcont : ContinuousOn (Function.uncurry G2) (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R) := by
        have hψ2 : ContinuousOn (fun z : ℝ × ℝ => ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hψ_cont.comp continuous_snd.continuousOn fun z hz => ⟨hz.2.1.le, hz.2.2.le⟩
        have hf_plus : ContinuousOn (fun z : ℝ × ℝ => Fpol z.2 (z.1 + ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hadd : ContinuousOn (fun z : ℝ × ℝ => z.1 + ψ z.2)
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.add hψ2
          have hmap : ContinuousOn
              (fun z : ℝ × ℝ => z.2 • (Real.cos (z.1 + ψ z.2) • e₁ +
                Real.sin (z.1 + ψ z.2) • e₂)) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            continuous_snd.continuousOn.smul
              (((Real.continuous_cos.continuousOn.comp hadd (mapsTo_univ _ _)).smul
                continuousOn_const).add
              ((Real.continuous_sin.continuousOn.comp hadd (mapsTo_univ _ _)).smul
                continuousOn_const))
          exact hf.comp hmap fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hdir_norm, mul_one]
            exact hz.2.2.le
        have hf_minus : ContinuousOn (fun z : ℝ × ℝ => Fpol z.2 (z.1 - ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hsub : ContinuousOn (fun z : ℝ × ℝ => z.1 - ψ z.2)
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.sub hψ2
          have hmap : ContinuousOn
              (fun z : ℝ × ℝ => z.2 • (Real.cos (z.1 - ψ z.2) • e₁ +
                Real.sin (z.1 - ψ z.2) • e₂)) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            continuous_snd.continuousOn.smul
              (((Real.continuous_cos.continuousOn.comp hsub (mapsTo_univ _ _)).smul
                continuousOn_const).add
              ((Real.continuous_sin.continuousOn.comp hsub (mapsTo_univ _ _)).smul
                continuousOn_const))
          exact hf.comp hmap fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hdir_norm, mul_one]
            exact hz.2.2.le
        have hW_c : ContinuousOn (fun z : ℝ × ℝ => W z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have h1 : ContinuousOn W (Ioo r_p R) := by
            have hsubI : Ioo r_p R ⊆ Icc 0 R :=
              Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hrp.1.le)
            refine (((hn.mono hsubI).pow 2).mul continuousOn_id).div
              (((hρ_cont.mono hsubI).pow 2).sub continuousOn_const).sqrt fun r hr => by
                have hρgt : p < rho n r := by
                  rw [← hρrp]
                  exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨(hrp.1.trans hr.1).le, hr.2.le⟩ hr.1
                exact (sqrt_pos.2 (by nlinarith only [hp.1, hρgt])).ne'
          exact h1.comp continuous_snd.continuousOn fun z hz => hz.2
        exact ((hf_plus.add hf_minus).mul hW_c).mul (htrig_cont.comp continuous_fst).continuousOn
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    have hdom : Integrable (fun z : ℝ × ℝ => (2 * Mf) * W z.2) (μφ.prod μr) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mul_prod hW_int
    refine hdom.mono' hG2_aesm ?_
    have hmem : ∀ᵐ z ∂(μφ.prod μr), z ∈ Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz
    have hW_nn : 0 ≤ W z.2 := div_nonneg (mul_nonneg (sq_nonneg _) (hrp.1.trans hz.2.1).le)
      (sqrt_nonneg _)
    have htr_le : |trig z.1| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hsum_le : |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)| ≤ 2 * Mf := by
      have hrI : z.2 ∈ Icc 0 R := ⟨(hrp.1.trans hz.2.1).le, hz.2.2.le⟩
      calc |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)|
          ≤ |Fpol z.2 (z.1 + ψ z.2)| + |Fpol z.2 (z.1 - ψ z.2)| := abs_add_le _ _
        _ ≤ Mf + Mf := add_le_add (hMf_all z.2 hrI _) (hMf_all z.2 hrI _)
        _ = 2 * Mf := by ring
    simp only [Function.uncurry, G2, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn]
    calc |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)| * W z.2 * |trig z.1|
        ≤ (2 * Mf) * W z.2 * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsum_le hW_nn) htr_le (abs_nonneg _)
            (by positivity)
      _ = 2 * Mf * W z.2 := mul_one _
  have hswap := MeasureTheory.integral_integral_swap hG2_int
  have hLHS : ∫ φ₀, ∫ r, G2 φ₀ r ∂μr ∂μφ = 0 := by
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ₀ => ?_)
    dsimp only [G2, μr, Pi.zero_apply]
    rw [MeasureTheory.integral_mul_const, hray_zero φ₀, zero_mul]
  have hRHS_zero : ∫ r, ∫ φ₀, G2 φ₀ r ∂μφ ∂μr = 0 := by linarith
  have h2 : ∫ r in Ioo r_p R, 2 * ((Real.cos ((k : ℝ) * ψ r) * W r) * mode r) = 0 := by
    rw [← hRHS_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    dsimp only [G2, μφ]
    have hpull : ∫ φ₀ in Ioo (0 : ℝ) (2 * π),
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * W r * trig φ₀ =
        W r * ∫ φ₀ in (0 : ℝ)..2 * π, (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * trig φ₀ := by
      rw [intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ₀ _ => by ring
    rw [hpull]
    have hc_f : Continuous (fun φ => Fpol r φ) := by
      have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
      have hmap : Continuous (fun φ : ℝ => r • (Real.cos φ • e₁ + Real.sin φ • e₂)) :=
        continuous_const.smul ((Real.continuous_cos.smul continuous_const).add
          (Real.continuous_sin.smul continuous_const))
      exact hf.comp_continuous hmap fun φ => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hrI.1,
          hdir_norm, mul_one]; exact hrI.2
    rw [plane_fourier_shift_combine hc_f (hFpol_per r) k isSin (ψ r)]
    dsimp only [mode]; ring
  rw [MeasureTheory.integral_const_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem plane_mode_volterra_eq_zero {n ρ' ρinv mode : ℝ → ℝ} {R p : ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hρinv_left : ∀ r ∈ Icc 0 R, ρinv (rho n r) = r)
    (hp : p ∈ Ioo 0 (rho n R)) (k : ℕ)
    (hradial_zero : ∫ r in Ioo (turn n R p) R,
      (Real.cos ((k : ℝ) * (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) *
        (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r = 0) :
    let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * mode (ρinv u)
    ∫ u in Ioo p (rho n R), (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
  obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * mode (ρinv u)
  let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  have hpsi_eq : ∀ r ∈ Ioo r_p R, ψ r = psiKern q p (rho n r) := by
    intro r hr
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := rho n) (f' := ρ') (g := fun w => p / (q w * √(w ^ 2 - p ^ 2)))
      (a := r_p) (b := r)
      (by rw [uIcc_of_le hr.1.le]; exact hρ_cont.mono (Icc_subset_Icc hrp.1.le hr.2.le))
      (fun s hs => by
        rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
        exact (hρd s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).hasDerivAt
          (Icc_mem_nhds (hrp.1.trans hs.1) (hs.2.trans hr.2)))
      (fun s hs => by
        rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
        exact (hρ'pos s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).le)
    rw [hρrp] at hsub
    rw [psiKern, ← hsub]
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hsI : s ∈ Icc 0 R := ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩
    simp only [Function.comp_apply, q, hρinv_left s hsI, rhoE_eq hsI]
    field_simp [(hρ'pos s hsI).ne']
  have hsub_vol := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := rho n) (f' := ρ')
    (g := fun u => (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)
    (a := r_p) (b := R)
    (by rw [uIcc_of_le hrp.2.le]; exact hρ_cont.mono (Icc_subset_Icc_left hrp.1.le))
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact (hρd r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hrp.1.trans hr.1) hr.2))
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact (hρ'pos r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).le)
  rw [hρrp] at hsub_vol
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le, ← hsub_vol,
    intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, ← hradial_zero]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
  simp only [Function.comp_apply, H, hρinv_left r hrI, ← hpsi_eq r hr]
  dsimp only [ψ]
  field_simp [(hρ'pos r hrI).ne']

/-- **2D equatorial-plane curved-metric geodesic X-ray injectivity.**
If a continuous function `f` on `closedBall 0 R` has vanishing Riemannian X-ray integral along
every length-minimizing `C¹` boundary-to-boundary curve in `(B_R, n(‖x‖)² |dx|²)` with endpoints
on `S_R ∩ span {e₁, e₂}`, then `f` vanishes on the entire 2D disk `B_R ∩ span {e₁, e₂}`. -/
theorem curved_herglotz_xray_injectivity_plane {n : ℝ → ℝ} {R : ℝ} {e₁ e₂ : V} {f : V → ℝ}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        geodesicXRayIntegral n f c.γ c.γ' = 0) :
    ∀ r ∈ Icc 0 R, ∀ φ : ℝ, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) = 0 := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := h.exists_rho_deriv_lip
  have hn : ContinuousOn n (Icc 0 R) := h.simple.cont
  have hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)) := h.simple.angle_strictAnti.antitoneOn
  have hm : StrictMonoOn (rho n) (Icc 0 R) := h.simple.strictMono hR
  set P := rho n R
  have hP0 : 0 < P := h.simple.rho_R_pos hR
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let Fpol : ℝ → ℝ → ℝ := fun r φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))
  have hdir_norm : ∀ φ : ℝ, ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1 := fun φ => by
    have hsq : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hFpol_joint_cont : ContinuousOn (fun z : ℝ × ℝ => Fpol z.1 z.2)
      (Icc 0 R ×ˢ Icc 0 (2 * π)) := by
    have hmap_c : Continuous (fun z : ℝ × ℝ => z.1 • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)) :=
      continuous_fst.smul (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
    refine hf.comp hmap_c.continuousOn fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1, hdir_norm,
      mul_one]
    exact hz.1.2
  have hmode_zero : ∀ (k : ℕ) (isSin : Bool),
      ∀ r ∈ Ioc 0 R,
        (∫ φ in (0 : ℝ)..2 * π,
          Fpol r φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ))) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Fpol r φ * trig φ
    have htrig_cont : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hmode_cont : ContinuousOn mode (Icc 0 R) :=
      plane_mode_continuousOn hFpol_joint_cont htrig_cont
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * mode (ρinv u)
    have hH_cont : ContinuousOn H (Icc 0 P) := by
      have h1 : ContinuousOn (fun u => n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) (Icc 0 P) :=
        (((hn.comp hρinv_cont fun u hu => (hρinv_mem u hu).1).pow 2).mul hρinv_cont).div
          (hρ'c.comp hρinv_cont fun u hu => (hρinv_mem u hu).1) fun u hu =>
            (hρ'pos _ (hρinv_mem u hu).1).ne'
      exact h1.mul (hmode_cont.comp hρinv_cont fun u hu => (hρinv_mem u hu).1)
    have hVolterra : ∀ p ∈ Ioo 0 P,
        ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
      intro p hp
      have hπ : rayAngle n R p < π := ((h.simple.exists_angle_inv hR).1 p hp).2
      have hrad := plane_mode_radial_eq_zero hR hn hρd hρ'c hρ'pos hanti hp hπ he₁ he₂ he₁₂
        hf hxray k isSin
      exact plane_mode_volterra_eq_zero hR hn hρd hρ'c hρ'pos hρinv_left hp k hrad
    intro r hr
    have hρr_pos : 0 < rho n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1; rwa [rho_zero] at this
    have hρr_le : rho n r ≤ P := hm.monotoneOn ⟨hr.1.le, hr.2⟩ ⟨hR.le, le_rfl⟩ hr.2
    let ε := min (rho n r / 2) (P / 2)
    have hε0 : 0 < ε := lt_min (half_pos hρr_pos) (half_pos hP0)
    have hεP : ε < P := (min_le_right _ _).trans_lt (half_lt_self hP0)
    have hρr_mem : rho n r ∈ Icc ε P := ⟨(min_le_left _ _).trans (half_le_self hρr_pos.le), hρr_le⟩
    have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw => by
      have hrw_pos : 0 < ρinv w := by
        have h0 : ρinv 0 = 0 := by simpa [rho_zero] using hρinv_left 0 ⟨le_rfl, hR.le⟩
        rw [← h0]; exact hρinv_mono ⟨le_rfl, hP0.le⟩ ⟨hε0.le.trans hw.1, hw.2⟩ (hε0.trans_le hw.1)
      exact mul_pos hrw_pos (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
    have hH0 := volterra_abel_cos_eq_zero k hε0 hεP hLq_nn
      (hq_cont.mono (Icc_subset_Icc_left hε0.le)) hq_pos_ε
      (fun w₁ hw₁ w₂ hw₂ => hq_lip w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩)
      (hH_cont.mono (Icc_subset_Icc_left hε0.le))
      (fun p hp => hVolterra p ⟨hε0.trans_le hp.1, hp.2⟩)
      (rho n r) hρr_mem
    have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
    dsimp only [H] at hH0
    rw [hρinv_left r hrI] at hH0
    have hnr_pos : 0 < n r := pos_of_mul_pos_right (show 0 < r * n r from hρr_pos) hr.1.le
    have hfac_pos : 0 < n r ^ 2 * r / ρ' r :=
      div_pos (mul_pos (sq_pos_of_pos hnr_pos) hr.1) (hρ'pos r hrI)
    exact (mul_eq_zero.1 hH0).resolve_left hfac_pos.ne'
  have hzero_pos : ∀ r ∈ Ioc 0 R, ∀ φ : ℝ, Fpol r φ = 0 := by
    intro r hr φ
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    let k0 : ℤ := ⌊φ / (2 * π)⌋
    let φ' := φ - (k0 : ℝ) * (2 * π)
    have hφ' : φ' ∈ Icc 0 (2 * π) := by
      have hf1 := Int.floor_le (φ / (2 * π))
      have hf2 := Int.lt_floor_add_one (φ / (2 * π))
      exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
        by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
    have hper : Fpol r φ = Fpol r φ' := by
      simp only [Fpol, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rw [hper]
    have hg_cont : ContinuousOn (Fpol r) (Icc 0 (2 * π)) :=
      hFpol_joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ => ⟨⟨hr.1.le, hr.2⟩, hθ⟩
    exact eq_zero_of_fourier_cos_sin_eq_zero hg_cont
      (fun k => by simpa using hmode_zero k false r hr)
      (fun k => by simpa using hmode_zero k true r hr) φ' hφ'
  intro r hr φ
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · have hlim : Tendsto (fun t : ℝ => Fpol t φ) (𝓝[>] 0) (𝓝 (Fpol 0 φ)) := by
      have hc : ContinuousOn (fun t : ℝ => Fpol t φ) (Icc 0 R) :=
        hf.comp (continuous_id.smul continuous_const).continuousOn fun t ht => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
            hdir_norm, mul_one]; exact ht.2
      have h1 : Tendsto (fun t : ℝ => Fpol t φ) (𝓝[Ioo 0 R] 0) (𝓝 (Fpol 0 φ)) :=
        (hc 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      exact h1.mono_left (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hR))
    have hzero_ev : (fun t : ℝ => Fpol t φ) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hR] with t ht
      exact hzero_pos t ⟨ht.1, ht.2.le⟩ φ
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ev.symm)
  · exact hzero_pos r ⟨hrpos, hr.2⟩ φ

/-- **Global 3D curved-metric geodesic X-ray injectivity (non-radial, arbitrary amplitude).**
For any `C²` simple Herglotz radial refractive index `n` on `[0, R]` and ANY continuous function
`f : EuclideanSpace ℝ (Fin 3) → ℝ` on `Metric.closedBall 0 R`, if the Riemannian arc-length
integral `∫₀¹ f(c.γ t) n(‖c.γ t‖) ‖c.γ' t‖ dt` vanishes along every minimizing `C¹`
boundary-to-boundary curve `c` in `(B_R, n(‖x‖)² |dx|²)`, then `f` vanishes identically on
`Metric.closedBall 0 R`. -/
theorem curved_herglotz_xray_injectivity_3D {n : ℝ → ℝ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        geodesicXRayIntegral n f c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · have hx0 : x = 0 := norm_eq_zero.1 h0.symm
    subst hx0
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
    simpa using curved_herglotz_xray_injectivity_plane hR h he₁ he₂ he₁₂ hf hxray 0
      ⟨le_rfl, hR.le⟩ 0
  · let e₁ : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hsum : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
      have h1 : ‖e₁‖ ^ 2 = ∑ i : Fin 3, ‖e₁ i‖ ^ 2 := EuclideanSpace.norm_sq_eq e₁
      rw [he₁, one_pow, Fin.sum_univ_three] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
    have hex : ∃ i : Fin 3, e₁ i ^ 2 < 1 := by
      by_contra hnot; push Not at hnot; linarith [hnot 0, hnot 1, hnot 2]
    obtain ⟨i, hi⟩ := hex
    let b_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    have hbi : ‖b_i‖ = 1 := by simp [b_i]
    have hbie₁ : inner ℝ b_i e₁ = e₁ i := by simp [b_i, EuclideanSpace.inner_single_left]
    let w := b_i - (e₁ i) • e₁
    have hwe₁ : inner ℝ w e₁ = 0 := by
      rw [inner_sub_left, inner_smul_left, hbie₁, real_inner_self_eq_norm_sq, he₁]
      simp only [conj_trivial, one_pow, mul_one, sub_self]
    have hw_sq : ‖w‖ ^ 2 = 1 - e₁ i ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_right, hbi, he₁, hbie₁, Real.norm_eq_abs]
      simp only [mul_one, sq_abs]; ring
    have hw_pos : 0 < ‖w‖ := by
      have : 0 < ‖w‖ ^ 2 := by linarith
      exact norm_pos_iff.2 fun h0 => by rw [h0, norm_zero] at this; norm_num at this
    let e₂ := ‖w‖⁻¹ • w
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by
      rw [real_inner_comm, inner_smul_left, hwe₁, mul_zero]
    have hx_eq : ‖x‖ • (Real.cos 0 • e₁ + Real.sin 0 • e₂) = x := by
      rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
      dsimp only [e₁]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [← hx_eq]
    exact curved_herglotz_xray_injectivity_plane hR h he₁ he₂ he₁₂ hf hxray ‖x‖ ⟨hpos.le, hx⟩ 0

/-- Every quadratic radial refractive index `quadIndex c₀ c₁ r = c₀ + c₁ r²` (`c₀ > 0, c₁ ≥ 0`,
arbitrary amplitude) satisfies `IsC2SimpleHerglotzRadial` on `[0, R]`. -/
theorem quadIndex_isC2SimpleHerglotzRadial {R c₀ c₁ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hc₁ : 0 ≤ c₁) : IsC2SimpleHerglotzRadial (quadIndex c₀ c₁) R := by
  have hρ'c : ContinuousOn (fun r : ℝ => c₀ + 3 * c₁ * r ^ 2) (Icc 0 R) :=
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).continuousOn
  refine ⟨quadIndex_isSimpleHerglotzRadial hR hc₀ hc₁,
    fun r => c₀ + 3 * c₁ * r ^ 2, ?_, hρ'c,
    fun r _ => by nlinarith [sq_nonneg r],
    6 * c₁ * R, by positivity, ?_⟩
  · intro r _
    have hfun : rho (quadIndex c₀ c₁) = fun s => c₀ * s + c₁ * s ^ 3 := by
      ext s; simp only [rho, quadIndex]; ring
    rw [hfun]
    have hd : HasDerivAt (fun s => c₀ * s + c₁ * s ^ 3) (c₀ + 3 * c₁ * r ^ 2) r := by
      have h1 := ((hasDerivAt_id' r).const_mul c₀).add (((hasDerivAt_pow 3 r).const_mul c₁))
      convert h1 using 1; push_cast; ring
    exact hd.hasDerivWithinAt
  · intro r₁ hr₁ r₂ hr₂
    have hdiff : (c₀ + 3 * c₁ * r₁ ^ 2) - (c₀ + 3 * c₁ * r₂ ^ 2) =
        3 * c₁ * (r₁ + r₂) * (r₁ - r₂) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by nlinarith [hr₁.1, hr₂.1])]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hr₁.2, hr₂.2]) (abs_nonneg _)

/-- Concrete non-near-flat 3D curved-metric geodesic X-ray injectivity witness for the strongly
curved radial metric `n(r) = 1 + 10 r²` on `B_R ⊂ ℝ³`. -/
theorem quadIndex_xray_injectivity_3D_example {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0 :=
  curved_herglotz_xray_injectivity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hf hxray

end MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
