/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/-!
# A quantitative Carleman estimate on a lens cap, with nonzero data (BR-12b, first rung)

`LensCapCarlemanInjectivity3D` proves injectivity on one lens cap from `LensCapCoercivity`, for
data that VANISH on the chords of the admissible cone. This file runs the same argument when the
data are only SMALL: the integral of `F` over every cone chord is at most `ε`.

## The argument

With `u = e^{D/h} F` and `T` an upper bound for the depth `D` on the cap:

* Above the layer `D ≤ S² h / (2 κ)` every launch of the form is in the cone, so its chord integral
  is at most `ε`, and the weight is at most `e^{2 T / h}`. In the layer the weight is at most
  `e^{S² / κ}` as before. So `|⟨A_h u, u⟩| ≤ V m B |S²| (e^{S²/κ} m L + e^{2T/h} ε)`, where `L`
  bounds the chord lengths (`abs_capForm_le_of_data`).
* `LensCapCoercivity` with the test function `e^{-D/h} ψ`, for `ψ` supported in `{D ≥ δ'}`, gives
  for every small `h` a bound on `(∫ ψ F)²` by `e^{-2δ'/h}` times a polynomial in `1/h` times the
  bound above (`exists_pairing_sq_le_of_data`).
* For `h = 2T / log(1/ε)` this is `(∫ ψ F)² ≲ log(1/ε)^{k+2} ε^{δ'/T}`
  (`exists_pairing_sq_le_rpow_of_data`).

## What this does and does not give

The pairing `∫ ψ F` is Hölder in the data with exponent `δ' / (2T)` up to a power of `log(1/ε)`:
the square root comes from the hypothesis, which bounds the FORM `⟨A_h u, u⟩` and not an operator
norm. That exponent is below `1/2` strictly inside the cap, and below `1/4` on `{D ≥ T/2}`. The
absorption argument of `NonlinearPseudolinearizationCollar3D` needs Hölder exponent `α` with
`2 θ α ≥ 1`, so this route does NOT give the input of the outer-half collar stability of BR-12c.

`LensCapCoercivity` is existential for each cap, with constants unrelated to the size of the cap.
So nothing here gives a loss `δ^{-m}` for caps of size `δ`.

`LensCapCoercivity` is NOT proved for any nonempty cap, not even for the Euclidean metric. Every
statement here is conditional on it. The bound is for the weak pairing against test functions, not
a sup-norm bound.

## References

No mathematical novelty is claimed: optimising the Carleman parameter against the data is the
usual way to turn a Carleman estimate into conditional (Hölder or logarithmic) stability.

* A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of convexity*,
  arXiv:2012.14307, Section 3.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D

/-- The largest depth on the cap, `(((1 + d) r)² - ((1 + d) r - η)²) / 2`. -/
def capTop (d r η : ℝ) : ℝ := (((1 + d) * r) ^ 2 - ((1 + d) * r - η) ^ 2) / 2

/-- Data `ε`: the integral of `F` over every chord of the shell that is launched from the cap
inside the admissible cone is at most `ε` in absolute value. -/
def ConeDataLE (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (x₀ : E3)
    (d r η κ : ℝ) (F : E3 → ℝ) (ε : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
    ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
    InCapCone x₀ d r η κ (γ s) (γ' s) → |∫ t in a..b, F (γ t)| ≤ ε

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ z v : E3}
  {r₀ R r c₀ C M d η κ ε : ℝ} {F : E3 → ℝ}

/-- The depth is at most `capTop` on the cap. -/
lemma capDepth_le_capTop (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hz : z ∈ lensCap x₀ d r η) :
    capDepth x₀ d r η z ≤ capTop d r η := by
  have h1 := norm_add_offset_le hd hx le_rfl hz.1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [capDepth, capTop]
  linarith

/-- Small data on the cone make the chord integrals small there. -/
lemma abs_chordIntegral_le_of_data (hε : 0 ≤ ε) (hz : z ∈ lensCap x₀ d r η)
    (hcone : InCapCone x₀ d r η κ z v) (hI : ConeDataLE g Dg r₀ R x₀ d r η κ F ε) :
    |chordIntegral g Dg r₀ R F z v| ≤ ε := by
  rw [chordIntegral]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, h2, h3, h4⟩ := h.choose_spec
    rw [h4]
    refine hI γ γ' γ'' a b 0 (ha.trans hb) hγ h2 h3 ⟨ha.le, hb.le⟩ ?_ ?_
    · rwa [h0]
    · rwa [h0, h1]
  · rwa [abs_zero]

/-- **The form with small data.** Above the layer the chord integrals are at most `ε` and the
weight at most `e^{2T/h}`; in the layer the weight is at most `e^{S²/κ}`. -/
theorem abs_capForm_le_of_data (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {W : ℝ → E3 → Dir → ℝ} {S B h m T : ℝ}
    (hh : 0 < h) (hW : ∀ h z w, |W h z w| ≤ B)
    (hWs : ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    (hm : ∀ z, |F z| ≤ m) (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hε : 0 ≤ ε)
    (hT : ∀ z ∈ lensCap x₀ d r η, capDepth x₀ d r η z ≤ T)
    (hI : ConeDataLE g Dg r₀ R x₀ d r η (convexConst c₀ C M ((1 + d) * R)) F ε) :
    |capForm g Dg r₀ R x₀ d r η W h F| ≤
      volume.real (Metric.closedBall (0 : E3) r) *
        (m * (B * (volume : Measure E3).toSphere.real univ) *
          (Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) *
              (m * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) +
            Real.exp (2 * T / h) * ε)) := by
  set κ := convexConst c₀ C M ((1 + d) * R) with hκdef
  set L := 2 * ((1 + d) * R / √κ) with hL
  set σ := (volume : Measure E3).toSphere.real univ with hσdef
  have hκ : 0 < κ := div_pos (by linarith) hC
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  have hL0 : 0 ≤ L := by positivity
  have hσ : 0 ≤ σ := measureReal_nonneg
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hW 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  set K := m * (B * σ) * (Real.exp (S ^ 2 / κ) * (m * L) + Real.exp (2 * T / h) * ε) with hK
  have hK0 : 0 ≤ K := by positivity
  rw [capForm, ← Real.norm_eq_abs, ← smul_eq_mul (a := volume.real _),
    ← integral_indicator_const _ Metric.isClosed_closedBall.measurableSet]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ lensCap x₀ d r η
  swap
  · rw [hF0 z hz, mul_zero, zero_mul, norm_zero]
    exact indicator_nonneg (fun _ _ => hK0) _
  rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : E3) r by simpa using hz.1)]
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases lt_or_ge (S ^ 2 * h) (2 * κ * capDepth x₀ d r η z) with h1 | h1
  · -- above the layer: small data
    have h3 : ‖∫ w : Dir, W h z w * chordIntegral g Dg r₀ R F z (launch g z w)
        ∂(volume : Measure E3).toSphere‖ ≤ B * ε * σ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [norm_mul]
      by_cases hw : W h z w = 0
      · rw [hw, norm_zero, zero_mul]; positivity
      · exact mul_le_mul (hW h z w)
          (abs_chordIntegral_le_of_data hε hz (lt_of_le_of_lt (hWs z hz w hw) h1) hI)
          (norm_nonneg _) hB
    have h2 : Real.exp (2 * capDepth x₀ d r η z / h) ≤ Real.exp (2 * T / h) :=
      Real.exp_le_exp.2 (by gcongr; exact hT z hz)
    have h4 := mul_le_mul (mul_le_mul h2 (hm z) (abs_nonneg _) (Real.exp_pos _).le) h3
      (norm_nonneg _) (by positivity)
    have e : K = m * (B * σ) * (Real.exp (S ^ 2 / κ) * (m * L)) +
        Real.exp (2 * T / h) * m * (B * ε * σ) := by rw [hK]; ring
    have : 0 ≤ m * (B * σ) * (Real.exp (S ^ 2 / κ) * (m * L)) := by positivity
    linarith
  · -- in the layer: the weight is bounded
    have h2 : 2 * capDepth x₀ d r η z / h ≤ S ^ 2 / κ := by
      rw [div_le_div_iff₀ hh hκ]; linarith
    have h3 : ‖∫ w : Dir, W h z w * chordIntegral g Dg r₀ R F z (launch g z w)
        ∂(volume : Measure E3).toSphere‖ ≤ B * (m * L) * σ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [norm_mul]
      exact mul_le_mul (hW h z w) (abs_chordIntegral_le hc₀ hC hM hd hx hrR hconv hg hm)
        (norm_nonneg _) hB
    have h4 := mul_le_mul (mul_le_mul (Real.exp_le_exp.2 h2) (hm z) (abs_nonneg _)
      (Real.exp_pos _).le) h3 (norm_nonneg _) (by positivity)
    have e : K = Real.exp (S ^ 2 / κ) * m * (B * (m * L) * σ) +
        m * (B * σ) * (Real.exp (2 * T / h) * ε) := by rw [hK]; ring
    have : 0 ≤ m * (B * σ) * (Real.exp (2 * T / h) * ε) := by positivity
    linarith

/-- **Carleman estimate with small data, for every `h`.** Under `LensCapCoercivity` there are
constants, depending only on the cap, such that for every bounded measurable `F` on the cap with
data at most `ε` on the cone, every test function `ψ` supported in `{D ≥ δ'}` and every small `h`,
`c h^k (∫ ψ F)²` is at most `e^{-2δ'/h}` times a polynomial in `1/h` times the bound of
`abs_capForm_le_of_data`. -/
theorem exists_pairing_sq_le_of_data (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hco : LensCapCoercivity g Dg r₀ R x₀ d r η) :
    ∃ (S B h₀ c : ℝ) (k : ℕ), 0 ≤ B ∧ 0 < h₀ ∧ 0 < c ∧
      ∀ (F : E3 → ℝ) (m ε T δ' : ℝ), Measurable F → (∀ z, |F z| ≤ m) →
        (∀ z ∉ lensCap x₀ d r η, F z = 0) → 0 ≤ ε →
        (∀ z ∈ lensCap x₀ d r η, capDepth x₀ d r η z ≤ T) →
        ConeDataLE g Dg r₀ R x₀ d r η (convexConst c₀ C M ((1 + d) * R)) F ε →
        ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∀ z ∈ tsupport ψ, δ' ≤ capDepth x₀ d r η z) → ∀ h ∈ Ioo 0 h₀,
          c * h ^ k * (∫ z, ψ z * F z) ^ 2 ≤
            Real.exp (-δ' / h) ^ 2 * ((∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2) +
              2 * (∫ z, (ψ z * ‖z + d • x₀‖) ^ 2) * (1 / h) ^ 2) *
            (volume.real (Metric.closedBall (0 : E3) r) *
              (m * (B * (volume : Measure E3).toSphere.real univ) *
                (Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) *
                    (m * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) +
                  Real.exp (2 * T / h) * ε))) := by
  obtain ⟨S, B, h₀, c, k, W, hh₀, hc, hW, hWs, hco⟩ := hco
  have hB : 0 ≤ B := (abs_nonneg _).trans (hW 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  refine ⟨S, B, h₀, c, k, hB, hh₀, hc, ?_⟩
  intro F m ε T δ' hFme hFm hF0 hε hT hI ψ hψ hψs hδ' h hh
  have hbd := abs_capForm_le_of_data (W := W) (S := S) hc₀ hC hM hd hx hrR hconv hg hh.1 hW
    (hWs h hh) hFm hF0 hε hT hI
  have h2 := hco h hh F hFme ⟨m, hFm⟩ hF0
    (fun z => Real.exp (-capDepth x₀ d r η z / h) * ψ z)
    ((contDiff_capDepth.neg.div_const h).exp.mul hψ) (hψs.mul_left)
  have h3 : ∀ z, Real.exp (capDepth x₀ d r η z / h) * F z *
      (Real.exp (-capDepth x₀ d r η z / h) * ψ z) = ψ z * F z := fun z => by
    have : Real.exp (capDepth x₀ d r η z / h) * Real.exp (-capDepth x₀ d r η z / h) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    linear_combination (F z * ψ z) * this
  simp only [h3] at h2
  have hN := sobolev_damped_le hψ hψs hh.1 hδ'
  refine h2.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbd) ?_).trans
    (mul_le_mul_of_nonneg_right hN ?_))
  · exact add_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity)
  · exact (abs_nonneg _).trans hbd

/-- **Choosing the Carleman parameter.** A bound for every small `h` of the shape above gives, at
`h = 2T / log(1/ε)`, the factor `ε^{δ'/T}`. -/
theorem le_rpow_of_forall_lt {X c A₁ A₂ P Q T δ' ε h₀ : ℝ} (k : ℕ) (hT : 0 < T) (hε : 0 < ε)
    (hεh : 2 * T / h₀ < -Real.log ε) (hh₀ : 0 < h₀)
    (H : ∀ h ∈ Ioo 0 h₀, c * h ^ k * X ≤
      Real.exp (-δ' / h) ^ 2 * (A₁ + A₂ * (1 / h) ^ 2) * (P + Q * (Real.exp (2 * T / h) * ε))) :
    c * (2 * T / -Real.log ε) ^ k * X ≤
      ε ^ (δ' / T) * (A₁ + A₂ * (-Real.log ε / (2 * T)) ^ 2) * (P + Q) := by
  set l := -Real.log ε with hl
  have hl0 : 0 < l := lt_of_le_of_lt (by positivity) hεh
  have hhpos : 0 < 2 * T / l := by positivity
  have hhlt : 2 * T / l < h₀ := by
    rw [div_lt_iff₀ hl0]
    rw [div_lt_iff₀ hh₀] at hεh
    linarith
  have h1 := H (2 * T / l) ⟨hhpos, hhlt⟩
  have e1 : Real.exp (-δ' / (2 * T / l)) ^ 2 = ε ^ (δ' / T) := by
    rw [Real.rpow_def_of_pos hε, sq, ← Real.exp_add]
    congr 1
    have : Real.log ε = -l := by rw [hl, neg_neg]
    rw [this]
    field_simp
    ring
  have e2 : Real.exp (2 * T / (2 * T / l)) * ε = 1 := by
    have : 2 * T / (2 * T / l) = l := by field_simp
    rw [this, hl, Real.exp_neg, Real.exp_log hε, inv_mul_cancel₀ hε.ne']
  rw [e1, e2, one_div_div, mul_one] at h1
  exact h1

/-- **Hölder bound for the weak pairing.** Under `LensCapCoercivity`, with data at most `ε` small
enough, `c (2T / log(1/ε))^k (∫ ψ F)² ≤ ε^{δ'/T} · (polynomial in log(1/ε)) · (P + Q)`, where
`P` and `Q` are the layer term and the data term of `abs_capForm_le_of_data`. The exponent of `ε`
in `|∫ ψ F|` is `δ' / (2T)`, which is below `1/2` whenever `δ' < T`. -/
theorem exists_pairing_sq_le_rpow_of_data (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hco : LensCapCoercivity g Dg r₀ R x₀ d r η) :
    ∃ (S B h₀ c : ℝ) (k : ℕ), 0 ≤ B ∧ 0 < h₀ ∧ 0 < c ∧
      ∀ (F : E3 → ℝ) (m ε T δ' : ℝ), Measurable F → (∀ z, |F z| ≤ m) →
        (∀ z ∉ lensCap x₀ d r η, F z = 0) → 0 < ε → 0 < T → 2 * T / h₀ < -Real.log ε →
        (∀ z ∈ lensCap x₀ d r η, capDepth x₀ d r η z ≤ T) →
        ConeDataLE g Dg r₀ R x₀ d r η (convexConst c₀ C M ((1 + d) * R)) F ε →
        ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∀ z ∈ tsupport ψ, δ' ≤ capDepth x₀ d r η z) →
          c * (2 * T / -Real.log ε) ^ k * (∫ z, ψ z * F z) ^ 2 ≤
            ε ^ (δ' / T) * (((∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2)) +
              2 * (∫ z, (ψ z * ‖z + d • x₀‖) ^ 2) * (-Real.log ε / (2 * T)) ^ 2) *
            (volume.real (Metric.closedBall (0 : E3) r) *
                (m * (B * (volume : Measure E3).toSphere.real univ) *
                  (Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) *
                    (m * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))))) +
              volume.real (Metric.closedBall (0 : E3) r) *
                (m * (B * (volume : Measure E3).toSphere.real univ))) := by
  obtain ⟨S, B, h₀, c, k, hB, hh₀, hc, H⟩ :=
    exists_pairing_sq_le_of_data hc₀ hC hM hg hd hx hrR hconv hco
  refine ⟨S, B, h₀, c, k, hB, hh₀, hc, ?_⟩
  intro F m ε T δ' hFme hFm hF0 hε hT hεh hTb hI ψ hψ hψs hδ'
  refine le_rpow_of_forall_lt k hT hε hεh hh₀ fun h hh => ?_
  refine (H F m ε T δ' hFme hFm hF0 hε.le hTb hI ψ hψ hψs hδ' h hh).trans_eq ?_
  ring

end MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D
