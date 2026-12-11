/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# The one-dimensional boundary kernel of the heat equation

The kernel `k(a, τ) = a / (2 √π τ^{3/2}) e^{-a²/(4τ)}` (for `τ > 0`) is the density of the hitting
time of level `a > 0` by `√2 B`, equivalently `k(a, τ) = (a / τ) Γ₁(a, τ)` with the Gaussian heat
kernel `Γ₁(a, τ) = (4πτ)^{-1/2} e^{-a²/(4τ)}`. It is the boundary (Poisson) kernel of the heat
equation on a half-line, and through products with Gaussians in the other coordinates the boundary
kernel of a half-space of `ℝᵈ`. Here: both `Γ₁` and `k` solve the heat equation
`∂_τ f = ∂_a² f` for `τ > 0`, and the mass identity
`∫₀ᵗ k(a, τ) dτ = 1 - (2/√π) ∫₀^{a/(2√t)} e^{-v²} dv`, which tends to `1` as `a → 0⁺`.

These are the first pieces of the comparison (super)solution used to bound nonnegative subsolutions
of the heat equation by the Gaussian evolution of their initial data (`U4_SCOPE`, Step A).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3 (heat kernel).
* A. Friedman, *Partial Differential Equations of Parabolic Type*, 1964, Ch. 5
  (boundary potentials).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MFGUniqueness

/-- The one-dimensional Gaussian heat kernel `Γ₁(a, τ) = (4πτ)^{-1/2} e^{-a²/(4τ)}`. -/
noncomputable def heat1 (a τ : ℝ) : ℝ :=
  (2 * √π)⁻¹ * (√τ)⁻¹ * exp (-a ^ 2 / (4 * τ))

/-- The one-dimensional boundary kernel `k(a, τ) = (a/τ) Γ₁(a, τ)`. -/
noncomputable def bdryK (a τ : ℝ) : ℝ :=
  a * τ⁻¹ * heat1 a τ

lemma heat1_nonneg (a τ : ℝ) : 0 ≤ heat1 a τ := by
  unfold heat1
  have := Real.sqrt_nonneg τ
  have := Real.sqrt_nonneg π
  positivity

lemma bdryK_nonneg {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) : 0 ≤ bdryK a τ := by
  unfold bdryK
  have := heat1_nonneg a τ
  positivity

/-- `τ`-derivative of `exp (-a²/(4τ))`. -/
lemma hasDerivAt_exp_quot (a : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun τ => exp (-a ^ 2 / (4 * τ)))
      (exp (-a ^ 2 / (4 * τ)) * (a ^ 2 / (4 * τ ^ 2))) τ := by
  have h1 : HasDerivAt (fun τ => -a ^ 2 / (4 * τ)) (a ^ 2 / (4 * τ ^ 2)) τ := by
    have := ((hasDerivAt_id τ).const_mul 4).inv (by simpa using hτ)
    convert this.const_mul (-a ^ 2) using 1
    · ext; simp [div_eq_mul_inv]
    · simp; field_simp
  exact h1.exp

/-- `τ`-derivative of `(√τ)⁻¹`. -/
lemma hasDerivAt_inv_sqrt {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => (√τ)⁻¹) (-(2 * τ)⁻¹ * (√τ)⁻¹) τ := by
  have hs : √τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  convert (Real.hasDerivAt_sqrt hτ.ne').inv hs using 1
  have h := Real.sq_sqrt hτ.le
  field_simp
  rw [h]

/-- Time derivative of the Gaussian kernel. -/
lemma hasDerivAt_heat1_time (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => heat1 a τ)
      (heat1 a τ * (a ^ 2 / (4 * τ ^ 2) - (2 * τ)⁻¹)) τ := by
  unfold heat1
  have := ((hasDerivAt_inv_sqrt hτ).const_mul (2 * √π)⁻¹).mul (hasDerivAt_exp_quot a hτ.ne')
  convert this using 1
  ring

/-- Space derivative of the Gaussian kernel. -/
lemma hasDerivAt_heat1_space (a τ : ℝ) :
    HasDerivAt (fun a => heat1 a τ) (-(a / (2 * τ)) * heat1 a τ) a := by
  unfold heat1
  have h1 : HasDerivAt (fun a : ℝ => -a ^ 2 / (4 * τ)) (-(a / (2 * τ))) a := by
    have := ((hasDerivAt_pow 2 a).neg).div_const (4 * τ)
    refine this.congr_deriv ?_
    rcases eq_or_ne τ 0 with h | h
    · simp [h]
    · field_simp; ring
  convert (h1.exp).const_mul ((2 * √π)⁻¹ * (√τ)⁻¹) using 1
  ring

/-- Second space derivative of the Gaussian kernel. -/
lemma hasDerivAt_heat1_space2 (a τ : ℝ) :
    HasDerivAt (fun a => -(a / (2 * τ)) * heat1 a τ)
      (heat1 a τ * (a ^ 2 / (4 * τ ^ 2) - (2 * τ)⁻¹)) a := by
  have := ((hasDerivAt_id a).div_const (2 * τ)).neg.mul (hasDerivAt_heat1_space a τ)
  refine this.congr_deriv ?_
  simp only [id, Pi.neg_apply]
  rcases eq_or_ne τ 0 with h | h
  · simp [h]
  · field_simp; ring

/-- The Gaussian kernel solves the heat equation: `∂_τ Γ₁ = ∂_a² Γ₁` (the common value). -/
theorem heat1_heat_eq (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun τ => heat1 a τ) τ = deriv (deriv fun a => heat1 a τ) a := by
  have hd : deriv (fun a => heat1 a τ) = fun a => -(a / (2 * τ)) * heat1 a τ :=
    funext fun a => (hasDerivAt_heat1_space a τ).deriv
  rw [(hasDerivAt_heat1_time a hτ).deriv, hd, (hasDerivAt_heat1_space2 a τ).deriv]

/-- Time derivative of the boundary kernel. -/
lemma hasDerivAt_bdryK_time (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => bdryK a τ)
      (a * heat1 a τ * (τ⁻¹ * (a ^ 2 / (4 * τ ^ 2) - (2 * τ)⁻¹) - (τ ^ 2)⁻¹)) τ := by
  unfold bdryK
  have hinv : HasDerivAt (fun τ : ℝ => τ⁻¹) (-(τ ^ 2)⁻¹) τ := hasDerivAt_inv hτ.ne'
  have := (hinv.const_mul a).mul (hasDerivAt_heat1_time a hτ)
  convert this using 1
  ring

/-- Space derivative of the boundary kernel. -/
lemma hasDerivAt_bdryK_space (a τ : ℝ) :
    HasDerivAt (fun a => bdryK a τ) (τ⁻¹ * heat1 a τ * (1 - a ^ 2 / (2 * τ))) a := by
  unfold bdryK
  have := ((hasDerivAt_id a).mul_const τ⁻¹).mul (hasDerivAt_heat1_space a τ)
  refine this.congr_deriv ?_
  simp only [id]
  rcases eq_or_ne τ 0 with h | h
  · simp [h]
  · field_simp; ring

/-- Second space derivative of the boundary kernel. -/
lemma hasDerivAt_bdryK_space2 (a τ : ℝ) :
    HasDerivAt (fun a => τ⁻¹ * heat1 a τ * (1 - a ^ 2 / (2 * τ)))
      (a * heat1 a τ * (τ⁻¹ * (a ^ 2 / (4 * τ ^ 2) - (2 * τ)⁻¹) - (τ ^ 2)⁻¹)) a := by
  have h2 : HasDerivAt (fun a : ℝ => 1 - a ^ 2 / (2 * τ)) (-(2 * a / (2 * τ))) a := by
    have := ((hasDerivAt_pow 2 a).div_const (2 * τ)).const_sub 1
    convert this using 1
    simp
  have := ((hasDerivAt_heat1_space a τ).const_mul τ⁻¹).mul h2
  convert this using 1
  rcases eq_or_ne τ 0 with h | h
  · simp [h]
  · field_simp; ring

/-- The boundary kernel solves the heat equation: `∂_τ k = ∂_a² k`. -/
theorem bdryK_heat_eq (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun τ => bdryK a τ) τ = deriv (deriv fun a => bdryK a τ) a := by
  have hd : deriv (fun a => bdryK a τ) = fun a => τ⁻¹ * heat1 a τ * (1 - a ^ 2 / (2 * τ)) :=
    funext fun a => (hasDerivAt_bdryK_space a τ).deriv
  rw [(hasDerivAt_bdryK_time a hτ).deriv, hd, (hasDerivAt_bdryK_space2 a τ).deriv]

/-- `erfLike x = (2/√π) ∫₀ˣ e^{-v²} dv` (the error function, which Mathlib does not name). -/
noncomputable def erfLike (x : ℝ) : ℝ :=
  2 / √π * ∫ v in (0 : ℝ)..x, exp (-v ^ 2)

lemma hasDerivAt_erfLike (x : ℝ) : HasDerivAt erfLike (2 / √π * exp (-x ^ 2)) x := by
  have hc : Continuous fun v : ℝ => exp (-v ^ 2) := by fun_prop
  exact ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (2 / √π)

lemma tendsto_erfLike_atTop : Tendsto erfLike atTop (𝓝 1) := by
  have hint : IntegrableOn (fun v : ℝ => exp (-v ^ 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi (0 : ℝ))
    simpa using this
  have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hval : ∫ v in Ioi (0 : ℝ), exp (-v ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hval] at hlim
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have := hlim.const_mul (2 / √π)
  rw [show 2 / √π * (√π / 2) = 1 by field_simp] at this
  exact this

/-- The antiderivative of the boundary kernel in time: `1 - erf(a/(2√τ))` for `τ > 0`, `0` for
`τ ≤ 0`. -/
noncomputable def bdryKPrim (a τ : ℝ) : ℝ :=
  if τ ≤ 0 then 0 else 1 - erfLike (a / (2 * √τ))

lemma hasDerivAt_bdryKPrim (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => bdryKPrim a τ) (bdryK a τ) τ := by
  have hs : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hev : (fun τ => bdryKPrim a τ) =ᶠ[𝓝 τ] fun τ => 1 - erfLike (a / (2 * √τ)) := by
    filter_upwards [lt_mem_nhds hτ] with σ hσ
    simp [bdryKPrim, not_le.mpr hσ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hin : HasDerivAt (fun τ => a / (2 * √τ)) (-(a / (4 * τ * √τ))) τ := by
    have := ((Real.hasDerivAt_sqrt hτ.ne').const_mul 2).inv (by positivity)
    have := this.const_mul (a / 1)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun σ => by simp [div_eq_mul_inv])
    have h := Real.sq_sqrt hτ.le
    field_simp
    rw [show √τ ^ 2 = τ from h]
    ring
  have := ((hasDerivAt_erfLike (a / (2 * √τ))).comp τ hin).const_sub 1
  refine this.congr_deriv ?_
  unfold bdryK heat1
  have h := Real.sq_sqrt hτ.le
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have he : -(a / (2 * √τ)) ^ 2 = -a ^ 2 / (4 * τ) := by
    field_simp; rw [h]; ring
  rw [he]
  field_simp
  ring

lemma tendsto_bdryKPrim_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ => bdryKPrim a τ) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun τ : ℝ => √τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Real.continuous_sqrt.tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ using Real.sqrt_pos.mpr hτ
  have hinf : Tendsto (fun τ : ℝ => a / (2 * √τ)) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop (show 0 < a / 2 by positivity)
    refine this.congr fun τ => ?_
    simp [Function.comp]
    ring
  have h1 := (tendsto_erfLike_atTop.comp hinf).const_sub 1
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  simp [bdryKPrim, not_le.mpr (show (0:ℝ) < τ from hτ)]

lemma continuousOn_bdryKPrim {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ContinuousOn (fun τ => bdryKPrim a τ) (Icc 0 t) := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with h | h
  · subst h
    have h0 : bdryKPrim a 0 = 0 := by simp [bdryKPrim]
    have hr : ContinuousWithinAt (fun τ => bdryKPrim a τ) (Ici 0) 0 := by
      rw [← continuousWithinAt_Ioi_iff_Ici]
      simpa [ContinuousWithinAt, h0] using tendsto_bdryKPrim_zero ha
    exact hr.mono fun x hx => hx.1
  · exact (hasDerivAt_bdryKPrim a h).continuousAt.continuousWithinAt

/-- **Mass identity**: `∫₀ᵗ k(a, τ) dτ = 1 - erf(a/(2√t))` for `a, t > 0`. -/
theorem integral_bdryK {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, bdryK a τ = 1 - erfLike (a / (2 * √t)) := by
  have hcont := continuousOn_bdryKPrim ha t
  have hder : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt (fun τ => bdryKPrim a τ) (bdryK a τ) τ :=
    fun τ hτ => hasDerivAt_bdryKPrim a hτ.1
  have hint : IntervalIntegrable (fun τ => bdryK a τ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder fun τ hτ =>
        bdryK_nonneg ha.le hτ.1.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcont hder hint]
  simp [bdryKPrim, not_le.mpr ht]

lemma erfLike_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erfLike x := by
  unfold erfLike
  have := intervalIntegral.integral_nonneg (μ := volume) hx fun v _ => (exp_pos (-v ^ 2)).le
  have hpi : 0 ≤ 2 / √π := by positivity
  positivity

/-- The mass of the boundary kernel tends to `1` as the distance to the boundary tends to `0`. -/
theorem tendsto_integral_bdryK {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a => ∫ τ in (0 : ℝ)..t, bdryK a τ) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun a : ℝ => erfLike (a / (2 * √t)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erfLike _).continuousAt).comp
      (continuous_id.div_const _)
  have h0 : erfLike (0 / (2 * √t)) = 0 := by simp [erfLike]
  have := ((hc.tendsto 0).const_sub 1).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [integral_bdryK ha ht]

end MathlibExt.GameTheory.MFGUniqueness
