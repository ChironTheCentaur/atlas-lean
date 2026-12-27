/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radiative Transport (Linear Boltzmann) Tomography in `ℝ³`: Ballistic Part

The stationary radiative transfer equation (RTE) with absorption `σₐ`, scattering coefficient
`σₛ` and scattering kernel reads `θ · ∇ₓ u + (σₐ + σₛ) u = 𝒦 u`. This module formalizes the
parts of the Choulli–Stefanov programme that are exact and elementary, and states plainly what
is not formalized.

## What is proved

1. **Ballistic transport along a ray** (`x + t • θ`, `x θ : ℝ³`). The attenuated X-ray transform
   `xrayTransform σ x θ T = ∫₀ᵀ σ(x + tθ) dt` and the ballistic factor
   `ballisticFactor σ x θ T = exp (-xrayTransform σ x θ T)`.
   * `hasDerivAt_ballisticFactor`: the ballistic factor solves the streaming equation
     `d/dT b = -σ(x + Tθ) b` (the RTE without scattering, along a characteristic);
   * `eq_ballisticFactor_of_hasDerivAt`: every solution of that ODE is `b(0) · ballisticFactor`;
   * `xrayTransform_eq_neg_log`: closed-form recovery `∫σ = -log b`;
   * `sigma_eq_of_ballisticFactor_eq`: ballistic data along a ray for all lengths `T`
     determines `σ` pointwise on the ray;
   * `abs_xrayTransform_sub_le`: Lipschitz stability `|∫σ₁ - ∫σ₂| ≤ e^{MT} |b₁ - b₂|` when
     `σ₁, σ₂ ≤ M` on the segment, and the converse forward bounds
     `abs_ballisticFactor_sub_le` (`|b₁ - b₂| ≤ |∫σ₁ - ∫σ₂|`) and
     `abs_xrayTransform_sub_le_of_le` (`|∫σ₁ - ∫σ₂| ≤ ε T`).
2. **Subcriticality along a characteristic.** `integral_mul_escape`:
   `∫₀ᵗ σ(r) e^{-∫ᵣᵗ σ} dr = 1 - e^{-∫₀ᵗ σ}`, hence (`abs_integral_scatter_le`) for
   `0 ≤ σₛ ≤ σ` and `|g| ≤ M` the scattered contribution along one characteristic is at most
   `M (1 - e^{-∫₀ᵗ σ}) ≤ M (1 - e^{-Kt}) < M`: the mechanism behind `‖𝒦‖ < 1` in `L^∞`
   on a bounded domain.
3. **Abstract integral-form RTE** `u = J f + K u` in a Banach space, `‖K‖ < 1`:
   existence (`isRTESolution_rteSolution`), uniqueness, Neumann series (`hasSum_neumann`),
   the bound `‖u‖ ≤ ‖J f‖ / (1 - ‖K‖)`, Lipschitz dependence on `K`, and the
   **collision (albedo) decomposition** `𝒜 = R J + R K J + R K K N J` into ballistic,
   single-scattering and multiple-scattering parts with operator-norm bounds
   (`albedoOp_eq`, `opNorm_single_le`, `opNorm_multiple_le`).
4. **Ballistic extraction from separated data.** If the albedo operator, tested against unit
   beams `f n`, has the form `A = c • id + S` with `S (f n) → 0` (the separation hypothesis,
   stated explicitly), then `⟪A f n, f n⟫ → c` (`tendsto_inner_of_separated`), so the X-ray
   transform is `lim -log ⟪A f n, f n⟫` (`tendsto_neg_log_inner`), with the explicit stability
   bound `abs_xrayTransform_sub_le_of_separated`.

## Not formalized (scope)

The phase-space operator on `Ω × S²`, the singular decomposition of the albedo kernel
(the δ-ballistic, δ-surface single-scattering and `L¹` multiple-scattering parts), the proof that
the non-ballistic part annihilates concentrating beams (here it is the hypothesis `S (f n) → 0`),
recovery of `σₛ` / the scattering kernel from single scattering, and the operator-norm link from
the per-characteristic bound in item 2 to `‖K‖ < 1` on `L^∞(Ω × S²)`. "Stability" in this module
means the explicit Lipschitz bounds listed above for the ray integrals of `σ`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

/-! ### Section 1: ray profiles -/

section Ray

/-- The integral `∫₀ᵀ s` of a ray profile `s` (attenuation accumulated along the ray). -/
noncomputable def rayIntegral (s : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, s t

/-- The ballistic (unscattered) transmission factor `exp (-∫₀ᵀ s)`. -/
noncomputable def rayBallistic (s : ℝ → ℝ) (T : ℝ) : ℝ := Real.exp (-rayIntegral s T)

/-- The escape factor `exp (-∫ᵣᵗ s)` from depth `r` to depth `t` along the ray. -/
noncomputable def escape (s : ℝ → ℝ) (r t : ℝ) : ℝ := Real.exp (-∫ q in r..t, s q)

theorem hasDerivAt_rayIntegral {s : ℝ → ℝ} (hs : Continuous s) (T : ℝ) :
    HasDerivAt (rayIntegral s) (s T) T :=
  intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable _ _)
    (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt

theorem hasDerivAt_rayBallistic {s : ℝ → ℝ} (hs : Continuous s) (T : ℝ) :
    HasDerivAt (rayBallistic s) (-s T * rayBallistic s T) T := by
  have h := ((hasDerivAt_rayIntegral hs T).neg).exp
  unfold rayBallistic
  convert h using 1
  simp only [Pi.neg_apply]
  ring

theorem eq_rayBallistic_of_hasDerivAt {s v : ℝ → ℝ} (hs : Continuous s)
    (hv : ∀ t, HasDerivAt v (-s t * v t) t) (T : ℝ) : v T = v 0 * rayBallistic s T := by
  have hw : ∀ t, HasDerivAt (fun t => v t * Real.exp (rayIntegral s t)) 0 t := by
    intro t
    have h := (hv t).mul ((hasDerivAt_rayIntegral hs t).exp)
    convert h using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt)
    (fun t => (hw t).deriv) T 0
  have h0 : rayIntegral s 0 = 0 := by simp [rayIntegral]
  simp only [h0, Real.exp_zero, mul_one] at hc
  rw [← hc, rayBallistic, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem rayBallistic_pos (s : ℝ → ℝ) (T : ℝ) : 0 < rayBallistic s T := Real.exp_pos _

theorem rayIntegral_eq_neg_log (s : ℝ → ℝ) (T : ℝ) :
    rayIntegral s T = -Real.log (rayBallistic s T) := by
  rw [rayBallistic, Real.log_exp, neg_neg]

theorem rayIntegral_nonneg {s : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h0 : ∀ t ∈ Icc 0 T, 0 ≤ s t) :
    0 ≤ rayIntegral s T :=
  intervalIntegral.integral_nonneg hT h0

theorem rayIntegral_le {s : ℝ → ℝ} (hs : Continuous s) {M T : ℝ} (hT : 0 ≤ T)
    (hM : ∀ t ∈ Icc 0 T, s t ≤ M) : rayIntegral s T ≤ M * T := by
  have h := intervalIntegral.integral_mono_on hT (hs.intervalIntegrable 0 T)
    (intervalIntegrable_const (μ := volume) (c := M)) hM
  simpa [rayIntegral, mul_comm] using h

theorem rayBallistic_le_one {s : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h0 : ∀ t ∈ Icc 0 T, 0 ≤ s t) :
    rayBallistic s T ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rayIntegral_nonneg hT h0))

theorem exp_neg_le_rayBallistic {s : ℝ → ℝ} (hs : Continuous s) {M T : ℝ} (hT : 0 ≤ T)
    (hM : ∀ t ∈ Icc 0 T, s t ≤ M) : Real.exp (-(M * T)) ≤ rayBallistic s T :=
  Real.exp_le_exp.mpr (neg_le_neg (rayIntegral_le hs hT hM))

/-- Pointwise recovery: the profile is the derivative of `-log` of the ballistic data. -/
theorem eq_deriv_neg_log_rayBallistic {s : ℝ → ℝ} (hs : Continuous s) (T : ℝ) :
    s T = deriv (fun T => -Real.log (rayBallistic s T)) T := by
  have h : (fun T => -Real.log (rayBallistic s T)) = rayIntegral s :=
    funext fun T => (rayIntegral_eq_neg_log s T).symm
  rw [h, (hasDerivAt_rayIntegral hs T).deriv]

theorem eq_of_rayBallistic_eq {s₁ s₂ : ℝ → ℝ} (hs₁ : Continuous s₁) (hs₂ : Continuous s₂)
    (h : ∀ T, rayBallistic s₁ T = rayBallistic s₂ T) : s₁ = s₂ := by
  funext T
  rw [eq_deriv_neg_log_rayBallistic hs₁, eq_deriv_neg_log_rayBallistic hs₂]
  simp only [h]

/-- `log` is `1 / m`-Lipschitz on `[m, ∞)`. -/
theorem abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have key : ∀ {x y : ℝ}, 0 < x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := by
    intro x y hx hy
    have hy0 : 0 < y := hm.trans_le hy
    rw [← Real.log_div hx.ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy0)).trans ?_
    rw [div_sub_one hy0.ne']
    calc (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
      _ ≤ |x - y| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hy
  refine abs_sub_le_iff.mpr ⟨key ha0 hb, ?_⟩
  rw [abs_sub_comm]
  exact key hb0 ha

/-- Inverse stability: ray integrals are Lipschitz in the ballistic data. -/
theorem abs_rayIntegral_sub_le {s₁ s₂ : ℝ → ℝ} (hs₁ : Continuous s₁) (hs₂ : Continuous s₂)
    {M T : ℝ} (hT : 0 ≤ T) (h₁ : ∀ t ∈ Icc 0 T, s₁ t ≤ M) (h₂ : ∀ t ∈ Icc 0 T, s₂ t ≤ M) :
    |rayIntegral s₁ T - rayIntegral s₂ T| ≤
      Real.exp (M * T) * |rayBallistic s₁ T - rayBallistic s₂ T| := by
  rw [rayIntegral_eq_neg_log, rayIntegral_eq_neg_log, neg_sub_neg, abs_sub_comm]
  refine (abs_log_sub_log_le (Real.exp_pos _) (exp_neg_le_rayBallistic hs₁ hT h₁)
    (exp_neg_le_rayBallistic hs₂ hT h₂)).trans_eq ?_
  rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hab
    have e : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -a + -(b - a) = -b by ring]
    have h1 : 0 ≤ 1 - Real.exp (-(b - a)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [e, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1), abs_of_nonpos (by linarith)]
    nlinarith [Real.exp_pos (-a)]
  rcases le_total x y with h | h
  · exact key hx h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact key hy h

/-- Forward stability: ballistic data are `1`-Lipschitz in nonnegative ray integrals. -/
theorem abs_rayBallistic_sub_le {s₁ s₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h₁ : ∀ t ∈ Icc 0 T, 0 ≤ s₁ t) (h₂ : ∀ t ∈ Icc 0 T, 0 ≤ s₂ t) :
    |rayBallistic s₁ T - rayBallistic s₂ T| ≤ |rayIntegral s₁ T - rayIntegral s₂ T| :=
  abs_exp_neg_sub_exp_neg_le (rayIntegral_nonneg hT h₁) (rayIntegral_nonneg hT h₂)

theorem abs_rayIntegral_sub_le_of_le {s₁ s₂ : ℝ → ℝ} (hs₁ : Continuous s₁)
    (hs₂ : Continuous s₂) {ε T : ℝ} (hT : 0 ≤ T) (hε : ∀ t ∈ Icc 0 T, |s₁ t - s₂ t| ≤ ε) :
    |rayIntegral s₁ T - rayIntegral s₂ T| ≤ ε * T := by
  rw [rayIntegral, rayIntegral, ← intervalIntegral.integral_sub (hs₁.intervalIntegrable 0 T)
    (hs₂.intervalIntegrable 0 T)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (C := ε) (f := fun t => s₁ t - s₂ t) (fun t ht => by
      rw [Set.uIoc_of_le hT] at ht
      exact hε t (Set.Ioc_subset_Icc_self ht))
  simpa [abs_of_nonneg hT] using h

theorem hasDerivAt_escape {s : ℝ → ℝ} (hs : Continuous s) (r t : ℝ) :
    HasDerivAt (fun r => escape s r t) (s r * escape s r t) r := by
  have h := ((intervalIntegral.integral_hasDerivAt_left (hs.intervalIntegrable r t)
    (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt).neg).exp
  unfold escape
  convert h using 1
  simp only [Pi.neg_apply]
  ring

theorem continuous_escape {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    Continuous fun r => escape s r t :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_escape hs r t).continuousAt

theorem escape_pos (s : ℝ → ℝ) (r t : ℝ) : 0 < escape s r t := Real.exp_pos _

/-- Fraction of a beam removed (absorbed or scattered) before depth `t`. -/
theorem integral_mul_escape {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, s r * escape s r t = 1 - rayBallistic s t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_escape hs r t)
    ((hs.mul (continuous_escape hs t)).intervalIntegrable 0 t)]
  simp [escape, rayBallistic, rayIntegral]

/-- Per-characteristic subcriticality: with `0 ≤ σₛ ≤ σ` and `|g| ≤ M`, the scattered
contribution `∫₀ᵗ σₛ(r) e^{-∫ᵣᵗ σ} g(r) dr` is at most `M (1 - e^{-∫₀ᵗ σ})`. -/
theorem abs_integral_scatter_le {s σs g : ℝ → ℝ} (hs : Continuous s) (hσs : Continuous σs)
    (hg : Continuous g) {M t : ℝ} (ht : 0 ≤ t) (hσ0 : ∀ r ∈ Icc 0 t, 0 ≤ σs r)
    (hσs_le : ∀ r ∈ Icc 0 t, σs r ≤ s r) (hgM : ∀ r ∈ Icc 0 t, |g r| ≤ M) :
    |∫ r in (0 : ℝ)..t, σs r * escape s r t * g r| ≤ M * (1 - rayBallistic s t) := by
  have hE := continuous_escape hs t
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  rw [← integral_mul_escape hs t, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht
    (((hσs.mul hE).mul hg).abs.intervalIntegrable 0 t)
    ((continuous_const.mul (hs.mul hE)).intervalIntegrable 0 t) fun r hr => ?_
  have e0 := escape_pos s r t
  rw [abs_mul, abs_mul, abs_of_nonneg (hσ0 r hr), abs_of_pos e0]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgM r hr)
  calc σs r * escape s r t * |g r| ≤ s r * escape s r t * M :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hσs_le r hr) e0.le) (hgM r hr) (abs_nonneg _)
          (mul_nonneg ((hσ0 r hr).trans (hσs_le r hr)) e0.le)
    _ = M * (s r * escape s r t) := by ring

theorem one_sub_rayBallistic_le {s : ℝ → ℝ} (hs : Continuous s) {K t : ℝ} (ht : 0 ≤ t)
    (hK : ∀ r ∈ Icc 0 t, s r ≤ K) : 1 - rayBallistic s t ≤ 1 - Real.exp (-(K * t)) := by
  linarith [exp_neg_le_rayBallistic hs ht hK]

theorem one_sub_exp_neg_lt_one (K t : ℝ) : 1 - Real.exp (-(K * t)) < 1 := by
  linarith [Real.exp_pos (-(K * t))]

end Ray

/-! ### Section 2: rays in `ℝ³` -/

section Space

/-- Physical space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Extinction (total attenuation) coefficient `σₜ = σₐ + σₛ`. -/
def extinction (σa σs : E3 → ℝ) : E3 → ℝ := fun y => σa y + σs y

/-- The profile `t ↦ σ (x + t • θ)` of `σ` along the ray from `x` in direction `θ`. -/
def rayProfile (σ : E3 → ℝ) (x θ : E3) : ℝ → ℝ := fun t => σ (x + t • θ)

/-- The (segment) X-ray transform `∫₀ᵀ σ (x + t • θ) dt`. -/
noncomputable def xrayTransform (σ : E3 → ℝ) (x θ : E3) (T : ℝ) : ℝ :=
  rayIntegral (rayProfile σ x θ) T

/-- The ballistic factor `exp (-∫₀ᵀ σ (x + t • θ) dt)` of the albedo operator. -/
noncomputable def ballisticFactor (σ : E3 → ℝ) (x θ : E3) (T : ℝ) : ℝ :=
  rayBallistic (rayProfile σ x θ) T

theorem continuous_rayProfile {σ : E3 → ℝ} (hσ : Continuous σ) (x θ : E3) :
    Continuous (rayProfile σ x θ) :=
  hσ.comp (continuous_const.add (continuous_id.smul continuous_const))

theorem continuous_extinction {σa σs : E3 → ℝ} (ha : Continuous σa) (hs : Continuous σs) :
    Continuous (extinction σa σs) :=
  ha.add hs

/-- The ballistic factor solves the streaming equation `θ · ∇b + σ b = 0` along the ray. -/
theorem hasDerivAt_ballisticFactor {σ : E3 → ℝ} (hσ : Continuous σ) (x θ : E3) (T : ℝ) :
    HasDerivAt (ballisticFactor σ x θ) (-σ (x + T • θ) * ballisticFactor σ x θ T) T :=
  hasDerivAt_rayBallistic (continuous_rayProfile hσ x θ) T

/-- Uniqueness for the streaming equation along a ray. -/
theorem eq_ballisticFactor_of_hasDerivAt {σ : E3 → ℝ} (hσ : Continuous σ) (x θ : E3)
    {v : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (-σ (x + t • θ) * v t) t) (T : ℝ) :
    v T = v 0 * ballisticFactor σ x θ T :=
  eq_rayBallistic_of_hasDerivAt (continuous_rayProfile hσ x θ) hv T

theorem ballisticFactor_pos (σ : E3 → ℝ) (x θ : E3) (T : ℝ) : 0 < ballisticFactor σ x θ T :=
  rayBallistic_pos _ _

theorem xrayTransform_eq_neg_log (σ : E3 → ℝ) (x θ : E3) (T : ℝ) :
    xrayTransform σ x θ T = -Real.log (ballisticFactor σ x θ T) :=
  rayIntegral_eq_neg_log _ _

theorem sigma_eq_deriv_neg_log {σ : E3 → ℝ} (hσ : Continuous σ) (x θ : E3) (T : ℝ) :
    σ (x + T • θ) = deriv (fun T => -Real.log (ballisticFactor σ x θ T)) T :=
  eq_deriv_neg_log_rayBallistic (continuous_rayProfile hσ x θ) T

theorem sigma_eq_of_ballisticFactor_eq {σ₁ σ₂ : E3 → ℝ} (h₁ : Continuous σ₁)
    (h₂ : Continuous σ₂) (x θ : E3) (h : ∀ T, ballisticFactor σ₁ x θ T = ballisticFactor σ₂ x θ T)
    (T : ℝ) : σ₁ (x + T • θ) = σ₂ (x + T • θ) :=
  congrFun (eq_of_rayBallistic_eq (continuous_rayProfile h₁ x θ)
    (continuous_rayProfile h₂ x θ) h) T

theorem abs_xrayTransform_sub_le {σ₁ σ₂ : E3 → ℝ} (h₁ : Continuous σ₁) (h₂ : Continuous σ₂)
    (x θ : E3) {M T : ℝ} (hT : 0 ≤ T) (hM₁ : ∀ t ∈ Icc 0 T, σ₁ (x + t • θ) ≤ M)
    (hM₂ : ∀ t ∈ Icc 0 T, σ₂ (x + t • θ) ≤ M) :
    |xrayTransform σ₁ x θ T - xrayTransform σ₂ x θ T| ≤
      Real.exp (M * T) * |ballisticFactor σ₁ x θ T - ballisticFactor σ₂ x θ T| :=
  abs_rayIntegral_sub_le (continuous_rayProfile h₁ x θ) (continuous_rayProfile h₂ x θ) hT hM₁ hM₂

theorem abs_ballisticFactor_sub_le {σ₁ σ₂ : E3 → ℝ} (x θ : E3) {T : ℝ} (hT : 0 ≤ T)
    (h₁ : ∀ t ∈ Icc 0 T, 0 ≤ σ₁ (x + t • θ)) (h₂ : ∀ t ∈ Icc 0 T, 0 ≤ σ₂ (x + t • θ)) :
    |ballisticFactor σ₁ x θ T - ballisticFactor σ₂ x θ T| ≤
      |xrayTransform σ₁ x θ T - xrayTransform σ₂ x θ T| :=
  abs_rayBallistic_sub_le hT h₁ h₂

theorem abs_xrayTransform_sub_le_of_le {σ₁ σ₂ : E3 → ℝ} (h₁ : Continuous σ₁)
    (h₂ : Continuous σ₂) (x θ : E3) {ε T : ℝ} (hT : 0 ≤ T)
    (hε : ∀ t ∈ Icc 0 T, |σ₁ (x + t • θ) - σ₂ (x + t • θ)| ≤ ε) :
    |xrayTransform σ₁ x θ T - xrayTransform σ₂ x θ T| ≤ ε * T :=
  abs_rayIntegral_sub_le_of_le (continuous_rayProfile h₁ x θ) (continuous_rayProfile h₂ x θ)
    hT hε

/-- Witness: a homogeneous medium `σ ≡ a` has `∫σ = a T` and ballistic factor `e^{-aT}`. -/
theorem ballisticFactor_const (a : ℝ) (x θ : E3) (T : ℝ) :
    xrayTransform (fun _ => a) x θ T = a * T ∧
      ballisticFactor (fun _ => a) x θ T = Real.exp (-(a * T)) := by
  have h : xrayTransform (fun _ => a) x θ T = a * T := by
    simp [xrayTransform, rayIntegral, rayProfile, mul_comm]
  exact ⟨h, by rw [ballisticFactor, rayBallistic, ← xrayTransform, h]⟩

end Space

/-! ### Section 3: the integral-form RTE `u = J f + K u` and the albedo decomposition -/

section Abstract

variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `u` solves the integral form `u = J f + K u` of the RTE: `J` is the (inverse streaming)
ballistic solution operator and `K = J ∘ 𝒦` the scattering operator. -/
def IsRTESolution (J : G →L[ℝ] E) (K : E →L[ℝ] E) (f : G) (u : E) : Prop := u = J f + K u

/-- The Neumann (collision) series `∑ₙ Kⁿ`. -/
noncomputable def neumann (K : E →L[ℝ] E) : E →L[ℝ] E := ∑' n : ℕ, K ^ n

/-- The solution `∑ₙ Kⁿ (J f)`. -/
noncomputable def rteSolution (J : G →L[ℝ] E) (K : E →L[ℝ] E) (f : G) : E := neumann K (J f)

/-- The albedo operator `R ∘ (1 - K)⁻¹ ∘ J`, with `R` the outgoing-trace (measurement) map. -/
noncomputable def albedoOp (J : G →L[ℝ] E) (K : E →L[ℝ] E) (R : E →L[ℝ] F) : G →L[ℝ] F :=
  R ∘L neumann K ∘L J

theorem isRTESolution_rteSolution [CompleteSpace E] (J : G →L[ℝ] E) {K : E →L[ℝ] E}
    (hK : ‖K‖ < 1) (f : G) :
    IsRTESolution J K f (rteSolution J K f) := by
  have h := congrArg (fun A : E →L[ℝ] E => A (J f)) (mul_neg_geom_series K hK)
  simp only [mul_apply_eq_comp, sub_apply,
    one_apply_eq_self] at h
  unfold IsRTESolution rteSolution neumann
  exact sub_eq_iff_eq_add.mp h

theorem isRTESolution_unique {J : G →L[ℝ] E} {K : E →L[ℝ] E} (hK : ‖K‖ < 1) {f : G}
    {u₁ u₂ : E} (h₁ : IsRTESolution J K f u₁) (h₂ : IsRTESolution J K f u₂) : u₁ = u₂ := by
  have hd : u₁ - u₂ = K (u₁ - u₂) := by
    rw [map_sub]
    nth_rewrite 1 [h₁, h₂]
    abel
  have hle : ‖u₁ - u₂‖ ≤ ‖K‖ * ‖u₁ - u₂‖ := (congrArg norm hd).trans_le (K.le_opNorm _)
  have h0 : ‖u₁ - u₂‖ = 0 := by
    nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg K]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem eq_rteSolution [CompleteSpace E] {J : G →L[ℝ] E} {K : E →L[ℝ] E} (hK : ‖K‖ < 1)
    {f : G} {u : E}
    (h : IsRTESolution J K f u) : u = rteSolution J K f :=
  isRTESolution_unique hK h (isRTESolution_rteSolution J hK f)

/-- Neumann (collision) series: `u = ∑ₙ Kⁿ (J f)`. -/
theorem hasSum_neumann [CompleteSpace E] {J : G →L[ℝ] E} {K : E →L[ℝ] E} (hK : ‖K‖ < 1)
    {f : G} {u : E}
    (h : IsRTESolution J K f u) : HasSum (fun n : ℕ => (K ^ n) (J f)) u := by
  rw [eq_rteSolution hK h]
  exact (summable_geometric_of_norm_lt_one hK).hasSum.mapL
    (ContinuousLinearMap.apply ℝ E (J f))

theorem norm_le_of_isRTESolution {J : G →L[ℝ] E} {K : E →L[ℝ] E} (hK : ‖K‖ < 1) {f : G}
    {u : E} (h : IsRTESolution J K f u) : ‖u‖ ≤ ‖J f‖ / (1 - ‖K‖) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖u‖ ≤ ‖J f‖ + ‖K‖ * ‖u‖ := by
    calc ‖u‖ = ‖J f + K u‖ := by rw [← h]
      _ ≤ ‖J f‖ + ‖K u‖ := norm_add_le _ _
      _ ≤ ‖J f‖ + ‖K‖ * ‖u‖ := by gcongr; exact K.le_opNorm u
  linarith

theorem norm_neumann_apply_le [CompleteSpace E] {K : E →L[ℝ] E} (hK : ‖K‖ < 1) (v : E) :
    ‖neumann K v‖ ≤ ‖v‖ / (1 - ‖K‖) := by
  have h := isRTESolution_rteSolution (ContinuousLinearMap.id ℝ E) hK v
  simpa [rteSolution] using norm_le_of_isRTESolution hK h

theorem opNorm_neumann_le [CompleteSpace E] {K : E →L[ℝ] E} (hK : ‖K‖ < 1) :
    ‖neumann K‖ ≤ 1 / (1 - ‖K‖) :=
  ContinuousLinearMap.opNorm_le_bound _ (by have := norm_nonneg K; positivity) fun v => by
    rw [one_div_mul_eq_div]
    exact norm_neumann_apply_le hK v

/-- Collision expansion: ballistic + single scattering + multiple scattering. -/
theorem collision_expansion {J : G →L[ℝ] E} {K : E →L[ℝ] E} {f : G} {u : E}
    (h : IsRTESolution J K f u) : u = J f + K (J f) + K (K u) := by
  nth_rewrite 1 [h]
  nth_rewrite 1 [h]
  rw [map_add, add_assoc]

theorem norm_multiple_le {J : G →L[ℝ] E} {K : E →L[ℝ] E} (hK : ‖K‖ < 1) {f : G} {u : E}
    (h : IsRTESolution J K f u) : ‖K (K u)‖ ≤ ‖K‖ ^ 2 * (‖J f‖ / (1 - ‖K‖)) := by
  calc ‖K (K u)‖ ≤ ‖K‖ * (‖K‖ * ‖u‖) :=
        (K.le_opNorm _).trans (by gcongr; exact K.le_opNorm u)
    _ = ‖K‖ ^ 2 * ‖u‖ := by ring
    _ ≤ ‖K‖ ^ 2 * (‖J f‖ / (1 - ‖K‖)) := by gcongr; exact norm_le_of_isRTESolution hK h

/-- Lipschitz dependence of the transport solution on the scattering operator. -/
theorem norm_sub_le_of_isRTESolution {J : G →L[ℝ] E} {K₁ K₂ : E →L[ℝ] E} (hK₁ : ‖K₁‖ < 1)
    {f : G} {u₁ u₂ : E} (h₁ : IsRTESolution J K₁ f u₁) (h₂ : IsRTESolution J K₂ f u₂) :
    ‖u₁ - u₂‖ ≤ ‖K₁ - K₂‖ * ‖u₂‖ / (1 - ‖K₁‖) := by
  have hd : u₁ - u₂ = K₁ (u₁ - u₂) + (K₁ - K₂) u₂ := by
    rw [map_sub, sub_apply]
    nth_rewrite 1 [h₁, h₂]
    abel
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖u₁ - u₂‖ ≤ ‖K₁‖ * ‖u₁ - u₂‖ + ‖K₁ - K₂‖ * ‖u₂‖ := by
    calc ‖u₁ - u₂‖ = ‖K₁ (u₁ - u₂) + (K₁ - K₂) u₂‖ := by rw [← hd]
      _ ≤ ‖K₁ (u₁ - u₂)‖ + ‖(K₁ - K₂) u₂‖ := norm_add_le _ _
      _ ≤ ‖K₁‖ * ‖u₁ - u₂‖ + ‖K₁ - K₂‖ * ‖u₂‖ := by
        gcongr
        · exact K₁.le_opNorm _
        · exact (K₁ - K₂).le_opNorm _
  linarith

/-- Albedo decomposition `𝒜 = R J + R K J + R K K N J` (ballistic, single, multiple). -/
theorem albedoOp_eq [CompleteSpace E] (J : G →L[ℝ] E) {K : E →L[ℝ] E} (hK : ‖K‖ < 1)
    (R : E →L[ℝ] F) :
    albedoOp J K R = R ∘L J + R ∘L K ∘L J + R ∘L K ∘L K ∘L neumann K ∘L J := by
  ext f
  have h := collision_expansion (isRTESolution_rteSolution J hK f)
  simp only [albedoOp, add_apply, ContinuousLinearMap.comp_apply]
  rw [← map_add, ← map_add]
  exact congrArg R h

theorem opNorm_single_le (J : G →L[ℝ] E) (K : E →L[ℝ] E) (R : E →L[ℝ] F) :
    ‖R ∘L K ∘L J‖ ≤ ‖R‖ * ‖K‖ * ‖J‖ := by
  calc ‖R ∘L K ∘L J‖ ≤ ‖R‖ * ‖K ∘L J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖K‖ * ‖J‖) := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖R‖ * ‖K‖ * ‖J‖ := by ring

theorem opNorm_multiple_le [CompleteSpace E] (J : G →L[ℝ] E) {K : E →L[ℝ] E} (hK : ‖K‖ < 1)
    (R : E →L[ℝ] F) :
    ‖R ∘L K ∘L K ∘L neumann K ∘L J‖ ≤ ‖R‖ * ‖K‖ ^ 2 * ‖J‖ / (1 - ‖K‖) := by
  have hN := opNorm_neumann_le hK
  have hpos : 0 < 1 - ‖K‖ := by linarith
  calc ‖R ∘L K ∘L K ∘L neumann K ∘L J‖
        ≤ ‖R‖ * (‖K‖ * (‖K‖ * (‖neumann K‖ * ‖J‖))) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖K‖ * (‖K‖ * (1 / (1 - ‖K‖) * ‖J‖))) := by gcongr
    _ = ‖R‖ * ‖K‖ ^ 2 * ‖J‖ / (1 - ‖K‖) := by field_simp

end Abstract

/-! ### Section 4: ballistic extraction from separated albedo data -/

section Extraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The separation hypothesis: tested on beams, the albedo is `c • id + S`. -/
def IsSeparated (A S : H → H) (c : ℝ) : Prop := ∀ v, A v = c • v + S v

theorem abs_inner_sub_le_of_separated {A S : H → H} {c : ℝ} (hA : IsSeparated A S c) {f : H}
    (hf : ‖f‖ = 1) : |⟪A f, f⟫ - c| ≤ ‖S f‖ := by
  have e : ⟪A f, f⟫ - c = ⟪S f, f⟫ := by
    rw [hA f, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hf]
    simp
  rw [e]
  simpa [hf] using abs_real_inner_le_norm (S f) f

theorem tendsto_inner_of_separated {A S : H → H} {c : ℝ} (hA : IsSeparated A S c)
    {f : ℕ → H} (hf : ∀ n, ‖f n‖ = 1) (hS : Tendsto (fun n => S (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪A (f n), f n⟫) atTop (𝓝 c) := by
  have h0 : Tendsto (fun n => ‖S (f n)‖) atTop (𝓝 0) := by
    simpa using hS.norm
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0)
  rw [Real.dist_eq]
  exact abs_inner_sub_le_of_separated hA (hf n)

/-- Extraction of the X-ray transform from separated albedo data: `∫σ = lim -log ⟪A fₙ, fₙ⟫`. -/
theorem tendsto_neg_log_inner {A S : H → H} {σ : E3 → ℝ} {x θ : E3} {T : ℝ}
    (hA : IsSeparated A S (ballisticFactor σ x θ T)) {f : ℕ → H} (hf : ∀ n, ‖f n‖ = 1)
    (hS : Tendsto (fun n => S (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => -Real.log ⟪A (f n), f n⟫) atTop (𝓝 (xrayTransform σ x θ T)) := by
  rw [xrayTransform_eq_neg_log]
  exact ((tendsto_inner_of_separated hA hf hS).log (ballisticFactor_pos σ x θ T).ne').neg

/-- Stability from separated data: for one unit beam `f`,
`|∫σ₁ - ∫σ₂| ≤ e^{MT} (|⟪A₁ f, f⟫ - ⟪A₂ f, f⟫| + ‖S₁ f‖ + ‖S₂ f‖)`. -/
theorem abs_xrayTransform_sub_le_of_separated {σ₁ σ₂ : E3 → ℝ} (h₁ : Continuous σ₁)
    (h₂ : Continuous σ₂) (x θ : E3) {M T : ℝ} (hT : 0 ≤ T)
    (hM₁ : ∀ t ∈ Icc 0 T, σ₁ (x + t • θ) ≤ M) (hM₂ : ∀ t ∈ Icc 0 T, σ₂ (x + t • θ) ≤ M)
    {A₁ A₂ S₁ S₂ : H → H} (hA₁ : IsSeparated A₁ S₁ (ballisticFactor σ₁ x θ T))
    (hA₂ : IsSeparated A₂ S₂ (ballisticFactor σ₂ x θ T)) {f : H} (hf : ‖f‖ = 1) :
    |xrayTransform σ₁ x θ T - xrayTransform σ₂ x θ T| ≤
      Real.exp (M * T) * (|⟪A₁ f, f⟫ - ⟪A₂ f, f⟫| + ‖S₁ f‖ + ‖S₂ f‖) := by
  refine (abs_xrayTransform_sub_le h₁ h₂ x θ hT hM₁ hM₂).trans ?_
  gcongr
  have e₁ := abs_inner_sub_le_of_separated hA₁ hf
  have e₂ := abs_inner_sub_le_of_separated hA₂ hf
  calc |ballisticFactor σ₁ x θ T - ballisticFactor σ₂ x θ T|
      = |(ballisticFactor σ₁ x θ T - ⟪A₁ f, f⟫) + (⟪A₁ f, f⟫ - ⟪A₂ f, f⟫)
          + (⟪A₂ f, f⟫ - ballisticFactor σ₂ x θ T)| := by ring_nf
    _ ≤ |ballisticFactor σ₁ x θ T - ⟪A₁ f, f⟫| + |⟪A₁ f, f⟫ - ⟪A₂ f, f⟫|
          + |⟪A₂ f, f⟫ - ballisticFactor σ₂ x θ T| := abs_add_three _ _ _
    _ ≤ |⟪A₁ f, f⟫ - ⟪A₂ f, f⟫| + ‖S₁ f‖ + ‖S₂ f‖ := by
      rw [abs_sub_comm (ballisticFactor σ₁ x θ T)]
      linarith

/-- Witness: the separated model with `S = 0` (pure ballistic beam data) is exact. -/
theorem inner_eq_of_separated_zero (c : ℝ) {f : H} (hf : ‖f‖ = 1) :
    IsSeparated (fun v : H => c • v) (fun _ : H => (0 : H)) c ∧ ⟪c • f, f⟫ = c := by
  refine ⟨fun v => by simp, ?_⟩
  rw [inner_smul_left, real_inner_self_eq_norm_sq, hf]
  simp

end Extraction

end MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D
