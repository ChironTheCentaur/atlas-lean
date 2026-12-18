/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HatVisibilityMargin

/-!
# An explicit constant in the `O(δ)` noisy inverse Born rate

`RestrictedVisibilityBornInversion3D.multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn`
gives `O(δ)` recovery from noisy data on a visible model class, with a noise tolerance `δ₀` and a
constant `C_opt` that are only shown to exist (they come out of
`DoublyTruncatedNoisyTomography.exists_uniform_doublyTruncated_error_law`). This file computes
both.

With an exact left inverse `K` of the first-Born map, `‖K‖ ≤ κ`, `‖G‖ ≤ g`, `‖M‖, ‖u₀‖ ≤ 1`, a
contrast below the same threshold `g ‖η‖ < (ρ/4) sharpDataRadius κ`, and depth
`N(δ) = max 1 ⌈log δ / log ρ⌉`:

  `‖η_N(ϕ_δ) - η‖ ≤ (4 κ + 2 (κ + 2 ‖η‖) / ρ) δ`

for every `0 < δ < min 1 ((ρ/4) sharpDataRadius κ / (g κ + 1))`.

Proof. The per-`δ` error law `norm_doublyTruncated_noisy_sub_le` has the form
`(1 - L)⁻¹ κ δ + ρ^{N+1} W`. Two facts about the scalar majorant make both terms explicit, with
`r = κ ‖M‖ ‖u₀‖` and `s = √(r/(1+r))`:

* the majorant root for data size `a` is at most `(1 + s) a ≤ 2 a` (`majorant_root_le`), because
  `r y / (1 - y) ≤ s / (1 + s)` on the sharp contrast ball (`mul_div_one_sub_le`) and
  `sharpContrastRadius r = (1 + s) sharpDataRadius r` (`sharpContrastRadius_eq`);
* the Lipschitz factor `L = r q (2 - q) / (1 - q)² = r ((1 - q)⁻² - 1)` is convex in `q` and equals
  `1` at the sharp contrast radius, so `q ≤ θ · sharpContrastRadius r` gives `L ≤ θ`
  (`lipschitz_le`); here `θ = 3/4`, so `(1 - L)⁻¹ ≤ 4`.

The data size is `a = ρ⁻¹ (2 ‖η‖ + κ δ)`, using `‖K (F η)‖ ≤ 2 ‖η‖` (`r · sharpDataRadius r ≤ 1/4`).

* `norm_invBornPartialSum_sub_le_explicit`, `invBornPartialSum_explicit_rate`: abstract system.
* `multiAngle_helmholtz3D_explicit_rate_of_visibleOn`: visible model classes, `κ = √|ι| / c`,
  `g = k_max² √(R/2π)`.
* `voxelClass_explicit_rate`, `hatClass_explicit_rate`: with the margins of
  `VoxelVisibilityMargin` (`κ = √|ι| (π/2)³`) and `HatVisibilityMargin` (`κ = √|ι| (π/2)⁶`).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace MathlibExt.Analysis.Scattering.ExplicitNoisyRate

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-- `√(r/(1+r))`. -/
def sRad (r : ℝ) : ℝ := Real.sqrt (r / (1 + r))

theorem sRad_eq {r : ℝ} (hr : 0 ≤ r) : sRad r = Real.sqrt r / Real.sqrt (1 + r) := by
  rw [sRad, Real.sqrt_div' r (by linarith : (0:ℝ) ≤ 1 + r)]

theorem sRad_nonneg (r : ℝ) : 0 ≤ sRad r := Real.sqrt_nonneg _

theorem sRad_lt_one {r : ℝ} (hr : 0 ≤ r) : sRad r < 1 := by
  rw [sRad, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
  linarith

/-- `sharpContrastRadius r = (1 + s) sharpDataRadius r`. -/
theorem sharpContrastRadius_eq {r : ℝ} (hr : 0 ≤ r) :
    sharpContrastRadius r = (1 + sRad r) * sharpDataRadius r := by
  have ha : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  rw [sharpContrastRadius, sharpDataRadius, ← sRad, sRad_eq hr]
  field_simp
  nlinarith [ha2, hb2]

theorem sharpDataRadius_le_sharpContrastRadius' {r : ℝ} (hr : 0 ≤ r) :
    sharpDataRadius r ≤ sharpContrastRadius r := by
  rw [sharpContrastRadius_eq hr]
  have := sharpDataRadius_pos hr
  nlinarith [sRad_nonneg r]

/-- `r * sharpDataRadius r ≤ 1/4`. -/
theorem mul_sharpDataRadius_le {r : ℝ} (hr : 0 ≤ r) : r * sharpDataRadius r ≤ 1 / 4 := by
  set a := Real.sqrt (1 + r)
  set b := Real.sqrt r
  have ha2 : a ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = r := Real.sq_sqrt hr
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  rw [sharpDataRadius]
  change r * (a - b) ^ 2 ≤ 1 / 4
  have h1 : (a + b) * (a - b) = 1 := by nlinarith
  have h2 : 2 * (b * (a - b)) ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hab)]
  have h3 : 0 ≤ b * (a - b) := mul_nonneg hb (sub_nonneg.mpr hab)
  rw [← hb2]
  nlinarith

/-- On the sharp contrast ball, `r y / (1 - y) ≤ s / (1 + s)`. -/
theorem mul_div_one_sub_le {r y : ℝ} (hr : 0 ≤ r)
    (hy : y ≤ sharpContrastRadius r) :
    r * y / (1 - y) ≤ sRad r / (1 + sRad r) := by
  set a := Real.sqrt (1 + r)
  set b := Real.sqrt r
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = r := Real.sq_sqrt hr
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hs : sRad r = b / a := sRad_eq hr
  rw [sharpContrastRadius, ← sRad, hs] at hy
  rw [hs]
  rcases hb.eq_or_lt with hb0 | hbpos
  · have hr0 : r = 0 := by rw [← hb2, ← hb0]; ring
    rw [hr0, ← hb0]
    simp
  have hya : y * a ≤ a - b := by
    have := mul_le_mul_of_nonneg_right hy ha.le
    rwa [sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at this
  have hy1 : y < 1 := by nlinarith
  have hden : 0 < 1 - y := by linarith
  have hab1 : (a - b) * (a + b) = 1 := by nlinarith
  rw [show b / a / (1 + b / a) = b / (a + b) by field_simp, div_le_div_iff₀ hden (by linarith)]
  rw [← hb2]
  have key : y * a * (a + b) ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key hb]


/-- **The majorant root grows at most like `(1 + s) a`.** -/
theorem majorant_root_le {g m U₀ a w B : ℝ} (hm : 0 ≤ m) (hU : 0 ≤ U₀) (hw : 0 ≤ w)
    (hBeq : B = U₀ + g * w * B) (hweq : w = a + m * w * (B - U₀))
    (hgw : g * w < sharpContrastRadius (m * U₀)) :
    w ≤ (1 + sRad (m * U₀)) * a := by
  have hr : 0 ≤ m * U₀ := mul_nonneg hm hU
  have hgw1 : g * w < 1 := hgw.trans_le (sharpContrastRadius_le_one _)
  have hden : 0 < 1 - g * w := by linarith
  have hB : B = U₀ / (1 - g * w) := by
    rw [eq_div_iff hden.ne']
    linarith
  set t := m * U₀ * (g * w) / (1 - g * w)
  have ht : t ≤ sRad (m * U₀) / (1 + sRad (m * U₀)) :=
    mul_div_one_sub_le hr hgw.le
  have hne : 1 - g * w ≠ 0 := hden.ne'
  have hwt : m * w * (B - U₀) = w * t := by
    rw [hB, show U₀ / (1 - g * w) - U₀ = U₀ * (g * w) / (1 - g * w) by field_simp; ring]
    simp only [t]
    ring
  rw [hwt] at hweq
  have hs0 := sRad_nonneg (m * U₀)
  have h1s : 0 < 1 + sRad (m * U₀) := by linarith
  have ha : w * (1 - sRad (m * U₀) / (1 + sRad (m * U₀))) ≤ a := by
    have : w * t ≤ w * (sRad (m * U₀) / (1 + sRad (m * U₀))) := mul_le_mul_of_nonneg_left ht hw
    nlinarith
  have heq : 1 - sRad (m * U₀) / (1 + sRad (m * U₀)) = 1 / (1 + sRad (m * U₀)) := by
    field_simp
    ring
  rw [heq, mul_one_div, div_le_iff₀ h1s] at ha
  linarith

/-- **Lipschitz constant of the inverse Born map, explicitly.** If `q ≤ θ · sharpContrastRadius r`
with `θ ∈ [0, 1]`, then `r q (2 - q) / (1 - q)² ≤ θ`. -/
theorem lipschitz_le {r q θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hq : q ≤ θ * sharpContrastRadius r) :
    r * q * (2 - q) / (1 - q) ^ 2 ≤ θ := by
  rcases hr.eq_or_lt with hr0 | hrpos
  · rw [← hr0]; simp [hθ0]
  set s := sRad r
  have hs_sq : s ^ 2 = r / (1 + r) := Real.sq_sqrt (by positivity)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs1 : s < 1 := sRad_lt_one hr
  have hz : 0 < (1 - θ) + θ * s := by
    rcases hθ0.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith
  have hq1 : (1 - θ) + θ * s ≤ 1 - q := by
    rw [sharpContrastRadius, ← sRad] at hq
    nlinarith
  have hden : 0 < 1 - q := hz.trans_le hq1
  -- convexity of `t ↦ t⁻²`
  have hconv := (convexOn_zpow (-2 : ℤ)).2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hspos)
    (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul, mul_one, one_zpow] at hconv
  have hzp : ((1 - θ) + θ * s) ^ (-2 : ℤ) = 1 / ((1 - θ) + θ * s) ^ 2 := by
    rw [zpow_neg, one_div]; norm_cast
  have hsp : s ^ (-2 : ℤ) = 1 / s ^ 2 := by
    rw [zpow_neg, one_div]; norm_cast
  rw [hzp, hsp] at hconv
  have hmono : 1 / (1 - q) ^ 2 ≤ 1 / ((1 - θ) + θ * s) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hz.le hq1 2)
  have hid : r * q * (2 - q) / (1 - q) ^ 2 = r * (1 / (1 - q) ^ 2 - 1) := by
    field_simp
    ring
  have hr1 : r * (1 / s ^ 2 - 1) = 1 := by
    rw [hs_sq]
    field_simp
    ring
  rw [hid]
  calc r * (1 / (1 - q) ^ 2 - 1) ≤ r * ((1 - θ) + θ * (1 / s ^ 2) - 1) := by
        gcongr
        exact hmono.trans hconv
    _ = θ * (r * (1 / s ^ 2 - 1)) := by ring
    _ = θ := by rw [hr1, mul_one]


section Abstract

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace U] [CompleteSpace F] in
/-- The inverse Born series is majorised by any root `w` of the generating-function equations. -/
theorem invBorn_majorant_of_root (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (ϕ : F)
    {κ a w B : ℝ} (hκ : 0 ≤ κ) (hK : ‖K‖ ≤ κ) (hϕa : ‖K ϕ‖ ≤ a) (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hBeq : B = ‖S.u₀‖ + ‖S.G‖ * w * B) (hweq : w = a + κ * ‖S.M‖ * w * (B - ‖S.u₀‖)) :
    Summable (fun n => ‖S.invBornTerm K ϕ n‖) ∧ (∑' n : ℕ, ‖S.invBornTerm K ϕ n‖ ≤ w) ∧
      ‖S.invBornSum K ϕ‖ ≤ w := by
  have hpart := invBorn_partial_sum_le_of_le S K ϕ hκ hK hϕa hw hB hBeq hweq
  have hsum_abs : Summable fun n => ‖S.invBornTerm K ϕ n‖ := by
    refine summable_of_sum_range_le (c := w) (fun _ => norm_nonneg _) fun N => ?_
    cases N with
    | zero => simpa using hw
    | succ N => exact (hpart N).2
  have htsum_le : ∑' n : ℕ, ‖S.invBornTerm K ϕ n‖ ≤ w :=
    hsum_abs.tsum_le_of_sum_range_le fun N => by
      cases N with
      | zero => simpa using hw
      | succ N => exact (hpart N).2
  exact ⟨hsum_abs, htsum_le, (norm_tsum_le_tsum_norm hsum_abs).trans htsum_le⟩

/-- **EXPLICIT `O(δ)` ERROR BOUND FOR THE TRUNCATED INVERSE BORN SERIES.** With an exact left
inverse `K` of the first-Born map (`‖K‖ ≤ κ`), `‖G‖ ≤ g`, `‖M‖, ‖u₀‖ ≤ 1`, a contrast below the
threshold `g ‖η‖ < (ρ/4) sharpDataRadius κ`, noise `‖ϕ_δ - F η‖ ≤ δ ≤ 1` with
`g κ δ ≤ (ρ/4) sharpDataRadius κ`, and a depth `N` with `ρ^{N+1} ≤ δ`:

  `‖∑_{n ≤ N} (inverse Born term n of ϕ_δ) - η‖ ≤ (4 κ + 2 (κ + 2 ‖η‖) / ρ) δ`. -/
theorem norm_invBornPartialSum_sub_le_explicit (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ g ρ δ : ℝ} (hK : ‖K‖ ≤ κ)
    (hG : ‖S.G‖ ≤ g) (hM : ‖S.M‖ ≤ 1) (hu : ‖S.u₀‖ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : E}
    (hη : g * ‖η‖ < (ρ / 4) * sharpDataRadius κ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδκ : g * (κ * δ) ≤ (ρ / 4) * sharpDataRadius κ) {ϕ_δ : F}
    (hnoise : ‖ϕ_δ - S.forwardMap η‖ ≤ δ) {N : ℕ} (hN : ρ ^ (N + 1) ≤ δ) :
    ‖invBornPartialSum S K ϕ_δ N - η‖ ≤ (4 * κ + 2 * (κ + 2 * ‖η‖) / ρ) * δ := by
  have hκ : 0 ≤ κ := (norm_nonneg K).trans hK
  have hg : 0 ≤ g := (norm_nonneg S.G).trans hG
  set r := κ * ‖S.M‖ * ‖S.u₀‖ with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hrκ : r ≤ κ := by
    calc r = κ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ κ * (1 * 1) := by gcongr
      _ = κ := by ring
  set σ := sharpDataRadius r
  have hσpos : 0 < σ := sharpDataRadius_pos hr0
  have hσ1 : σ ≤ 1 := sharpDataRadius_le_one hr0
  have hσκ : sharpDataRadius κ ≤ σ := sharpDataRadius_anti hr0 hrκ
  set qη := ‖S.G‖ * ‖η‖
  have hqη0 : 0 ≤ qη := by positivity
  have hqη : qη < (ρ / 4) * σ := by
    calc qη ≤ g * ‖η‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
      _ < (ρ / 4) * sharpDataRadius κ := hη
      _ ≤ (ρ / 4) * σ := by gcongr
  have hqη4 : qη ≤ σ / 4 := by
    have : (ρ / 4) * σ ≤ (1 / 4) * σ := mul_le_mul_of_nonneg_right (by linarith) hσpos.le
    linarith
  have hGκδ : ‖S.G‖ * (κ * δ) ≤ (ρ / 4) * σ := by
    calc ‖S.G‖ * (κ * δ) ≤ g * (κ * δ) := by gcongr
      _ ≤ (ρ / 4) * sharpDataRadius κ := hδκ
      _ ≤ (ρ / 4) * σ := by gcongr
  -- `K (F η)` is within `‖η‖` of `η`
  have hqη1 : qη < 1 := by linarith
  have hfwd := S.norm_forwardMap_sub_firstBorn_le hqη1
  have hrq : r * qη ≤ 1 / 16 := by
    have h1 := mul_sharpDataRadius_le hr0
    have h2 : r * qη ≤ r * (σ / 4) := mul_le_mul_of_nonneg_left hqη4 hr0
    linarith
  have hKF : ‖K (S.forwardMap η)‖ ≤ 2 * ‖η‖ := by
    have hsplit : K (S.forwardMap η) = η + K (S.forwardMap η - S.firstBorn η) := by
      rw [map_sub, hleft]; abel
    have h1 : ‖K (S.forwardMap η - S.firstBorn η)‖ ≤ ‖η‖ := by
      have hden : 0 < 1 - qη := by linarith
      calc ‖K (S.forwardMap η - S.firstBorn η)‖
          ≤ κ * (‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - qη)) :=
            (K.le_opNorm _).trans (mul_le_mul hK hfwd (norm_nonneg _) hκ)
        _ = r * qη * ‖η‖ / (1 - qη) := by simp only [r, qη]; ring
        _ ≤ ‖η‖ := by
            rw [div_le_iff₀ hden]
            have : r * qη ≤ 1 - qη := by linarith
            rw [mul_comm ‖η‖]
            exact mul_le_mul_of_nonneg_right this (norm_nonneg η)
    rw [hsplit]
    linarith [norm_add_le η (K (S.forwardMap η - S.firstBorn η))]
  have hKϕ : ‖K ϕ_δ‖ ≤ 2 * ‖η‖ + κ * δ := by
    have hsplit : K ϕ_δ = K (S.forwardMap η) + K (ϕ_δ - S.forwardMap η) := by
      rw [map_sub]; abel
    have h1 : ‖K (ϕ_δ - S.forwardMap η)‖ ≤ κ * δ :=
      (K.le_opNorm _).trans (mul_le_mul hK hnoise (norm_nonneg _) hκ)
    rw [hsplit]
    linarith [norm_add_le (K (S.forwardMap η)) (K (ϕ_δ - S.forwardMap η))]
  -- the common data bound `a`
  set a := ρ⁻¹ * (2 * ‖η‖ + κ * δ)
  have hρinv : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).mpr hρ1.le
  have hb0 : 0 ≤ 2 * ‖η‖ + κ * δ := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hKϕa : ‖K ϕ_δ‖ ≤ a := hKϕ.trans (le_mul_of_one_le_left hb0 hρinv)
  have hKϕρa : ‖K (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ)‖ ≤ a := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hρ0)]
    exact mul_le_mul_of_nonneg_left hKϕ (by positivity)
  have hx : ‖S.G‖ * a ≤ (3 / 4) * σ := by
    have h1 : ‖S.G‖ * a = ρ⁻¹ * (2 * qη + ‖S.G‖ * (κ * δ)) := by simp only [a, qη]; ring
    rw [h1, inv_mul_le_iff₀ hρ0]
    have h2 : 2 * qη ≤ 2 * ((ρ / 4) * σ) := by linarith
    linarith
  have hxlt : ‖S.G‖ * a < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) := by
    change ‖S.G‖ * a < σ
    linarith
  obtain ⟨w, B, hw, hB, hgw_crit, -, hBeq, hweq, -⟩ :=
    exists_majorant_root (norm_nonneg S.G) (by positivity : 0 ≤ κ * ‖S.M‖) (norm_nonneg S.u₀)
      ha0 hxlt
  have hwa : w ≤ (1 + sRad r) * a := majorant_root_le (by positivity) (norm_nonneg _) hw hBeq hweq
    hgw_crit
  have hs0 := sRad_nonneg r
  have hs1 := sRad_lt_one hr0
  have hw2 : w ≤ 2 * a := hwa.trans (mul_le_mul_of_nonneg_right (by linarith) ha0)
  obtain ⟨-, -, hIBS⟩ := invBorn_majorant_of_root S K ϕ_δ hκ hK hKϕa hw hB hBeq hweq
  obtain ⟨-, htail, -⟩ :=
    invBorn_majorant_of_root S K (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) hκ hK hKϕρa hw hB hBeq hweq
  have hη_half : ‖S.G‖ * ‖η‖ < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
    change qη < σ / 2
    linarith
  have hϕδ : ‖S.G‖ * ‖K ϕ_δ‖ < ρ * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) := by
    change ‖S.G‖ * ‖K ϕ_δ‖ < ρ * σ
    have h1 : ‖S.G‖ * ‖K ϕ_δ‖ ≤ ρ * (‖S.G‖ * a) := by
      calc ‖S.G‖ * ‖K ϕ_δ‖ ≤ ‖S.G‖ * (2 * ‖η‖ + κ * δ) := by gcongr
        _ = ρ * (‖S.G‖ * a) := by simp only [a]; field_simp
    calc ‖S.G‖ * ‖K ϕ_δ‖ ≤ ρ * (‖S.G‖ * a) := h1
      _ ≤ ρ * ((3 / 4) * σ) := mul_le_mul_of_nonneg_left hx hρ0.le
      _ < ρ * σ := mul_lt_mul_of_pos_left (by linarith) hρ0
  obtain ⟨-, hdt⟩ := norm_doublyTruncated_noisy_sub_le S hκ hρ0 hρ1 K K hleft hK hK hη_half
    hnoise hϕδ N
  set R := max ‖S.invBornSum K ϕ_δ‖ ‖η‖
  set q := ‖S.G‖ * R
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ (3 / 4) * sharpContrastRadius r := by
    rw [sharpContrastRadius_eq hr0]
    have h1 : q = max (‖S.G‖ * ‖S.invBornSum K ϕ_δ‖) qη := mul_max_of_nonneg _ _ (norm_nonneg S.G)
    rw [h1]
    refine max_le ?_ ?_
    · calc ‖S.G‖ * ‖S.invBornSum K ϕ_δ‖ ≤ ‖S.G‖ * ((1 + sRad r) * a) :=
            mul_le_mul_of_nonneg_left (hIBS.trans hwa) (norm_nonneg S.G)
        _ = (1 + sRad r) * (‖S.G‖ * a) := by ring
        _ ≤ (1 + sRad r) * ((3 / 4) * σ) := by gcongr
        _ = (3 / 4) * ((1 + sRad r) * σ) := by ring
    · have : σ ≤ (1 + sRad r) * σ := le_mul_of_one_le_left hσpos.le (by linarith)
      linarith
  have hL : κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2 ≤ 3 / 4 := by
    have h1 : κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2 =
        r * q * (2 - q) / (1 - q) ^ 2 := by simp only [r, q]; ring
    rw [h1]
    exact lipschitz_le hr0 (by norm_num) (by norm_num) hq
  set L := κ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
  have hinvL : (1 - L)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hρN : ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) n‖ ≤
      δ * (2 * a) :=
    mul_le_mul hN (htail.trans hw2) (tsum_nonneg fun _ => norm_nonneg _) hδ0
  rw [sub_self, norm_zero, mul_zero, add_zero] at hdt
  calc ‖invBornPartialSum S K ϕ_δ N - η‖
      ≤ (1 - L)⁻¹ * κ * δ + ρ ^ (N + 1) *
          ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : 𝕜) • ϕ_δ) n‖ := hdt
    _ ≤ 4 * κ * δ + δ * (2 * a) := by gcongr
    _ ≤ (4 * κ + 2 * (κ + 2 * ‖η‖) / ρ) * δ := by
        simp only [a]
        have : κ * δ ≤ κ := mul_le_of_le_one_right hκ hδ1
        rw [show (4 * κ + 2 * (κ + 2 * ‖η‖) / ρ) * δ = 4 * κ * δ + δ * (2 * (ρ⁻¹ *
          (2 * ‖η‖ + κ))) by field_simp; ring]
        gcongr

/-- The explicit noise tolerance `δ₀ = min 1 ((ρ/4) sharpDataRadius κ / (g κ + 1))`. -/
def explicitNoiseLevel (g κ ρ : ℝ) : ℝ := min 1 ((ρ / 4) * sharpDataRadius κ / (g * κ + 1))

/-- The explicit rate constant `C_opt = 4 κ + 2 (κ + 2 ‖η‖) / ρ`. -/
def explicitRateConst (κ ρ t : ℝ) : ℝ := 4 * κ + 2 * (κ + 2 * t) / ρ

theorem explicitNoiseLevel_pos {g κ ρ : ℝ} (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hρ0 : 0 < ρ) :
    0 < explicitNoiseLevel g κ ρ :=
  lt_min one_pos (div_pos (mul_pos (by linarith) (sharpDataRadius_pos hκ)) (by positivity))

theorem explicitNoiseLevel_le_one (g κ ρ : ℝ) : explicitNoiseLevel g κ ρ ≤ 1 := min_le_left _ _

theorem explicitRateConst_nonneg {κ ρ t : ℝ} (hκ : 0 ≤ κ) (hρ0 : 0 < ρ) (ht : 0 ≤ t) :
    0 ≤ explicitRateConst κ ρ t := by
  unfold explicitRateConst; positivity

/-- **EXPLICIT `O(δ)` RATE WITH THE LOGARITHMIC DEPTH SCHEDULE.** Under the hypotheses of
`norm_invBornPartialSum_sub_le_explicit`, for every `δ ∈ (0, δ₀)` with
`δ₀ = explicitNoiseLevel g κ ρ` and depth `N(δ) = max 1 ⌈log δ / log ρ⌉`, the error is at most
`explicitRateConst κ ρ ‖η‖ · δ = (4 κ + 2 (κ + 2 ‖η‖) / ρ) δ`. -/
theorem invBornPartialSum_explicit_rate (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ g ρ : ℝ} (hK : ‖K‖ ≤ κ)
    (hG : ‖S.G‖ ≤ g) (hM : ‖S.M‖ ≤ 1) (hu : ‖S.u₀‖ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : E}
    (hη : g * ‖η‖ < (ρ / 4) * sharpDataRadius κ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < explicitNoiseLevel g κ ρ) {ϕ_δ : F} (hnoise : ‖ϕ_δ - S.forwardMap η‖ ≤ δ) :
    ‖invBornPartialSum S K ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤
      explicitRateConst κ ρ ‖η‖ * δ := by
  have hκ : 0 ≤ κ := (norm_nonneg K).trans hK
  have hg : 0 ≤ g := (norm_nonneg S.G).trans hG
  have hδ1 : δ ≤ 1 := hδ.le.trans (explicitNoiseLevel_le_one g κ ρ)
  have hden : 0 < g * κ + 1 := by positivity
  have hδκ : g * (κ * δ) ≤ (ρ / 4) * sharpDataRadius κ := by
    have h1 : δ ≤ (ρ / 4) * sharpDataRadius κ / (g * κ + 1) := hδ.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hden] at h1
    nlinarith
  have hN : ρ ^ (max 1 (optimalTruncOrder ρ δ) + 1) ≤ δ :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.add_le_add_right (le_max_right 1 _) 1)).trans
      (pow_optimalTruncOrder_succ_le hρ0 hρ1 hδ0 hδ1)
  exact norm_invBornPartialSum_sub_le_explicit S K hleft hK hG hM hu hρ0 hρ1 hη hδ0.le hδ1 hδκ
    hnoise hN

end Abstract

section Restricted

variable {𝕜 E E' U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D in
/-- The explicit rate through a restricted system (a model class `i : E' → E`). -/
theorem restrict_explicit_rate (S : LippmannSchwingerSystem 𝕜 E U F) {i : E' →L[𝕜] E}
    (hi : ‖i‖ ≤ 1) (K : F →L[𝕜] E') (hleft : ∀ x : E', K (S.firstBorn (i x)) = x)
    {κ g ρ : ℝ} (hK : ‖K‖ ≤ κ) (hG : ‖S.G‖ ≤ g) (hM : ‖S.M‖ ≤ 1) (hu : ‖S.u₀‖ ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : E'} (hη : g * ‖η‖ < (ρ / 4) * sharpDataRadius κ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < explicitNoiseLevel g κ ρ) {ϕ_δ : F}
    (hnoise : ‖ϕ_δ - S.forwardMap (i η)‖ ≤ δ) :
    ‖invBornPartialSum (restrict S i) K ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤
      explicitRateConst κ ρ ‖η‖ * δ := by
  rw [← restrict_forwardMap] at hnoise
  exact invBornPartialSum_explicit_rate (restrict S i) K hleft hK
    ((norm_restrict_G_le S hi).trans hG) ((norm_restrict_M_le S hi).trans hM) hu hρ0 hρ1 hη hδ0
    hδ hnoise

end Restricted


section Helmholtz3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.HatVisibilityMargin

variable {ι : Type*} [Fintype ι]

/-- **EXPLICIT `O(δ)` NOISY RECOVERY ON A VISIBLE MODEL CLASS.** With visibility margin `c > 0` on
`V`, `κ = √|ι| / c`, `g = k_max² √(R/2π)` and `η ∈ V` below the threshold
`g ‖η‖ < (ρ/4) sharpDataRadius κ`: for every noise level `0 < δ < explicitNoiseLevel g κ ρ` and
every data `ϕ_δ` within `δ` of the nonlinear multi-view data, the inverse Born sum of depth
`max 1 ⌈log δ / log ρ⌉` preconditioned by `visibleLeftInverse` recovers `η` within
`(4 κ + 2 (κ + 2 ‖η‖) / ρ) δ`. -/
theorem multiAngle_helmholtz3D_explicit_rate_of_visibleOn (k : ι → ℝ) (θ : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ} (hc : 0 < c)
    (hvis : VisibleOn Y hY V c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : V}
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < explicitNoiseLevel (maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
      (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) ρ) (ϕ_δ : ι → L2R 3)
    (hnoise : ‖ϕ_δ - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
      (modelInclusion hV η)‖ ≤ δ) :
    ‖invBornPartialSum (visibleHelmholtz3DSystem k θ hX Y hY hR hXsub hV)
        (visibleLeftInverse Y hY V hc hvis) ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤
      explicitRateConst (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) ρ ‖η‖ * δ :=
  restrict_explicit_rate (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub)
    (norm_modelInclusion_le hV) (visibleLeftInverse Y hY V hc hvis)
    (visibleLeftInverse_firstBorn k θ hX Y hY hR hXsub hV hc hvis)
    (norm_visibleLeftInverse_le Y hY V hc hvis) (norm_multiAngleVolumeBilin_le k hX hR hXsub)
    (norm_multiAngleMeasBilin_le_one k θ hX Y hY) (norm_multiAngleIncidentWave_le_one k θ X)
    hρ0 hρ1 (by simpa [mul_assoc] using hη) hδ0 hδ hnoise

/-- **Explicit noisy rate on a voxel class** (margin `(2/π)³`, `κ = √|ι| (π/2)³`). -/
theorem voxelClass_explicit_rate (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {κ' : Type*} [Fintype κ'] {h : ℝ} (hh : 0 < h)
    {n : κ' → Fin 3 → ℤ} (hn : Function.Injective n) (hvox : ∀ k, voxel h (n k) ⊆ X)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η : voxelClass hh n}
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < explicitNoiseLevel (maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
      (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3) ρ) (ϕ_δ : ι → L2R 3)
    (hnoise : ‖ϕ_δ - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
      (modelInclusion (voxelClass_le_supportedL2 hh n hX hvox) η)‖ ≤ δ) :
    ‖invBornPartialSum (visibleHelmholtz3DSystem k θ hX Y hY hR hXsub
          (voxelClass_le_supportedL2 hh n hX hvox))
        (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
          (visibleOn_voxelClass hh hn Y hY hQ)) ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤
      explicitRateConst (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3) ρ ‖η‖ * δ := by
  have e : Real.sqrt (Fintype.card ι : ℝ) * ((2 / Real.pi) ^ 3)⁻¹ =
      Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3 := by rw [inv_two_div_pi_pow]
  have := multiAngle_helmholtz3D_explicit_rate_of_visibleOn k θ hX Y hY hR hXsub
    (voxelClass_le_supportedL2 hh n hX hvox) (by positivity) (visibleOn_voxelClass hh hn Y hY hQ)
    hρ0 hρ1 (by rwa [e]) hδ0 (by rwa [e]) ϕ_δ hnoise
  rwa [e] at this

/-- **Explicit noisy rate on a hat class** (margin `(2/π)⁶`, `κ = √|ι| (π/2)⁶`). -/
theorem hatClass_explicit_rate (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {κ' : Type*} [Fintype κ'] {h : ℝ} (hh : 0 < h)
    {n : κ' → Fin 3 → ℤ} (hn : Function.Injective n) (hsupp : ∀ k, hatSupport h (n k) ⊆ X)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η : hatClass hh n}
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 6))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < explicitNoiseLevel (maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
      (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 6) ρ) (ϕ_δ : ι → L2R 3)
    (hnoise : ‖ϕ_δ - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
      (modelInclusion (hatClass_le_supportedL2 hh n hX hsupp) η)‖ ≤ δ) :
    ‖invBornPartialSum (visibleHelmholtz3DSystem k θ hX Y hY hR hXsub
          (hatClass_le_supportedL2 hh n hX hsupp))
        (visibleLeftInverse Y hY (hatClass hh n) (by positivity)
          (visibleOn_hatClass hh hn Y hY hQ)) ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤
      explicitRateConst (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 6) ρ ‖η‖ * δ := by
  have e : Real.sqrt (Fintype.card ι : ℝ) * ((2 / Real.pi) ^ (2 * 3))⁻¹ =
      Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 6 := by rw [inv_two_div_pi_pow_six]
  have := multiAngle_helmholtz3D_explicit_rate_of_visibleOn k θ hX Y hY hR hXsub
    (hatClass_le_supportedL2 hh n hX hsupp) (by positivity) (visibleOn_hatClass hh hn Y hY hQ)
    hρ0 hρ1 (by rwa [e]) hδ0 (by rwa [e]) ϕ_δ hnoise
  rwa [e] at this

end Helmholtz3D

end MathlibExt.Analysis.Scattering.ExplicitNoisyRate
