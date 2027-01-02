/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UniformChartConstants3D
public import MathlibExt.Analysis.Scattering.TensorChartClass3D

/-!
# `LateralCover` at the exact radii, for every chart of the class (tensor rigidity, 5d)

`UniformChartConstants3D.LateralCover` needs an `a_c` with `ρMc r d (latCos a_c) ≤ s₀`
(the lens edge `tan φ_c ≤ a_c`) and `√2 a_c < Y_c`. The leading-order radii `a_c = t`,
`Y_c = t √(λ₂ − λ_t − λ_w)` (`t² = η / c_M`, `c_M = d r (1 + d) / 2`) are not enough: exactly,
`tan φ_c = t (1 + (3 + d − d²) t²/8 + …) > t` (REVIEW_1736_KAPPAMAX addendum, L1; control
`leading_order_ac_fails`). Here:

* `ac_spec`: the explicit `a_c = t / √(1 − t²)` satisfies `ρMc r d (latCos a_c) ≤ s₀` for `t < 1`
  (no expansion: `latCos a_c = √(1 − t²)` and `√(1 − x) ≤ 1 − x/2`).
* `Yc_sq_ge`: the exact room edge `Y_c = √(1/c² − 1)`, `c = cosC r d η (κ η)` (the region of slack
  `κ η`, `κ ≥ 1`), has `Y_c² ≥ (1 + κ) t²` with no correction term.
* `sqrt_two_ac_lt_Yc`: `√2 a_c < Y_c` once `2 < (1 + κ)(1 − t²)`.
* `lateralCover_class`: for the class `K`, with `κ = λ₂ − λ_t − λ_w − 1` (so `1 + κ > 2` is the
  field `lateral_room`), every chart with `d ∈ [d_lo, d_hi]`, `r ∈ [r_lo, r_hi]` and
  `0 < η ≤ ηLat K` gets the four half-planes of `LateralCover`. `ηLat K` is the new term of 5d's
  `η₀(K)`; it uses `d_lo > 0` and `r_lo > 0` (uniformity: `c_M → 0` as `d → 0`).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.LateralCoverClass3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm)
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D
open MathlibExt.Analysis.Scattering.UniformChartConstants3D

variable {r d η : ℝ}

/-! ## The radii -/

/-- `t = √(η / c_M)`, `c_M = d r (1 + d) / 2`. -/
def tOf (r d η : ℝ) : ℝ := √(2 * η / (d * r * (1 + d)))

/-- The explicit lens-edge radius `a_c = t / √(1 − t²)`. -/
def acOf (r d η : ℝ) : ℝ := tOf r d η / √(1 - tOf r d η ^ 2)

/-- The exact room edge `Y_c = √(1/c² − 1)`, `c = cosC r d η (κ η)`. -/
def YcOf (r d η κ : ℝ) : ℝ := √(1 / cosC r d η (κ * η) ^ 2 - 1)

lemma tOf_sq (hd : 0 < d) (hr : 0 < r) (hη : 0 ≤ η) :
    tOf r d η ^ 2 = 2 * η / (d * r * (1 + d)) :=
  Real.sq_sqrt (by positivity)

lemma tOf_nonneg : 0 ≤ tOf r d η := Real.sqrt_nonneg _

/-- `η = c_M t²`. -/
lemma eta_eq (hd : 0 < d) (hr : 0 < r) (hη : 0 ≤ η) :
    η = d * r * (1 + d) / 2 * tOf r d η ^ 2 := by
  rw [tOf_sq hd hr hη]; field_simp

/-! ## (a) `a_c` is beyond the lens edge -/

lemma latCos_div {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) : latCos (t / √(1 - t ^ 2)) = √(1 - t ^ 2) := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 h1
  have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1.le
  have : 1 + (t / √(1 - t ^ 2)) ^ 2 = (√(1 - t ^ 2))⁻¹ ^ 2 := by
    rw [div_pow, hsq, inv_pow, hsq]; field_simp; ring
  unfold latCos
  rw [this, Real.sqrt_sq (by positivity), inv_inv]

lemma sqrt_one_sub_le {x : ℝ} (hx : x ≤ 2) : √(1 - x) ≤ 1 - x / 2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩

/-- **(a)** For `0 ≤ t < 1`, `0 ≤ d ≤ 1`, `0 < r` and `η ≤ c_M t²`, the radius `t / √(1 − t²)` is
beyond the lens edge: `ρMc r d (latCos (t / √(1 − t²))) ≤ s₀`. -/
theorem ac_spec_of {t : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t < 1)
    (hη : η ≤ d * r * (1 + d) / 2 * t ^ 2) :
    ρMc r d (latCos (t / √(1 - t ^ 2))) ≤ s₀ r d η := by
  rw [latCos_div ht0 ht]
  have h1 : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1.le
  have hA : √(1 - t ^ 2) ≤ 1 - t ^ 2 / 2 := sqrt_one_sub_le (by nlinarith)
  have hd2 : d ^ 2 * t ^ 2 ≤ 1 := by
    have : d ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg t]
  have hB : √(r ^ 2 - d ^ 2 * r ^ 2 * (1 - √(1 - t ^ 2) ^ 2)) ≤ r * (1 - d ^ 2 * t ^ 2 / 2) := by
    rw [hsq, Real.sqrt_le_iff]
    refine ⟨by nlinarith, ?_⟩
    nlinarith [sq_nonneg (d ^ 2 * t ^ 2), sq_nonneg r, mul_nonneg (sq_nonneg r)
      (sq_nonneg (d ^ 2 * t ^ 2))]
  unfold ρMc s₀
  have hdr : 0 ≤ d * r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hA hdr]

theorem ac_spec (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hη : 0 ≤ η) (ht : tOf r d η < 1) :
    ρMc r d (latCos (acOf r d η)) ≤ s₀ r d η :=
  ac_spec_of hd.le hd1 hr tOf_nonneg ht (eta_eq hd hr hη).le

lemma acOf_nonneg : 0 ≤ acOf r d η := div_nonneg tOf_nonneg (Real.sqrt_nonneg _)

/-- **Control**: the leading-order radius `a_c = t` is NOT beyond the lens edge. At `d = r = 1`,
`t = 1/2`, `η = c_M t² = 1/4`: `ρMc 1 1 (latCos (1/2)) = 4/√5 > 7/4 = s₀`. -/
theorem leading_order_ac_fails : s₀ 1 1 (1 / 4) < ρMc 1 1 (latCos (1 / 2)) := by
  have h5 : latCos (1 / 2) = 2 / √5 := by
    unfold latCos
    rw [show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 4 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp
  have hs5 : 0 < √5 := by positivity
  have h55 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : (2 / √5) ^ 2 = 4 / 5 := by rw [div_pow, h55]; norm_num
  have hρ : ρMc 1 1 (2 / √5) = 4 / √5 := by
    unfold ρMc
    rw [hc, show (1 : ℝ) ^ 2 - 1 ^ 2 * 1 ^ 2 * (1 - 4 / 5) = (2 / √5) ^ 2 by rw [hc]; norm_num,
      Real.sqrt_sq (by positivity)]
    ring
  rw [h5, hρ]
  unfold s₀
  rw [lt_div_iff₀ hs5]
  nlinarith [h55]

/-! ## (b) the exact room edge -/

/-- **(b)** For `κ ≥ 1`, `0 < d ≤ 1`, `0 < r` and `0 < η ≤ d² r / ((1 + κ)(2 + κ))`, the exact room
edge has `Y_c² = 1/c² − 1 ≥ (1 + κ) t²`, `c = cosC r d η (κ η)`. -/
theorem Yc_sq_ge {κ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hκ : 1 ≤ κ) (hη0 : 0 < η)
    (hη : η ≤ d ^ 2 * r / ((1 + κ) * (2 + κ))) :
    (1 + κ) * tOf r d η ^ 2 ≤ 1 / cosC r d η (κ * η) ^ 2 - 1 := by
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  have hηr := le_r_of_small hd hd1 hr hκ0 hη
  have hs0 := dr_le_s₀ (d := d) hηr
  have hs : 0 < s₀ r d η := lt_of_lt_of_le (by positivity) hs0
  have hsle : s₀ r d η ≤ (1 + d) * r := by unfold s₀; linarith
  have hc2 := half_le_cosC hd hd1 hr hκ0 hη0 hη
  set c := cosC r d η (κ * η) with hcdef
  have h1c := one_sub_cosC hd hr hs (κ * η)
  rw [← hcdef] at h1c
  -- `1 − c ≥ (1 + κ) η / (d (1 + d) r)`
  have hlow : (1 + κ) * η / (d * (1 + d) * r) ≤ 1 - c := by
    rw [h1c, div_le_div_iff₀ (by positivity) (by positivity)]
    have hA : 2 * r ≤ 2 * r + κ * η - η := by nlinarith
    have hB : 2 * d * r * s₀ r d η ≤ 2 * d * r * ((1 + d) * r) :=
      mul_le_mul_of_nonneg_left hsle (by positivity)
    have hP : 0 ≤ (1 + κ) * η := by positivity
    calc (1 + κ) * η * (2 * d * r * s₀ r d η)
        ≤ (1 + κ) * η * (2 * d * r * ((1 + d) * r)) := mul_le_mul_of_nonneg_left hB hP
      _ = (1 + κ) * η * (2 * r) * (d * (1 + d) * r) := by ring
      _ ≤ (1 + κ) * η * (2 * r + κ * η - η) * (d * (1 + d) * r) := by gcongr
      _ = (η + κ * η) * (2 * r + κ * η - η) * (d * (1 + d) * r) := by ring
  have hc1 : c ≤ 1 := by
    have : 0 ≤ (1 + κ) * η / (d * (1 + d) * r) := by positivity
    linarith
  have hcpos : 0 < c := by linarith
  -- `1/c² − 1 ≥ 2 (1 − c)` on `[1/2, 1]`
  have h2 : 2 * (1 - c) ≤ 1 / c ^ 2 - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (by linarith : (0:ℝ) ≤ 1 + 2 * c)]
  rw [tOf_sq hd hr hη0.le]
  have : (1 + κ) * (2 * η / (d * r * (1 + d))) = 2 * ((1 + κ) * η / (d * (1 + d) * r)) := by
    field_simp
  rw [this]
  linarith

/-! ## (c) `√2 a_c < Y_c` -/

/-- **(c)** With `0 < t`, `2 < (1 + κ)(1 − t²)` and `(1 + κ) t² ≤ Y²` (`0 ≤ Y`):
`√2 · t/√(1 − t²) < Y`. -/
theorem sqrt_two_mul_lt_of {κ t Y : ℝ} (ht : 0 < t) (hroom : 2 < (1 + κ) * (1 - t ^ 2))
    (ht1 : t < 1) (hY0 : 0 ≤ Y) (hY : (1 + κ) * t ^ 2 ≤ Y ^ 2) :
    √2 * (t / √(1 - t ^ 2)) < Y := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1.le
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL : 0 ≤ √2 * (t / √(1 - t ^ 2)) := by positivity
  refine (pow_lt_pow_iff_left₀ hL hY0 (two_ne_zero)).1 ?_
  rw [mul_pow, div_pow, hsq, h22]
  have : 2 * (t ^ 2 / (1 - t ^ 2)) < (1 + κ) * t ^ 2 := by
    rw [mul_div_assoc', div_lt_iff₀ h1]
    have ht2 : 0 < t ^ 2 := by positivity
    nlinarith
  linarith

/-! ## The class -/

open MathlibExt.Analysis.Scattering.TensorChartClass3D

/-- The room `L = λ₂ − λ_t − λ_w > 2` (field `lateral_room`). -/
def roomL (K : ChartClass) : ℝ := K.l₂ - K.lt - K.lw

lemma roomL_gt (K : ChartClass) : 2 < roomL K := by unfold roomL; linarith [K.lateral_room]

/-- The new smallness term of 5d's `η₀(K)`: `t² ≤ (L − 2)/(2L)` and `c(κη) ≥ 1/2`, uniformly. -/
def ηLat (K : ChartClass) : ℝ :=
  min (K.dlo * K.rlo * (1 + K.dlo) * (roomL K - 2) / (4 * roomL K))
    (K.dlo ^ 2 * K.rlo / (roomL K * (1 + roomL K)))

theorem ηLat_pos (K : ChartClass) : 0 < ηLat K := by
  have hL := roomL_gt K
  have := K.dlo_pos; have := K.rlo_pos
  unfold ηLat
  apply lt_min
  · apply div_pos _ (by linarith)
    have : 0 < roomL K - 2 := by linarith
    positivity
  · apply div_pos (by positivity)
    have : 0 < roomL K := by linarith
    positivity

/-- **`LateralCover` for every chart of the class at `0 < η ≤ ηLat K`**, at the explicit
`a_c = t/√(1 − t²)` and the exact room edge `Y_c` of slack `(L − 1) η`: one `a ≥ a_c` gives four
half-planes that avoid `M` at `x > 0` and cover `|y| ≥ Y_c`. -/
theorem lateralCover_class (K : ChartClass) {O : E3 ≃ₗᵢ[ℝ] E3} (hd : d ∈ Icc K.dlo K.dhi)
    (hr : r ∈ Icc K.rlo K.rhi) (hη0 : 0 < η) (hη : η ≤ ηLat K) :
    ∃ a, acOf r d η ≤ a ∧
      (∀ σ i, IsSign σ → i ≠ 0 → ∀ w ∈ halfPlane σ i a, 0 < xc r d η w →
        r < ‖Ψ O r d η w‖) ∧
      (∀ w : E3, YcOf r d η (roomL K - 1) ≤ ynorm w →
        ∃ σ i, IsSign σ ∧ i ≠ 0 ∧ w ∈ halfPlane σ i a) := by
  have hL := roomL_gt K
  have hdlo := K.dlo_pos; have hrlo := K.rlo_pos
  have hd0 : 0 < d := hdlo.trans_le hd.1
  have hd1 : d ≤ 1 := hd.2.trans K.dhi_le_one
  have hr0 : 0 < r := hrlo.trans_le hr.1
  set L := roomL K with hLdef
  have hκ : (1 : ℝ) ≤ L - 1 := by linarith
  have hk1 : 1 + (L - 1) = L := by ring
  -- the two smallness terms at this chart
  have hη1 : η ≤ K.dlo * K.rlo * (1 + K.dlo) * (L - 2) / (4 * L) := hη.trans (min_le_left _ _)
  have hη2' : η ≤ K.dlo ^ 2 * K.rlo / (L * (1 + L)) := hη.trans (min_le_right _ _)
  have hcM : K.dlo * K.rlo * (1 + K.dlo) ≤ d * r * (1 + d) := by
    have h1 : K.dlo * K.rlo ≤ d * r := mul_le_mul hd.1 hr.1 hrlo.le hd0.le
    exact mul_le_mul h1 (by linarith [hd.1]) (by linarith) (by positivity)
  have hη2 : η ≤ d ^ 2 * r / ((1 + (L - 1)) * (2 + (L - 1))) := by
    refine hη2'.trans ?_
    rw [hk1, show 2 + (L - 1) = 1 + L by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : K.dlo ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hdlo.le hd.1 2
    exact mul_le_mul this hr.1 hrlo.le (by positivity)
  -- `t² ≤ (L − 2)/(2L)`
  have ht2 : tOf r d η ^ 2 ≤ (L - 2) / (2 * L) := by
    rw [tOf_sq hd0 hr0 hη0.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have : η * (4 * L) ≤ K.dlo * K.rlo * (1 + K.dlo) * (L - 2) := by
      rwa [le_div_iff₀ (by positivity)] at hη1
    have hL2 : 0 ≤ L - 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcM hL2]
  have ht0 : 0 < tOf r d η := Real.sqrt_pos.2 (by positivity)
  have ht1 : tOf r d η < 1 := by
    have : (L - 2) / (2 * L) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [tOf_nonneg (r := r) (d := d) (η := η)]
  have hroom : 2 < (1 + (L - 1)) * (1 - tOf r d η ^ 2) := by
    rw [hk1]
    have : L * (1 - (L - 2) / (2 * L)) = (L + 2) / 2 := by field_simp; ring
    nlinarith
  -- LateralCover's hypotheses
  have hηr : η ≤ r := le_r_of_small hd0 hd1 hr0 (by linarith) hη2
  have hηlt : η < r := by
    refine lt_of_le_of_lt hη2 ?_
    rw [hk1, show 2 + (L - 1) = 1 + L by ring, div_lt_iff₀ (by positivity)]
    have h1 : d ^ 2 ≤ 1 := by nlinarith
    have h2 : 1 < L * (1 + L) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hr0.le, mul_lt_mul_of_pos_left h2 hr0]
  have hs : 0 < s₀ r d η := by unfold s₀; nlinarith
  have hdr : d * r < s₀ r d η := by unfold s₀; linarith
  have hYsq := Yc_sq_ge hd0 hd1 hr0 hκ hη0 hη2
  have hYc : √2 * acOf r d η < YcOf r d η (L - 1) := by
    unfold acOf
    refine sqrt_two_mul_lt_of ht0 hroom ht1 (Real.sqrt_nonneg _) ?_
    unfold YcOf
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (tOf r d η)])]
    exact hYsq
  exact LateralCover (O := O) hd0.le hd1 hr0 hs hdr acOf_nonneg (ac_spec hd0 hd1 hr0 hη0.le ht1) hYc

/-- **Mem form**: every member chart of `K`. -/
theorem lateralCover_mem (K : ChartClass) {O : E3 ≃ₗᵢ[ℝ] E3} {G : Form3D} {Ucol : Set E3}
    {xt : E3 → ℝ} (hm : K.Mem O r d G Ucol xt) (hη0 : 0 < η) (hη : η ≤ ηLat K) :
    ∃ a, acOf r d η ≤ a ∧
      (∀ σ i, IsSign σ → i ≠ 0 → ∀ w ∈ halfPlane σ i a, 0 < xc r d η w →
        r < ‖Ψ O r d η w‖) ∧
      (∀ w : E3, YcOf r d η (roomL K - 1) ≤ ynorm w →
        ∃ σ i, IsSign σ ∧ i ≠ 0 ∧ w ∈ halfPlane σ i a) :=
  lateralCover_class K hm.d_mem hm.rr_mem hη0 hη

end MathlibExt.Analysis.Scattering.LateralCoverClass3D
