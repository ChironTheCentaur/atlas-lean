/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

/-!
# The small-`η` chart family (tensor rigidity, rung M1)

Done: the cosine `c(η₂)` of `region_subset_box` in closed form, its lower bound and the
`y`-extent `Y² ≤ C_Y η` for `η₂ = k₂ η`, `hbig` for the whole family with `ℓ² ≤ Λ η`, the region
inside `{x < δ₀}`, the class bundle `ChartClassBounds`, an `η`-uniform `Γ_B` from one reference
chart (`Γs_le_uniform`), the lateral sectors (`LateralSectorCollar`), the two controls and an
explicit witness at `η = 1/1000`.
Not done here: the existence of the reference bound `C_ref` (a compactness statement on
`refSet`, taken as a hypothesis of `Γs_le_uniform`), and `H_az` (not consumed by any lemma on the
box route).

The family is `η → 0` with `η₂ = k₂ η` (the lens), chart slack `η₂' = k₂' η`, `t = k_t η`, box
`η + t < x ≤ (1 + k₂) η`, `|y| ≤ Y` with `Y² ≤ C_Y η` and margin `ℓ² ≤ Λ η` (parabolic scaling,
`x ~ η`, `y ~ √η`). Every threshold is explicit in `r, d, k₂, k₂', Λ`.

## Main results

* `one_sub_cosC`: `1 - c(η₂) = (η + η₂)(2r + η₂ - η) / (2 d r s₀)`, exactly.
* `half_le_cosC`: `c(k₂ η) ≥ 1/2` for `η ≤ d² r / ((1 + k₂)(2 + k₂))`; so `c > 0`.
* `ySq_le`: the `y`-extent of `region_subset_box` obeys `1/c² - 1 ≤ C_Y η`,
  `C_Y = 4 (1 + k₂)(2 + k₂) / (d² r)`.
* `X₀_family`, `hbig_family`: if `ℓ² ≤ Λ η`, `Y² ≤ C_Y η`, `C_u η ≤ 1` (`C_u = 2(C_Y + Λ)`) and
  `k₂' > 1 + 2k₂ + (3/2) d r C_u`, then `(1 + k₂) η < X₀`, so the big box lies in the chart region
  of
  slack `k₂' η`. The ratio `k₂'/k₂` does not depend on `η`: the hbig condition is homogeneous.
* `region_subset_lt`: the region of slack `η₂'` lies in `{x < δ₀}` once `η + η₂' ≤ δ₀`.
* Controls: `cosC_nonpos_of_large` (`k₂` too large gives `c ≤ 0`, so `region_subset_box` cannot be
  applied) and `not_hbig_fixed_margin` (a margin `ℓ` independent of `η` breaks `hbig` at small `η`).
* `ChartClassBounds r d k₂ k₂' Λ η₀`: the class conditions; `.cos_pos`, `.ySq`, `.hbig`,
  `.region_lt` give `c ≥ 1/2`, `Y² ≤ C_Y η`, `hbig` and `{x < δ₀}` for every `0 < η ≤ η₀`.
* `chr_shiftW`, `Γs_le_uniform`: translating `w₀` by `log(s₀(η)/s₀(η'))` carries the chart of `η'`
  to that of `η`; so `|Γs| ≤ 2X + ((1+d)r + X) C_ref` on every chart of the family, `C_ref` a bound
  for the reference chart `η = 0` on `refSet` (independent of `η`).
* `LateralSectorCollar` (`= lateralSectorCollarGeom`): the collar on an angular sector
  `σᵢ yᵢ > a` beyond `M`'s edge, flow directions `σ ⊙ flatDir` (outward); the half-plane is
  flow-invariant (`flowMap_mem_halfPlane`), so no ratio condition on `a` is needed.
* Witness `η = 1/1000`: `witness_classBounds`, `witness_family_hbig`, `witnessFamilyGeom`,
  `witnessFamilyGeom_volume_pos`, `witnessFamily_vanish`.

No mathematical novelty is claimed. The chart family is that of P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016));
this file is a formalization of the elementary scaling.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory

namespace MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Vec3C)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
open MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D
open MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-! ## The cosine of `region_subset_box` -/

/-- The cosine `c(η₂) = (d² r² + s₀² - (r + η₂)²) / (2 d r s₀)` of `region_subset_box`: the region
of slack `η₂` lies in `|y|² ≤ 1/c² - 1`. -/
def cosC (r d η η₂ : ℝ) : ℝ :=
  (d ^ 2 * r ^ 2 + s₀ r d η ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η)

/-- **Closed form**: `1 - c(η₂) = (η + η₂)(2 r + η₂ - η) / (2 d r s₀)`. -/
theorem one_sub_cosC (hd : 0 < d) (hr : 0 < r) (hs : 0 < s₀ r d η) (η₂ : ℝ) :
    1 - cosC r d η η₂ = (η + η₂) * (2 * r + η₂ - η) / (2 * d * r * s₀ r d η) := by
  have h : 2 * d * r * s₀ r d η ≠ 0 := by positivity
  unfold cosC
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  simp only [s₀]
  ring

/-- `s₀ ≥ d r` for `η ≤ r`. -/
lemma dr_le_s₀ (hη : η ≤ r) : d * r ≤ s₀ r d η := by simp only [s₀]; linarith

/-- The family's smallness: `η ≤ d² r / ((1 + k₂)(2 + k₂))` gives `η ≤ r` (for `d ≤ 1`). -/
lemma le_r_of_small {k₂ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hk : 0 ≤ k₂)
    (hη : η ≤ d ^ 2 * r / ((1 + k₂) * (2 + k₂))) : η ≤ r := by
  have hp : 0 < (1 + k₂) * (2 + k₂) := by positivity
  have h1 : d ^ 2 * r / ((1 + k₂) * (2 + k₂)) ≤ r := by
    rw [div_le_iff₀ hp]
    have h1 : d ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 : ℝ) ≤ (1 + k₂) * (2 + k₂) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hr.le, mul_le_mul_of_nonneg_right h2 hr.le]
  linarith

/-- **`c(k₂ η) ≥ 1/2`** for `0 < η ≤ d² r / ((1 + k₂)(2 + k₂))`, with the explicit bound
`1 - c ≤ (1 + k₂)(2 + k₂) η / (2 d² r)`. -/
theorem one_sub_cosC_le {k₂ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hk : 0 ≤ k₂)
    (hη0 : 0 < η) (hη : η ≤ d ^ 2 * r / ((1 + k₂) * (2 + k₂))) :
    1 - cosC r d η (k₂ * η) ≤ (1 + k₂) * (2 + k₂) * η / (2 * d ^ 2 * r) := by
  have hηr := le_r_of_small hd hd1 hr hk hη
  have hs0 := dr_le_s₀ (d := d) hηr
  have hs : 0 < s₀ r d η := lt_of_lt_of_le (by positivity) hs0
  rw [one_sub_cosC hd hr hs, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 2 * r + k₂ * η - η ≤ (2 + k₂) * r := by nlinarith
  have h3 : 0 ≤ 2 * r + k₂ * η - η := by nlinarith
  have hA : (η + k₂ * η) * (2 * r + k₂ * η - η) ≤ (1 + k₂) * η * ((2 + k₂) * r) := by
    have : η + k₂ * η = (1 + k₂) * η := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hB : 2 * d ^ 2 * r * (d * r) ≤ 2 * d ^ 2 * r * s₀ r d η :=
    mul_le_mul_of_nonneg_left hs0 (by positivity)
  calc (η + k₂ * η) * (2 * r + k₂ * η - η) * (2 * d ^ 2 * r)
      ≤ (1 + k₂) * η * ((2 + k₂) * r) * (2 * d ^ 2 * r) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ = (1 + k₂) * (2 + k₂) * η * (2 * d * r * (d * r)) := by ring
    _ ≤ (1 + k₂) * (2 + k₂) * η * (2 * d * r * s₀ r d η) := by
        gcongr

theorem half_le_cosC {k₂ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hk : 0 ≤ k₂)
    (hη0 : 0 < η) (hη : η ≤ d ^ 2 * r / ((1 + k₂) * (2 + k₂))) :
    1 / 2 ≤ cosC r d η (k₂ * η) := by
  have h := one_sub_cosC_le hd hd1 hr hk hη0 hη
  have hp : 0 < (1 + k₂) * (2 + k₂) := by positivity
  have h2 : (1 + k₂) * (2 + k₂) * η / (2 * d ^ 2 * r) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ hp] at hη
    nlinarith
  linarith

/-- The constant of the `y`-extent: `C_Y = 4 (1 + k₂)(2 + k₂) / (d² r)`. -/
def CY (r d k₂ : ℝ) : ℝ := 4 * (1 + k₂) * (2 + k₂) / (d ^ 2 * r)

/-- **`Y² ~ η`**: the `y`-extent `1/c² - 1` of `region_subset_box` is at most `C_Y η`. -/
theorem ySq_le {k₂ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hk : 0 ≤ k₂)
    (hη0 : 0 < η) (hη : η ≤ d ^ 2 * r / ((1 + k₂) * (2 + k₂))) :
    1 / cosC r d η (k₂ * η) ^ 2 - 1 ≤ CY r d k₂ * η := by
  set c := cosC r d η (k₂ * η)
  have hc := half_le_cosC hd hd1 hr hk hη0 hη
  have h1 := one_sub_cosC_le hd hd1 hr hk hη0 hη
  have hc0 : 0 < c := by linarith
  have hc1 : c ≤ 1 := by
    have hηr := le_r_of_small hd hd1 hr hk hη
    have hs : 0 < s₀ r d η := lt_of_lt_of_le (by positivity) (dr_le_s₀ (d := d) hηr)
    have := one_sub_cosC hd hr hs (k₂ * η)
    have hnum : 0 ≤ (η + k₂ * η) * (2 * r + k₂ * η - η) := by
      have : 0 ≤ 2 * r + k₂ * η - η := by nlinarith
      positivity
    have : 0 ≤ 1 - c := by rw [this]; positivity
    linarith
  have key : 1 / c ^ 2 - 1 ≤ 8 * (1 - c) := by
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    have ha : 0 ≤ 1 - c := by linarith
    have hb : 0 ≤ 8 * c ^ 2 - c - 1 := by nlinarith
    nlinarith [mul_nonneg ha hb]
  have hCY : 8 * ((1 + k₂) * (2 + k₂) * η / (2 * d ^ 2 * r)) = CY r d k₂ * η := by
    unfold CY; field_simp; ring
  linarith

/-! ## `hbig` along the family -/

lemma marg_le_self {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 2) : marg ℓ ≤ ℓ := by
  unfold marg
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `K ≥ d r (1 - u/2)` with `u = (Y + marg ℓ)²`. -/
lemma Kc_ge {ℓ Y : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) :
    d * r * (1 - (Y + marg ℓ) ^ 2 / 2) ≤ Kc r d ℓ Y := by
  set u := (Y + marg ℓ) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hq : √(1 + u) ≤ 1 + u / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hq0 : 0 < √(1 + u) := Real.sqrt_pos.2 (by positivity)
  unfold Kc
  rw [le_div_iff₀ hq0]
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  by_cases h : 1 - u / 2 ≤ 0
  · have h1 : d * r * (1 - u / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdr h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 hq0.le]
  · have h' : 0 < 1 - u / 2 := lt_of_not_ge h
    calc d * r * (1 - u / 2) * √(1 + u) ≤ d * r * (1 - u / 2) * (1 + u / 2) := by gcongr
      _ ≤ d * r := by nlinarith [mul_nonneg hdr (sq_nonneg u)]

lemma Kc_le {ℓ Y : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) : Kc r d ℓ Y ≤ d * r := by
  unfold Kc
  have h1 : 1 ≤ √(1 + (Y + marg ℓ) ^ 2) :=
    Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (Y + marg ℓ)])
  exact div_le_self (mul_nonneg hd hr) h1

lemma Kc_sq_ge {ℓ Y : ℝ} :
    d ^ 2 * r ^ 2 * (1 - (Y + marg ℓ) ^ 2) ≤ Kc r d ℓ Y ^ 2 := by
  have hu : 0 ≤ (Y + marg ℓ) ^ 2 := sq_nonneg _
  unfold Kc
  rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity), mul_pow]
  have : 0 ≤ d ^ 2 * r ^ 2 := by positivity
  nlinarith [mul_nonneg this (sq_nonneg ((Y + marg ℓ) ^ 2))]

/-- `S ≥ r + η₂' - d r u` for `u ≤ 1`, `d ≤ 1`. -/
lemma Sc_ge {η₂' ℓ Y : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 ≤ r) (hη₂' : 0 ≤ η₂') :
    r + η₂' - d * r * (Y + marg ℓ) ^ 2 ≤ Sc r d η₂' ℓ Y := by
  set u := (Y + marg ℓ) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hK := Kc_sq_ge (r := r) (d := d) (ℓ := ℓ) (Y := Y)
  set q := r + η₂' - d * r * u
  by_cases hq : q ≤ 0
  · exact hq.trans (Real.sqrt_nonneg _)
  replace hq : 0 < q := lt_of_not_ge hq
  unfold Sc
  apply Real.le_sqrt_of_sq_le
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have hdrr : d * r ≤ r := by nlinarith
  -- q² ≤ (r + η₂')² - d² r² u ≤ K² - d² r² + (r + η₂')²
  have h1 : q ^ 2 ≤ (r + η₂') ^ 2 - d ^ 2 * r ^ 2 * u := by
    have : d * r * u * (d * r * (u + 1)) ≤ d * r * u * (2 * (r + η₂')) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    simp only [q]; nlinarith
  nlinarith

/-- `C_u = 2 (C_Y + Λ)`: the bound `u = (Y + marg ℓ)² ≤ C_u η`. -/
def Cu (CYv Λ : ℝ) : ℝ := 2 * (CYv + Λ)

lemma u_le {ℓ Y CYv Λ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 2)
    (hYs : Y ^ 2 ≤ CYv * η) (hℓs : ℓ ^ 2 ≤ Λ * η) : (Y + marg ℓ) ^ 2 ≤ Cu CYv Λ * η := by
  have hm := marg_le_self hℓ0 hℓ
  have hm0 := marg_nonneg hℓ0 hℓ
  have : marg ℓ ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hm0 hm 2
  unfold Cu
  nlinarith [sq_nonneg (Y - marg ℓ)]

/-- **The admissible top along the family**: `(1 + k₂) η < X₀` with slack `η₂' = k₂' η`, as soon
as `k₂' > 1 + 2 k₂ + (3/2) d r C_u` and `C_u η ≤ 1`. -/
theorem X₀_family {k₂ k₂' ℓ Y CYv Λ : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r) (hk : 0 ≤ k₂)
    (hη0 : 0 < η) (hk' : 0 ≤ k₂') (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 2)
    (hYs : Y ^ 2 ≤ CYv * η) (hℓs : ℓ ^ 2 ≤ Λ * η) (hCu : Cu CYv Λ * η ≤ 1)
    (hgap : 1 + 2 * k₂ + 3 / 2 * (d * r) * Cu CYv Λ < k₂') :
    (1 + k₂) * η < X₀ r d η (k₂' * η) ℓ Y := by
  have hu := u_le hℓ0 hℓ hYs hℓs
  set u := (Y + marg ℓ) ^ 2
  have hu1 : u ≤ 1 := hu.trans hCu
  have hK := Kc_ge (ℓ := ℓ) (Y := Y) hd hr.le
  have hS := Sc_ge (η₂' := k₂' * η) (ℓ := ℓ) (Y := Y) hd hd1 hr.le (by positivity)
  have hdr : 0 ≤ d * r := mul_nonneg hd hr.le
  have hsum : η * (1 + k₂' - 3 / 2 * (d * r) * Cu CYv Λ) ≤
      Kc r d ℓ Y + Sc r d (k₂' * η) ℓ Y - s₀ r d η := by
    have : d * r * u ≤ d * r * (Cu CYv Λ * η) := mul_le_mul_of_nonneg_left hu hdr
    simp only [s₀]; nlinarith
  have hpos : 0 ≤ 1 + k₂' - 3 / 2 * (d * r) * Cu CYv Λ := by linarith
  unfold X₀
  have h1 : 1 / 2 * (η * (1 + k₂' - 3 / 2 * (d * r) * Cu CYv Λ)) ≤
      (1 - ℓ) * (Kc r d ℓ Y + Sc r d (k₂' * η) ℓ Y - s₀ r d η) := by
    have h0 : 0 ≤ η * (1 + k₂' - 3 / 2 * (d * r) * Cu CYv Λ) := by positivity
    calc 1 / 2 * (η * (1 + k₂' - 3 / 2 * (d * r) * Cu CYv Λ))
        ≤ (1 - ℓ) * (η * (1 + k₂' - 3 / 2 * (d * r) * Cu CYv Λ)) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  nlinarith

/-- **`hbig` along the family** (`ChartClassBounds`' hbig): the big box of
`η + t < x ≤ (1 + k₂) η`, `|y| ≤ Y`, margin `ℓ`, lies in the chart region of slack `k₂' η`. -/
theorem hbig_family {k₂ k₂' ℓ Y CYv Λ t : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r)
    (hk : 0 ≤ k₂) (hη0 : 0 < η) (hηr : η < r) (hk' : 0 ≤ k₂') (ht : 0 ≤ t) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 1 / 2)
    (hYs : Y ^ 2 ≤ CYv * η) (hℓs : ℓ ^ 2 ≤ Λ * η) (hCu : Cu CYv Λ * η ≤ 1)
    (hgap : 1 + 2 * k₂ + 3 / 2 * (d * r) * Cu CYv Λ < k₂') :
    ∀ w ∈ bigBox r d η ℓ (η + t) ((1 + k₂) * η) Y, ‖Ψ O r d η w‖ < r + k₂' * η := by
  have hs : 0 < s₀ r d η := by simp only [s₀]; nlinarith
  refine hbig_of_lt_X₀ hs hd hr.le (by positivity) (by linarith) (by linarith) ?_ ?_
    (X₀_family hd hd1 hr hk hη0 hk' hℓ0 hℓ hYs hℓs hCu hgap)
  · have : d ^ 2 * r ^ 2 ≤ (r + k₂' * η) ^ 2 := by
      have : d * r ≤ r + k₂' * η := by nlinarith
      nlinarith [mul_nonneg hd hr.le]
    nlinarith [sq_nonneg (Kc r d ℓ Y)]
  · have hK := Kc_le (ℓ := ℓ) (Y := Y) hd hr.le
    have := Real.sqrt_nonneg (Kc r d ℓ Y ^ 2 - d ^ 2 * r ^ 2 + (r + k₂' * η) ^ 2)
    simp only [Sc, s₀]
    linarith

/-! ## The region lies in `{x < δ₀}` -/

/-- **(★sol′)'s region condition**: the chart region of slack `η₂'` lies in `{x < δ₀}` as soon
as `η + η₂' ≤ δ₀` (its top is `x = η + η₂'`). -/
theorem region_subset_lt {η₂' δ₀ : ℝ} (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hδ : η + η₂' ≤ δ₀) : region O r d η η₂' ⊆ {w | xc r d η w < δ₀} := by
  intro w hw
  have h := xc_le_of_mem_region (O := O) hs hd hr hw
  have : r + η₂' + d * r - s₀ r d η = η + η₂' := by simp only [s₀]; ring
  change xc r d η w < δ₀
  linarith

/-! ## `Γ_B` uniform in `η`: every chart of the family is a translate of one reference chart -/

section GammaB

variable {G : Form3D}

/-- The shift in `w₀` that carries the chart of `η` to the chart of `η'`. -/
def shiftW (r d η η' : ℝ) (w : E3) : E3 := w + Real.log (s₀ r d η / s₀ r d η') • e 0

lemma shiftW_apply_one (r d η η' : ℝ) (w : E3) : shiftW r d η η' w 1 = w 1 := by
  simp [shiftW, e_apply]

lemma shiftW_apply_two (r d η η' : ℝ) (w : E3) : shiftW r d η η' w 2 = w 2 := by
  simp [shiftW, e_apply]

lemma shiftW_apply_zero (r d η η' : ℝ) (w : E3) :
    shiftW r d η η' w 0 = w 0 + Real.log (s₀ r d η / s₀ r d η') := by
  simp [shiftW, e_apply]

/-- `ρ` is carried over: `ρ_{η'}(w + τ e₀) = ρ_η(w)`. -/
lemma ρc_shiftW {η' : ℝ} (hs : 0 < s₀ r d η) (hs' : 0 < s₀ r d η') (w : E3) :
    ρc r d η' (shiftW r d η η' w) = ρc r d η w := by
  simp only [ρc, shiftW_apply_zero, Real.exp_add, Real.exp_log (div_pos hs hs')]
  field_simp

lemma uhat_shiftW (r d η η' : ℝ) (w : E3) : uhat (shiftW r d η η' w) = uhat w := by
  ext i
  simp only [uhat_apply, shiftW_apply_one, shiftW_apply_two, lift]

/-- **The charts are translates**: `Ψ_{η'}(w + τ e₀) = Ψ_η(w)`, `τ = log (s₀(η)/s₀(η'))`. -/
theorem Ψ_shiftW {η' : ℝ} (hs : 0 < s₀ r d η) (hs' : 0 < s₀ r d η') :
    (fun w => Ψ O r d η' (shiftW r d η η' w)) = Ψ O r d η := by
  funext w
  simp only [Ψ, ρc_shiftW hs hs', uhat_shiftW]

lemma pullMetric_shiftW {η' : ℝ} (hs : 0 < s₀ r d η) (hs' : 0 < s₀ r d η') :
    (fun w => pullMetric O r d η' G (shiftW r d η η' w)) = pullMetric O r d η G := by
  have hfd : ∀ w, fderiv ℝ (Ψ O r d η) w = fderiv ℝ (Ψ O r d η') (shiftW r d η η' w) := by
    intro w
    rw [← Ψ_shiftW (O := O) hs hs']
    simp only [shiftW]
    exact fderiv_comp_add_right _
  funext w
  have hΨ : Ψ O r d η' (shiftW r d η η' w) = Ψ O r d η w := congrFun (Ψ_shiftW hs hs') w
  ext a b
  simp only [pullMetric_apply, hfd w, hΨ]

/-- **`chr` is carried over** by the translation. -/
theorem chr_shiftW {η' : ℝ} (hs : 0 < s₀ r d η) (hs' : 0 < s₀ r d η') (w : E3) (m i j : Fin 3) :
    chr (pullMetric O r d η G) w m i j = chr (pullMetric O r d η' G) (shiftW r d η η' w) m i j := by
  have hg := pullMetric_shiftW (O := O) (G := G) hs hs'
  have hgm : gmat (pullMetric O r d η G) w = gmat (pullMetric O r d η' G) (shiftW r d η η' w) := by
    rw [← hg]; rfl
  have hdg : ∀ k a b, dg (pullMetric O r d η G) w k a b =
      dg (pullMetric O r d η' G) (shiftW r d η η' w) k a b := by
    intro k a b
    simp only [dg]
    rw [← hg]
    simp only [shiftW]
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := pullMetric O r d η' G) (x := w)
      (Real.log (s₀ r d η / s₀ r d η') • e 0)
    rw [this]
  simp only [chr, chrL, hgm, hdg]

set_option linter.flexible false in
/-- Every frame coefficient `a_i a_j / a_k` is at most `ρ` on `x ≥ 0`. -/
lemma abs_coef_le (hs : 0 < s₀ r d η) {w : E3} (hx : 0 ≤ xc r d η w) (k i j : Fin 3) :
    |coef r d η w k i j| ≤ ρc r d η w := by
  have hρ := ρc_pos hs w
  have hxρ : xc r d η w ≤ ρc r d η w := by rw [ρc_eq]; linarith
  have h1 : xc r d η w ^ 2 / ρc r d η w ≤ xc r d η w := by
    rw [div_le_iff₀ hρ]; nlinarith
  have h2 : xc r d η w ^ 3 / ρc r d η w ^ 2 ≤ xc r d η w := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ ρc r d η w ^ 2 - xc r d η w ^ 2 := by nlinarith
    nlinarith [mul_nonneg hx this]
  have h1' : 0 ≤ xc r d η w ^ 2 / ρc r d η w := by positivity
  have h2' : 0 ≤ xc r d η w ^ 3 / ρc r d η w ^ 2 := by positivity
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [coef] <;> first
      | (rw [abs_of_nonneg h1']; linarith)
      | (rw [abs_of_nonneg h2']; linarith)
      | (rw [abs_of_nonneg hx]; linarith)
      | (rw [abs_of_pos hρ])

lemma abs_diagCoef_le (hs : 0 < s₀ r d η) {w : E3} (hx : 0 ≤ xc r d η w) (i j : Fin 3) :
    |diagCoef r d η w i j| ≤ 2 * xc r d η w := by
  have hρ := ρc_pos hs w
  have hxρ : xc r d η w ≤ ρc r d η w := by rw [ρc_eq]; linarith
  have h1 : xc r d η w ^ 2 / ρc r d η w ≤ xc r d η w := by
    rw [div_le_iff₀ hρ]; nlinarith
  have h1' : 0 ≤ xc r d η w ^ 2 / ρc r d η w := by positivity
  unfold diagCoef
  split_ifs
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg hx]; linarith
  · simp; linarith

/-- **The frame connection is `2x + ρ·C`**: if `|Γ^k_{ij}| ≤ C` (the coordinate Christoffel symbols
of `Ψ^* G`), then `|Γs k i j| ≤ 2 x + ρ C`. -/
theorem abs_Γs_le (hs : 0 < s₀ r d η) {w : E3} (hx : 0 ≤ xc r d η w) {C : ℝ}
    (hC : ∀ k i j, |chr (pullMetric O r d η G) w k i j| ≤ C) (k i j : Fin 3) :
    |(Γp r d η (pullMetric O r d η G) w k i j + Γp r d η (pullMetric O r d η G) w k j i) / 2| ≤
      2 * xc r d η w + ρc r d η w * C := by
  have hρ := ρc_pos hs w
  have hone : ∀ a b,
      |Γp r d η (pullMetric O r d η G) w k a b| ≤ 2 * xc r d η w + ρc r d η w * C := by
    intro a b
    unfold Γp
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs
      · exact abs_diagCoef_le hs hx a b
      · simp; linarith
    · rw [abs_mul]
      exact mul_le_mul (abs_coef_le hs hx k a b) (hC k a b) (abs_nonneg _) hρ.le
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  linarith [(abs_add_le _ _).trans (add_le_add (hone i j) (hone j i))]

/-- The reference set: the reference chart `η' = 0` (`s₀ = (1 + d) r`) at `-η₀ ≤ x ≤ X`,
`|y| ≤ Y_max`. It does not depend on `η`. -/
def refSet (r d η₀ X Ymax : ℝ) : Set E3 :=
  {w | -η₀ ≤ xc r d 0 w ∧ xc r d 0 w ≤ X ∧ ynorm w ≤ Ymax}

/-- **`Γ_B` uniform in `η`** (`ChartClassBounds`' `Γ_B`): one bound `C_ref` on the coordinate
Christoffel symbols of the REFERENCE chart over `refSet` gives, for every `η ∈ [0, η₀]` and every
`w` with `0 ≤ x ≤ X`, `|y| ≤ Y_max`, the frame bound `|Γs| ≤ 2X + ((1 + d) r + X) C_ref`. -/
theorem Γs_le_uniform {η₀ X Ymax Cref : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hη0 : 0 ≤ η)
    (hηη : η ≤ η₀) (hs : 0 < s₀ r d η) (hCref : 0 ≤ Cref)
    (href : ∀ w ∈ refSet r d η₀ X Ymax, ∀ k i j, |chr (pullMetric O r d 0 G) w k i j| ≤ Cref)
    {w : E3} (hx : 0 ≤ xc r d η w) (hxX : xc r d η w ≤ X) (hy : ynorm w ≤ Ymax) (k i j : Fin 3) :
    |(Γp r d η (pullMetric O r d η G) w k i j + Γp r d η (pullMetric O r d η G) w k j i) / 2| ≤
      2 * X + ((1 + d) * r + X) * Cref := by
  have hs0 : 0 < s₀ r d 0 := by simp only [s₀]; nlinarith
  have hmem : shiftW r d η 0 w ∈ refSet r d η₀ X Ymax := by
    have hρ := ρc_shiftW (r := r) (d := d) hs hs0 w
    have hxs : xc r d 0 (shiftW r d η 0 w) = xc r d η w - η := by
      have h1 := ρc_eq (r := r) (d := d) (η := (0 : ℝ)) (shiftW r d η 0 w)
      have h2 := ρc_eq (r := r) (d := d) (η := η) w
      rw [hρ] at h1
      simp only [s₀] at h1 h2
      linarith
    refine ⟨by rw [hxs]; linarith, by rw [hxs]; linarith, ?_⟩
    simpa [ynorm, shiftW_apply_one, shiftW_apply_two] using hy
  have hC : ∀ k i j, |chr (pullMetric O r d η G) w k i j| ≤ Cref := fun k i j => by
    rw [chr_shiftW (O := O) (G := G) hs hs0]
    exact href _ hmem k i j
  refine (abs_Γs_le hs hx hC k i j).trans ?_
  have hρ : ρc r d η w ≤ (1 + d) * r + X := by rw [ρc_eq]; simp only [s₀]; linarith
  nlinarith [ρc_pos hs w]

end GammaB

/-! ## The lateral sectors beyond `M`'s edge (`LateralSectorCollar`) -/

section Lateral

open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/-- A sign pattern: `σ₀ = 1`, `σ₁, σ₂ ∈ {±1}`. -/
def IsSign (σ : Fin 3 → ℝ) : Prop := σ 0 = 1 ∧ (σ 1 = 1 ∨ σ 1 = -1) ∧ (σ 2 = 1 ∨ σ 2 = -1)

lemma IsSign.sq {σ : Fin 3 → ℝ} (hσ : IsSign σ) (j : Fin 3) : σ j ^ 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := hσ
  fin_cases j
  · simp [h0]
  · rcases h1 with h | h <;> simp [h]
  · rcases h2 with h | h <;> simp [h]

lemma IsSign.abs {σ : Fin 3 → ℝ} (hσ : IsSign σ) (j : Fin 3) : |σ j| = 1 := by
  have := hσ.sq j
  rcases sq_eq_one_iff.1 this with h | h <;> simp [h]

/-- **Outward directions**: `flatDir` with the `y`-components multiplied by `σ`. For `σ_i y_i > a`
(a half-plane beyond `M`'s edge) every flow line moves `σ_i y_i` up. -/
def sgnDir (σ : Fin 3 → ℝ) (k j : Fin 3) : ℝ := σ j * flatDir k j

lemma sgnDir_zero {σ : Fin 3 → ℝ} (hσ : IsSign σ) (k : Fin 3) : sgnDir σ k 0 = 1 := by
  simp [sgnDir, hσ.1, flatDir_zero]

lemma sgnDir_sq {σ : Fin 3 → ℝ} (hσ : IsSign σ) (k : Fin 3) :
    sgnDir σ k 1 ^ 2 + sgnDir σ k 2 ^ 2 ≤ 1 / 4 := by
  simp only [sgnDir, mul_pow, hσ.sq, one_mul]
  exact flatDir_sq k

lemma flatDir_nonneg (k j : Fin 3) : 0 ≤ flatDir k j := by
  fin_cases k <;> fin_cases j <;> norm_num [flatDir]

lemma sgnDir_le {σ : Fin 3 → ℝ} (hσ : IsSign σ) (k j : Fin 3) : |sgnDir σ k j| ≤ 1 := by
  rw [sgnDir, abs_mul, hσ.abs, one_mul, abs_of_nonneg (flatDir_nonneg k j)]
  fin_cases k <;> fin_cases j <;> norm_num [flatDir]

/-- The selection inequality for the signed directions, from `flat_select` (`C_lin = 17`). -/
theorem sgn_select {σ : Fin 3 → ℝ} (hσ : IsSign σ) (w : Vec3C) :
    ‖w‖ₑ ^ 2 ≤ 17 * ∑ k, ‖∑ j, (sgnDir σ k j : ℂ) * w j‖ₑ ^ 2 := by
  set w' : Vec3C := !₂[(σ 0 : ℂ) * w 0, (σ 1 : ℂ) * w 1, (σ 2 : ℂ) * w 2]
  have hsum : ∀ k, ∑ j, (sgnDir σ k j : ℂ) * w j = ∑ j, (flatDir k j : ℂ) * w' j := by
    intro k
    simp only [Fin.sum_univ_three, sgnDir, w', Complex.ofReal_mul]
    simp
    ring
  have hn : ‖w'‖ = ‖w‖ := by
    have h : ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [w']
      simp [hσ.abs]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have he : ‖w'‖ₑ = ‖w‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, hn]
  simp only [hsum]
  rw [← he]
  exact flat_select w'

/-- The half-plane `σ_i y_i > a` beyond `M`'s edge (`i = 1, 2`). -/
def halfPlane (σ : Fin 3 → ℝ) (i : Fin 3) (a : ℝ) : Set E3 := {w | a < σ i * w i}

lemma measurableSet_halfPlane (σ : Fin 3 → ℝ) (i : Fin 3) (a : ℝ) :
    MeasurableSet (halfPlane σ i a) :=
  (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ i))).measurableSet

/-- **The half-plane is flow-invariant**: along every signed flow, `σ_i y_i` does not decrease. -/
theorem flowMap_mem_halfPlane (hs : 0 < s₀ r d η) {ℓ ξ₁ ξ₂ Y : ℝ} (hξ₁ : 0 ≤ ξ₁) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 2) {σ : Fin 3 → ℝ} (hσ : IsSign σ) {i : Fin 3} (hi : i ≠ 0) {a : ℝ} (k : Fin 3)
    {p : E3} (hp : p ∈ box r d η ξ₁ ξ₂ Y) (hpH : p ∈ halfPlane σ i a) {s : ℝ}
    (hsL : s ∈ Icc (0 : ℝ) (ℓ / ξ₂)) :
    flowMap r d η (sgnDir σ k) s p ∈ halfPlane σ i a := by
  obtain ⟨-, hu1, hu2, -⟩ := flow_bounds hs hξ₁ hℓ0 hℓ (sgnDir_sq hσ k) hp hsL
  have hu0 : 0 < uf r d η s (p 0) := by linarith
  have hlog : Real.log (uf r d η s (p 0)) ≤ 0 := Real.log_nonpos hu0.le hu2
  have hf := flatDir_nonneg k i
  have hσ2 := hσ.sq i
  have key : ∀ q, q = p i - sgnDir σ k i * Real.log (uf r d η s (p 0)) →
      a < σ i * q := by
    intro q hq
    rw [hq, sgnDir]
    have : σ i * (p i - σ i * flatDir k i * Real.log (uf r d η s (p 0))) =
        σ i * p i - σ i ^ 2 * flatDir k i * Real.log (uf r d η s (p 0)) := by ring
    rw [this, hσ2, one_mul]
    have : 0 ≤ -(flatDir k i * Real.log (uf r d η s (p 0))) := by nlinarith
    have hpH' : a < σ i * p i := hpH
    linarith
  obtain ⟨-, h1, h2⟩ := flowMap_apply (r := r) (d := d) (η := η) (sgnDir σ k) s p
  change a < σ i * flowMap r d η (sgnDir σ k) s p i
  fin_cases i
  · exact absurd rfl hi
  · exact key _ h1
  · exact key _ h2

variable (O r d η η₂ G hs hG) in
/-- **The lateral sector geometry** (`LateralSectorCollar`): on the chart of slack `η₂'`
(here `η₂`),
`A = box ∩ {σ_i y_i > a} ∩ A₀` for any measurable `A₀`, `S₂ = bigBox ∩ {σ_i y_i > a}`, the signed
outward directions, `C_lin = 17`, `L = ℓ/ξ₂`, `cone = 1`, `J = 2^{|2ν - 3|}` and the explicit
`Γ_B = B` (take `B` from `Γs_le_uniform`). The flows never leave the half-plane, so `v` need only
vanish on `S₂ \ A`, which lies beyond `Σ₂` when `A₀` is the region of the lens' `η₂`
(`lateral_vanish`); no condition relates `a` to the hbig margin `ℓ`. -/
def lateralSectorCollarGeom (ν ℓ : ℝ) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2) {ξ₁ ξ₂ Y : ℝ}
    (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ < ξ₂)
    (hbig : ∀ w ∈ bigBox r d η ℓ ξ₁ ξ₂ Y, ‖Ψ O r d η w‖ < r + η₂) {σ : Fin 3 → ℝ}
    (hσ : IsSign σ) {i : Fin 3} (hi : i ≠ 0) (a : ℝ) (A₀ : Set E3) (hA₀ : MeasurableSet A₀)
    (B : ℝ) (hB : ∀ z ∈ bigBox r d η ℓ ξ₁ ξ₂ Y, ∀ k i j,
      |(polarCapChart O r d η η₂ G hs hG).Γs z k i j| ≤ B) :
    CollarGeom (polarCapChart O r d η η₂ G hs hG) ν where
  ι := Fin 3
  dir := sgnDir σ
  dir_le := sgnDir_le hσ
  A := box r d η ξ₁ ξ₂ Y ∩ halfPlane σ i a ∩ A₀
  S₂ := bigBox r d η ℓ ξ₁ ξ₂ Y ∩ halfPlane σ i a
  measurableSet_A := (measurableSet_box.inter (measurableSet_halfPlane σ i a)).inter hA₀
  measurableSet_S₂ := measurableSet_bigBox.inter (measurableSet_halfPlane σ i a)
  A_subset := fun p hp => ⟨box_subset_bigBox hξ₁ hℓ0.le hℓ hp.1.1, hp.1.2⟩
  Ak _ := box r d η ξ₁ ξ₂ Y ∩ halfPlane σ i a ∩ A₀
  measurableSet_Ak _ := (measurableSet_box.inter (measurableSet_halfPlane σ i a)).inter hA₀
  Clin := 17
  select p hp w := by
    simp only [indicator_of_mem hp]
    exact sgn_select hσ w
  L := ℓ / ξ₂
  L_pos := by have : 0 < ξ₂ := by linarith
              positivity
  T k := flowMap r d η (sgnDir σ k)
  measurable_T k := measurable_flowMap2 _
  T_zero k p := flowMap_zero hs _ p
  flow k p hp s hsL := by
    obtain ⟨hx, hu1, -, -⟩ := flow_bounds hs hξ₁ hℓ0 hℓ (sgnDir_sq hσ k) hp.1.1 hsL
    exact hasDerivAt_flowMap hs (sgnDir_zero hσ k) hx.le (by linarith)
  inRegion k p hp s hsL := bigBox_subset_region hξ₁ hbig
    (flow_bounds hs hξ₁ hℓ0 hℓ (sgnDir_sq hσ k) hp.1.1 hsL).2.2.2
  J := ENNReal.ofReal (2 ^ |2 * ν - 3|)
  push k s hsL g hg := by
    set H := halfPlane σ i a
    have hHm := measurableSet_halfPlane σ i a
    have hA : MeasurableSet (box r d η ξ₁ ξ₂ Y ∩ H ∩ A₀) :=
      (measurableSet_box.inter hHm).inter hA₀
    have h := push_flowMap (ch := polarCapChart O r d η η₂ G hs hG) hs (fun _ => rfl) ν hξ₁ hℓ0 hℓ
      (bigBox_subset_region hξ₁ hbig)
      (sgnDir_sq hσ k) hA (fun p hp => hp.1.1) hsL (H.indicator g) (hg.indicator hHm)
    calc ∫⁻ p in box r d η ξ₁ ξ₂ Y ∩ H ∩ A₀, g (flowMap r d η (sgnDir σ k) s p)
          ∂(polarCapChart O r d η η₂ G hs hG).measureF ν
        = ∫⁻ p in box r d η ξ₁ ξ₂ Y ∩ H ∩ A₀, H.indicator g (flowMap r d η (sgnDir σ k) s p)
          ∂(polarCapChart O r d η η₂ G hs hG).measureF ν := by
          refine setLIntegral_congr_fun hA fun p hp => ?_
          rw [indicator_of_mem (flowMap_mem_halfPlane hs hξ₁ hℓ0 hℓ hσ hi k hp.1.1 hp.1.2 hsL)]
      _ ≤ _ := h
      _ = ENNReal.ofReal (2 ^ |2 * ν - 3|) *
          ∫⁻ p in bigBox r d η ℓ ξ₁ ξ₂ Y ∩ H, g p
            ∂(polarCapChart O r d η η₂ G hs hG).measureF ν := by
          rw [lintegral_indicator hHm, Measure.restrict_restrict hHm, inter_comm]
  cone := 1
  cone_pos := one_pos
  cone_le k p hp s hsL := by
    have hm := bigBox_subset_region (G := G) (hs := hs) (hG := hG) hξ₁ hbig
      (flow_bounds hs hξ₁ hℓ0 hℓ (sgnDir_sq hσ k) hp.1.1 hsL).2.2.2
    rw [gammaX_polarCap (sgnDir_zero hσ k) hm.1.ne']
  ΓB := B
  Γs_le z hz := hB z hz.1
  measurable_x := (contDiff_xc (n := 0)).continuous.measurable

/-- **`v = 0` on `S₂ \ A` for the lateral sector**, from `v = 0` beyond `Σ₂`, with `A₀` the
region of slack `η₂` (the lens' `Σ₂`) and `hreg` from `region_subset_box`. -/
theorem lateral_vanish {η₂ ℓ ξ₁ ξ₂ Y a : ℝ} {σ : Fin 3 → ℝ} {i : Fin 3} {v : E3 → Vec3C}
    (hξ₁ : 0 ≤ ξ₁) (hreg : ∀ w ∈ region O r d η η₂, xc r d η w ≤ ξ₂ ∧ ynorm w ≤ Y)
    (hv : ∀ w, 0 < xc r d η w → r + η₂ ≤ ‖Ψ O r d η w‖ → v w = 0) :
    ∀ p ∈ (bigBox r d η ℓ ξ₁ ξ₂ Y ∩ halfPlane σ i a) \
        (box r d η ξ₁ ξ₂ Y ∩ halfPlane σ i a ∩ region O r d η η₂), v p = 0 := by
  rintro p ⟨⟨hp, hpH⟩, hpA⟩
  have hx : 0 < xc r d η p := lt_of_le_of_lt hξ₁ hp.1
  refine hv p hx (not_lt.1 fun hlt => hpA ⟨⟨?_, hpH⟩, hx, hlt⟩)
  obtain ⟨h1, h2⟩ := hreg p ⟨hx, hlt⟩
  exact ⟨hp.1, h1, h2⟩

/-- The name `BRIEF_5D` uses for the lateral-sector collar. -/
alias LateralSectorCollar := lateralSectorCollarGeom

end Lateral

/-! ## `ChartClassBounds`: the class data and what it gives for every `η ≤ η₀` -/

section ClassBounds

/-- The region of the lens' slack `k₂ η` lies in the box `0 < x ≤ (1 + k₂) η`, `|y| ≤ Y(η)`,
`Y(η) = √(1/c² - 1)`: `region_subset_box` along the family (`hreg` of the collars). -/
theorem hreg_family {k₂ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hk : 0 ≤ k₂)
    (hη0 : 0 < η) (hη : η ≤ d ^ 2 * r / ((1 + k₂) * (2 + k₂))) :
    ∀ w ∈ region O r d η (k₂ * η), xc r d η w ≤ (1 + k₂) * η ∧
      ynorm w ≤ √(1 / cosC r d η (k₂ * η) ^ 2 - 1) := by
  have hηr := le_r_of_small hd hd1 hr hk hη
  have hs : 0 < s₀ r d η := lt_of_lt_of_le (by positivity) (dr_le_s₀ (d := d) hηr)
  have hc := half_le_cosC hd hd1 hr hk hη0 hη
  have hA : d ^ 2 * r ^ 2 - (r + k₂ * η) ^ 2 ≤ s₀ r d η ^ 2 := by
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    have : d ^ 2 * r ^ 2 ≤ r ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hd2) (sq_nonneg r)]
    nlinarith [sq_nonneg (s₀ r d η), mul_nonneg hk hη0.le]
  intro w hw
  have h := region_subset_box (O := O) (η₂ := k₂ * η) hs hd hr hA
    (lt_of_lt_of_le (by norm_num) hc) hw
  have htop : r + k₂ * η + d * r - s₀ r d η = (1 + k₂) * η := by simp only [s₀]; ring
  rw [htop] at h
  exact ⟨h.2.1, h.2.2⟩

/-- **The chart class bounds** (`ChartClassBounds`): the parameters `r, d`, the lens ratio `k₂`,
the chart slack ratio `k₂'`, the margin constant `Λ` (`ℓ² ≤ Λ η`) and the top `η₀` of the family,
with every condition explicit. -/
structure ChartClassBounds (r d k₂ k₂' Λ η₀ : ℝ) : Prop where
  hd : 0 < d
  hd1 : d ≤ 1
  hr : 0 < r
  hk : 0 ≤ k₂
  hk' : 0 ≤ k₂'
  hη₀ : 0 < η₀
  small : η₀ ≤ d ^ 2 * r / ((1 + k₂) * (2 + k₂))
  hCu : Cu (CY r d k₂) Λ * η₀ ≤ 1
  gap : 1 + 2 * k₂ + 3 / 2 * (d * r) * Cu (CY r d k₂) Λ < k₂'

namespace ChartClassBounds

variable {k₂ k₂' Λ η₀ : ℝ}

lemma lt_r (K : ChartClassBounds r d k₂ k₂' Λ η₀) {η : ℝ} (hη : η ≤ η₀) : η < r := by
  have h1 := le_r_of_small K.hd K.hd1 K.hr K.hk (hη.trans K.small)
  have hp : 2 ≤ (1 + k₂) * (2 + k₂) := by nlinarith [K.hk]
  have h2 : d ^ 2 * r / ((1 + k₂) * (2 + k₂)) < r := by
    rw [div_lt_iff₀ (by positivity)]
    have : d ^ 2 ≤ 1 := by nlinarith [K.hd, K.hd1]
    nlinarith [K.hr]
  linarith [hη.trans K.small]

/-- `c(k₂ η) ≥ 1/2 > 0` on the whole family. -/
theorem cos_pos (K : ChartClassBounds r d k₂ k₂' Λ η₀) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ η₀) :
    1 / 2 ≤ cosC r d η (k₂ * η) :=
  half_le_cosC K.hd K.hd1 K.hr K.hk hη0 (hη.trans K.small)

/-- `Y(η)² ≤ C_Y η` on the whole family. -/
theorem ySq (K : ChartClassBounds r d k₂ k₂' Λ η₀) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ η₀) :
    √(1 / cosC r d η (k₂ * η) ^ 2 - 1) ^ 2 ≤ CY r d k₂ * η := by
  have hc := K.cos_pos hη0 hη
  have hc1 : cosC r d η (k₂ * η) ≤ 1 := by
    have hηr := (K.lt_r hη).le
    have hs : 0 < s₀ r d η := lt_of_lt_of_le (by have := K.hd; have := K.hr; positivity)
      (dr_le_s₀ (d := d) hηr)
    have := one_sub_cosC K.hd K.hr hs (k₂ * η)
    have hnum : 0 ≤ (η + k₂ * η) * (2 * r + k₂ * η - η) := by
      have : 0 ≤ 2 * r + k₂ * η - η := by nlinarith [K.hk]
      have : 0 ≤ η + k₂ * η := by nlinarith [K.hk]
      positivity
    have : 0 ≤ 1 - cosC r d η (k₂ * η) := by
      rw [this]; have := K.hd; have := K.hr; positivity
    linarith
  have h0 : 0 ≤ 1 / cosC r d η (k₂ * η) ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
  rw [Real.sq_sqrt h0]
  exact ySq_le K.hd K.hd1 K.hr K.hk hη0 (hη.trans K.small)

lemma hCuη (K : ChartClassBounds r d k₂ k₂' Λ η₀) {η ℓ : ℝ} (hη0 : 0 < η) (hη : η ≤ η₀)
    (hℓs : ℓ ^ 2 ≤ Λ * η) : Cu (CY r d k₂) Λ * η ≤ 1 := by
  have hΛ : 0 ≤ Λ := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg ℓ, mul_neg_of_neg_of_pos h hη0]
  have := K.hd; have := K.hr; have := K.hk
  have h0 : 0 ≤ Cu (CY r d k₂) Λ := by unfold Cu CY; positivity
  exact (mul_le_mul_of_nonneg_left hη h0).trans K.hCu

/-- **`hbig` on the whole family**: for every `0 < η ≤ η₀`, `0 ≤ t`, margin `ℓ ≤ 1/2` with
`ℓ² ≤ Λ η`, the big box of the outer collar lies in the chart region of slack `k₂' η`. -/
theorem hbig (K : ChartClassBounds r d k₂ k₂' Λ η₀) {η ℓ t : ℝ} (hη0 : 0 < η) (hη : η ≤ η₀)
    (ht : 0 ≤ t) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 2) (hℓs : ℓ ^ 2 ≤ Λ * η) :
    ∀ w ∈ bigBox r d η ℓ (η + t) ((1 + k₂) * η) √(1 / cosC r d η (k₂ * η) ^ 2 - 1),
      ‖Ψ O r d η w‖ < r + k₂' * η :=
  hbig_family K.hd.le K.hd1 K.hr K.hk hη0 (K.lt_r hη) K.hk' ht hℓ0 hℓ (K.ySq hη0 hη) hℓs
    (hCuη K hη0 hη hℓs) K.gap

/-- **The region lies in `{x < δ₀}`** for `η ≤ δ₀ / (1 + k₂')`. -/
theorem region_lt (K : ChartClassBounds r d k₂ k₂' Λ η₀) {η δ₀ : ℝ} (hη0 : 0 < η)
    (hη : η ≤ η₀) (hδ : η ≤ δ₀ / (1 + k₂')) :
    region O r d η (k₂' * η) ⊆ {w | xc r d η w < δ₀} := by
  have hs : 0 < s₀ r d η := by simp only [s₀]; nlinarith [K.lt_r hη, K.hd, K.hr]
  refine region_subset_lt hs K.hd.le K.hr.le ?_
  have := K.hk'
  rw [le_div_iff₀ (by positivity)] at hδ
  linarith

end ChartClassBounds

end ClassBounds

/-! ## Controls -/

section Controls

/-- **Control 1: the lens ratio too large.** At `η = 1/1000`, `k₂ = 3000` gives `c ≤ 0`, so the
hypothesis `hc` of `region_subset_box` fails and the family construction cannot start. -/
theorem cosC_nonpos_of_large : ¬ 0 < cosC 1 1 (1 / 1000) (3000 * (1 / 1000)) := by
  have hs : 0 < s₀ 1 1 (1 / 1000) := by norm_num [s₀]
  have h := one_sub_cosC one_pos one_pos hs (3000 * (1 / 1000))
  intro hc
  have h1 : 1 < 1 - cosC 1 1 (1 / 1000) (3000 * (1 / 1000)) := by rw [h]; norm_num [s₀]
  linarith

/-- **Control 2: a margin independent of `η` breaks `hbig`.** With `ℓ = 1/2` fixed, at
`η = 1/10000` (lens ratio `3`, chart slack `250 η`), the big box contains the point
`x = 4/10000`, `y = (5/12, 0)` with `‖Ψ‖² = 1 + ρ² - 24ρ/13 > (1 + 1/40)²`. So `hbig` needs
`ℓ → 0` with `η`: the family's `ℓ² ≤ Λ η` is not cosmetic. -/
theorem not_hbig_fixed_margin (Y : ℝ) (hY : 0 ≤ Y) :
    ¬ ∀ w ∈ bigBox 1 1 (1 / 10000) (1 / 2) (1 / 10000 + 1 / 100000) (4 / 10000) Y,
      ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10000) w‖ < 1 + 250 * (1 / 10000) := by
  intro h
  have hs : 0 < s₀ 1 1 (1 / 10000) := by norm_num [s₀]
  set p : E3 := !₂[Real.log (20003 / 19999), 5 / 12, 0]
  have hexp : rexp (p 0) = 20003 / 19999 := by
    simp [p, Real.exp_log (by norm_num : (0 : ℝ) < 20003 / 19999)]
  have hx : xc 1 1 (1 / 10000) p = 4 / 10000 := by simp only [xc, hexp, s₀]; norm_num
  have hρ : ρc 1 1 (1 / 10000) p = 20003 / 10000 := by rw [ρc_eq, hx]; norm_num [s₀]
  have hy : ynorm p = 5 / 12 := by
    have : ynorm p = √((5 / 12) ^ 2) := by simp [ynorm, p]
    rw [this, Real.sqrt_sq (by norm_num)]
  have hm : marg (1 / 2 : ℝ) = 1 / 2 := by norm_num [marg]
  have hp : p ∈ bigBox 1 1 (1 / 10000) (1 / 2) (1 / 10000 + 1 / 100000) (4 / 10000) Y := by
    refine ⟨by rw [hx]; norm_num, by rw [hx]; norm_num, ?_⟩
    rw [hy, hm]; linarith
  have hlt := h p hp
  have hn := norm_Ψ_sq (O := LinearIsometryEquiv.refl ℝ E3) hs p
  have hq : √(1 + p 1 ^ 2 + p 2 ^ 2) = 13 / 12 := by
    rw [show p 1 = 5 / 12 by simp [p], show p 2 = 0 by simp [p]]
    rw [show (1 : ℝ) + (5 / 12) ^ 2 + 0 ^ 2 = (13 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hρ, hq] at hn
  have hsq : (1 + 250 * (1 / 10000) : ℝ) ^ 2 <
      ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10000) p‖ ^ 2 := by
    rw [hn]; norm_num
  have h0 : (0 : ℝ) ≤ 1 + 250 * (1 / 10000) := by norm_num
  have := (pow_lt_pow_iff_left₀ h0 (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  linarith

end Controls

/-! ## Witness: `η = 1/1000`, `r = d = 1`, `k₂ = 3`, `k₂' = 250`, `ℓ = 1/100`, `Λ = 1/10` -/

section Witness

open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/-- The class bounds hold at `(r, d, k₂, k₂', Λ, η₀) = (1, 1, 3, 250, 1/10, 1/1000)`
(`C_Y = 80`, `C_u = 160.2`, gap `247.3 < 250`). -/
theorem witness_classBounds : ChartClassBounds 1 1 3 250 (1 / 10) (1 / 1000) where
  hd := one_pos
  hd1 := le_rfl
  hr := one_pos
  hk := by norm_num
  hk' := by norm_num
  hη₀ := by norm_num
  small := by norm_num
  hCu := by norm_num [Cu, CY]
  gap := by norm_num [Cu, CY]

/-- The witness `y`-extent `Y = √(1/c² - 1)` at `η = 1/1000`. -/
abbrev witnessY : ℝ := √(1 / cosC 1 1 (1 / 1000) (3 * (1 / 1000)) ^ 2 - 1)

theorem witness_family_hbig :
    ∀ w ∈ bigBox 1 1 (1 / 1000) (1 / 100) (1 / 1000 + 1 / 10000) ((1 + 3) * (1 / 1000)) witnessY,
      ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) w‖ < 1 + 250 * (1 / 1000) :=
  witness_classBounds.hbig (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

lemma s₀_witness_family : 0 < s₀ 1 1 (1 / 1000) := by norm_num [s₀]

/-- The witness chart of the family (slack `250 η = 1/4`). -/
abbrev familyWitnessChart := polarCapChart (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000)
  (250 * (1 / 1000)) (fun _ => innerSL ℝ) s₀_witness_family smoothMetric_euclid

/-- The witness outer collar at `η = 1/1000`: the lens region (slack `3η`) in
`η + η/10 < x ≤ 4η`, `|y| ≤ Y`. -/
abbrev familyWitnessCollar : Set E3 :=
  outerCollar (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) (3 * (1 / 1000))
    (1 / 1000 + 1 / 10000) ((1 + 3) * (1 / 1000)) witnessY

/-- **The witness collar geometry** at `η = 1/1000`, every hypothesis discharged. -/
def witnessFamilyGeom (ν : ℝ) : CollarGeom familyWitnessChart ν :=
  polarCollarGeom (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) (250 * (1 / 1000))
    (fun _ => innerSL ℝ) s₀_witness_family smoothMetric_euclid ν (1 / 100) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) witness_family_hbig familyWitnessCollar
    measurableSet_outerCollar outerCollar_subset_box

/-- `Y > 0` at the witness (`c < 1`). -/
lemma witnessY_pos : 0 < witnessY := by
  have hs := s₀_witness_family
  have h := one_sub_cosC one_pos one_pos hs (3 * (1 / 1000))
  have hpos : 0 < 1 - cosC 1 1 (1 / 1000) (3 * (1 / 1000)) := by
    rw [h]; norm_num [s₀]
  have hc := witness_classBounds.cos_pos (η := 1 / 1000) (by norm_num) le_rfl
  have hc1 : cosC 1 1 (1 / 1000) (3 * (1 / 1000)) < 1 := by linarith
  have hc0 : 0 < cosC 1 1 (1 / 1000) (3 * (1 / 1000)) := by linarith
  apply Real.sqrt_pos.2
  rw [sub_pos, lt_div_iff₀ (by positivity)]
  nlinarith

/-- **The witness collar has positive volume**: it contains the nonempty open set
`η + η/10 < x < 4η`, `|y| < Y`, inside the lens region (the point `x = 7/2000`, `y = 0` has
`‖Ψ‖ = 2005/2000 < 1 + 3η`). -/
theorem witnessFamilyGeom_volume_pos (ν : ℝ) : 0 < volume (witnessFamilyGeom ν).A := by
  set U : Set E3 := {w | 1 / 1000 + 1 / 10000 < xc 1 1 (1 / 1000) w ∧
    xc 1 1 (1 / 1000) w < (1 + 3) * (1 / 1000) ∧ ynorm w < witnessY} ∩
      region (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) (3 * (1 / 1000))
  have hxc : Continuous (xc 1 1 (1 / 1000)) := (contDiff_xc (n := 0)).continuous
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const hxc).inter ((isOpen_lt hxc continuous_const).inter
      (isOpen_lt continuous_ynorm continuous_const))).inter isOpen_region
  have hne : U.Nonempty := by
    set p : E3 := !₂[Real.log (4005 / 3998), 0, 0]
    refine ⟨p, ?_⟩
    have hexp : rexp (p 0) = 4005 / 3998 := by
      simp [p, Real.exp_log (by norm_num : (0 : ℝ) < 4005 / 3998)]
    have hx : xc 1 1 (1 / 1000) p = 7 / 2000 := by simp only [xc, hexp, s₀]; norm_num
    have hy : ynorm p = 0 := by simp [ynorm, p]
    have hρ : ρc 1 1 (1 / 1000) p = 4005 / 2000 := by rw [ρc_eq, hx]; norm_num [s₀]
    have hn := norm_Ψ_sq (O := LinearIsometryEquiv.refl ℝ E3) s₀_witness_family p
    have h1 : √(1 + p 1 ^ 2 + p 2 ^ 2) = 1 := by simp [p]
    rw [hρ, h1] at hn
    have hsq : ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) p‖ ^ 2 = (2005 / 2000) ^ 2 := by
      rw [hn]; norm_num
    have hΨ : ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) p‖ = 2005 / 2000 :=
      (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2005 / 2000) two_ne_zero).1 hsq
    refine ⟨⟨by rw [hx]; norm_num, by rw [hx]; norm_num, by rw [hy]; exact witnessY_pos⟩,
      by rw [hx]; norm_num, by rw [hΨ]; norm_num⟩
  have hsub : U ⊆ (witnessFamilyGeom ν).A := fun w ⟨⟨h1, h2, h3⟩, h4⟩ =>
    ⟨⟨h1, h2.le, h3.le⟩, h4⟩
  exact (hU.measure_pos volume hne).trans_le (measure_mono hsub)

/-- On the witness, `v = 0` beyond `Σ₂` (the lens' slack `3η`) gives `collar_poincare`'s `hv0`. -/
theorem witnessFamily_vanish {v : E3 → Vec3C}
    (hv : ∀ w, 0 < xc 1 1 (1 / 1000) w →
      1 + 3 * (1 / 1000) ≤ ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) w‖ → v w = 0)
    (ν : ℝ) : ∀ p ∈ (witnessFamilyGeom ν).S₂ \ (witnessFamilyGeom ν).A, v p = 0 :=
  vanish_bigBox_diff_outerCollar (ℓ := 1 / 100) (ξ₁ := 1 / 1000 + 1 / 10000) (by norm_num)
    (hreg_family one_pos le_rfl one_pos (by norm_num) (by norm_num) (by norm_num)) hv

end Witness

end MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D

end
