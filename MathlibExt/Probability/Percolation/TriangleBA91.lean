/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBAUpper

/-!
# The Barsky–Aizenman magnetization bound from the finite-triangle inequality

For Bernoulli bond percolation on `ℤ^d`, `d ≥ 2`, this file reduces the Barsky–Aizenman upper
bound `M(p_c, h) ≤ C √h` (`tmg_BarskyAizenmanMag`) to the reversed differential inequality of
Barsky–Aizenman (1991), Proposition 3.1 in its form (3.20), at `p = p_c`. Unlike the
Heydenreich–van der Hofstad form (`tbu_HvdHLemma91`), it needs no smallness of the triangle
diagram: only the triangle condition `∇(p_c) < ∞`.

## i. Overview

Barsky–Aizenman (1991), (3.20): for each `R` there are constants `c₀, c₁, c₂ > 0` with
`M - ĥ ∂_h M ≥ c₀ (1 - 3 ∇_R(p_c)) M² ∂_h M - c₁ h M ∂_h M - c₂ h² ∂_h M`, `ĥ = e^h - 1`, where
`∇_R(p_c)` is the open triangle at distance `R`, which tends to `0` under the triangle condition
(their Lemma 2.1). Taking `R` with `3 ∇_R(p_c) ≤ 1/2` gives the named hypothesis
`tba_BA91Prop31`: constants `ε > 0`, `c₁, c₂ ≥ 0`, `h₀ > 0` with
`ε M² H - c₁ h M H - c₂ h² H ≤ M - (e^h - 1) H` on `(0, h₀]` at `p_c`, `H = ∂_h M` (`tbu_H`).

Their Proposition 4.1 integrates it: divide by `M`, use `h / M → 0`. Here that step is made
quantitative with the unconditional lower bound `M(p_c, h) ≥ a √h` (`tdm_mag_pc_ge_sqrt`,
`d ≥ 2`): `h ≤ M² / a²`, so the two correction terms are at most
`(c₁ / a² · M + c₂ / a⁴ · M²) M² H`, which is `≤ (ε / 2) M² H` once `M` is small, and
`M(p_c, h) → 0` (`ttp_theta_pc_eq_zero`). Hence `(ε / 2) M H ≤ 1` near `0` (`tba_magSusc_le`),
so `M(p_c, h)² ≤ 4h / ε` there (`tbu_ode_magSq`), and `M ≤ 1` covers the rest of `(0, 1]`.

## ii. Key results

- `tba_BA91Prop31` : the named hypothesis, Barsky–Aizenman (1991) (3.20) at `p_c`
- `tba_magSusc_le` : `(ε / 2) M(p_c, h) H(p_c, h) ≤ 1` for small `h`
- `tba_barskyAizenmanMag` : **`tba_BA91Prop31 d → tmg_BarskyAizenmanMag d`**, `d ≥ 2`
- `tba_delta_eq_two` : `δ = 2` from it and the triangle condition

## iii. Table of contents

- A. The named inequality
- B. Integration

## iv. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, Proposition 3.1, (3.20), Proposition 4.1
- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The named inequality -/

/-- **Barsky–Aizenman (1991), Proposition 3.1, in the form (3.20), at `p = p_c`** (named
hypothesis). Under the triangle condition there are `ε > 0`, `c₁, c₂ ≥ 0` and `h₀ > 0` with
`ε M² H - c₁ h M H - c₂ h² H ≤ M - (e^h - 1) H` for `0 < h ≤ h₀`, where `M = M(p_c, h)` and
`H = ∂_h M(p_c, h)`. In the paper `ε = c₀ (1 - 3 ∇_R(p_c))` for a separation `R` chosen so that
the open triangle `∇_R(p_c)` is small; on `ℤ^d` (nonoriented, nearest neighbour) the model is
well-connected and weakly homogeneous with `μ = 1`. **Not proved here.** -/
def tba_BA91Prop31 (d : ℕ) : Prop :=
  tri_TriangleCondition d → ∃ ε > 0, ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ε * tmg_mag d (pc d) h ^ 2 * tbu_H d (pc d) h -
        c₁ * h * tmg_mag d (pc d) h * tbu_H d (pc d) h - c₂ * h ^ 2 * tbu_H d (pc d) h ≤
      tmg_mag d (pc d) h - (Real.exp h - 1) * tbu_H d (pc d) h

/-! ## B. Integration -/

/-- The algebraic core of Barsky–Aizenman (4.3): with `M, H ≥ 0`, `a² h ≤ M²`,
`(c₁ / a²) m + (c₂ / a⁴) m² ≤ ε / 2` for some `m ≥ M`, and
`ε M² H - c₁ h M H - c₂ h² H ≤ M`, one has `(ε / 2) M² H ≤ M`. -/
theorem tba_core {ε c₁ c₂ a m h M H : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ha : 0 < a)
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hH : 0 ≤ H) (hMm : M ≤ m)
    (hah : a ^ 2 * h ≤ M ^ 2) (hm : c₁ / a ^ 2 * m + c₂ / a ^ 4 * m ^ 2 ≤ ε / 2)
    (hineq : ε * M ^ 2 * H - c₁ * h * M * H - c₂ * h ^ 2 * H ≤ M) :
    ε / 2 * M ^ 2 * H ≤ M := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hh' : h ≤ M ^ 2 / a ^ 2 := by rw [le_div_iff₀ ha2]; linarith
  have hh2 : h ^ 2 ≤ M ^ 4 / a ^ 4 := by
    have : h ^ 2 ≤ (M ^ 2 / a ^ 2) ^ 2 := pow_le_pow_left₀ hh hh' 2
    calc h ^ 2 ≤ (M ^ 2 / a ^ 2) ^ 2 := this
      _ = M ^ 4 / a ^ 4 := by ring
  -- the two correction terms
  have t1 : c₁ * h * M * H ≤ c₁ / a ^ 2 * M * (M ^ 2 * H) := by
    have hMH : 0 ≤ M * H := mul_nonneg hM hH
    calc c₁ * h * M * H = c₁ * (M * H) * h := by ring
      _ ≤ c₁ * (M * H) * (M ^ 2 / a ^ 2) :=
          mul_le_mul_of_nonneg_left hh' (mul_nonneg hc₁ hMH)
      _ = c₁ / a ^ 2 * M * (M ^ 2 * H) := by ring
  have t2 : c₂ * h ^ 2 * H ≤ c₂ / a ^ 4 * M ^ 2 * (M ^ 2 * H) := by
    calc c₂ * h ^ 2 * H = c₂ * H * h ^ 2 := by ring
      _ ≤ c₂ * H * (M ^ 4 / a ^ 4) := mul_le_mul_of_nonneg_left hh2 (mul_nonneg hc₂ hH)
      _ = c₂ / a ^ 4 * M ^ 2 * (M ^ 2 * H) := by ring
  have hM2H : 0 ≤ M ^ 2 * H := by positivity
  have hsmall : c₁ / a ^ 2 * M + c₂ / a ^ 4 * M ^ 2 ≤ ε / 2 := by
    have e1 : c₁ / a ^ 2 * M ≤ c₁ / a ^ 2 * m :=
      mul_le_mul_of_nonneg_left hMm (by positivity)
    have e2 : c₂ / a ^ 4 * M ^ 2 ≤ c₂ / a ^ 4 * m ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hMm 2) (by positivity)
    linarith
  have hsum : c₁ * h * M * H + c₂ * h ^ 2 * H ≤ ε / 2 * (M ^ 2 * H) := by
    calc c₁ * h * M * H + c₂ * h ^ 2 * H
        ≤ c₁ / a ^ 2 * M * (M ^ 2 * H) + c₂ / a ^ 4 * M ^ 2 * (M ^ 2 * H) := add_le_add t1 t2
      _ = (c₁ / a ^ 2 * M + c₂ / a ^ 4 * M ^ 2) * (M ^ 2 * H) := by ring
      _ ≤ ε / 2 * (M ^ 2 * H) := mul_le_mul_of_nonneg_right hsmall hM2H
  have : ε * M ^ 2 * H = ε * (M ^ 2 * H) := by ring
  nlinarith

/-- `M(p_c, h) → 0` as `h ↓ 0` under the triangle condition, `d ≥ 1`. -/
theorem tba_tendsto_mag_pc (hd : 1 ≤ d) (hT : tri_TriangleCondition d) :
    Tendsto (tmg_mag d (pc d)) (𝓝[>] 0) (𝓝 0) := by
  have := tbu_tendsto_mag (d := d) (tri_pc_le_one d)
  rwa [ttp_theta_pc_eq_zero hd hT] at this

/-- **`(ε / 2) M(p_c, h) H(p_c, h) ≤ 1` for small `h`**, from `tba_BA91Prop31`, `d ≥ 2`. -/
theorem tba_magSusc_le (hd : 2 ≤ d) (hP : tba_BA91Prop31 d) (hT : tri_TriangleCondition d) :
    ∃ ε > 0, ∃ h₁ > 0, h₁ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ →
      ε / 2 * (tmg_mag d (pc d) h * tbu_H d (pc d) h) ≤ 1 := by
  obtain ⟨ε, hε, c₁, hc₁, c₂, hc₂, h₀, hh₀, hineq⟩ := hP hT
  obtain ⟨a, ha, hlow⟩ := tdm_mag_pc_ge_sqrt (d := d) hd
  set K : ℝ := c₁ / a ^ 2 + c₂ / a ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  set m : ℝ := min 1 (ε / (2 * (K + 1))) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmK : c₁ / a ^ 2 * m + c₂ / a ^ 4 * m ^ 2 ≤ ε / 2 := by
    have hm2 : m ^ 2 ≤ m := by nlinarith
    have hmε : m ≤ ε / (2 * (K + 1)) := min_le_right _ _
    have h1 : c₁ / a ^ 2 * m + c₂ / a ^ 4 * m ^ 2 ≤ K * m := by
      have : c₂ / a ^ 4 * m ^ 2 ≤ c₂ / a ^ 4 * m :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      rw [hK]; nlinarith
    have h2 : K * m ≤ (K + 1) * (ε / (2 * (K + 1))) := by
      have : K * m ≤ (K + 1) * m := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hmε (by positivity))
    have h3 : (K + 1) * (ε / (2 * (K + 1))) = ε / 2 := by field_simp
    linarith
  -- `M` is below `m` near `0`
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), tmg_mag d (pc d) s < m :=
    (tba_tendsto_mag_pc (by omega) hT) (Iio_mem_nhds hm0)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hev)
  set h₁ : ℝ := min (min h₀ 1) (δ / 2) with hh₁
  have hh₁0 : 0 < h₁ := lt_min (lt_min hh₀ one_pos) (by positivity)
  have hh₁1 : h₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, h₁, hh₁0, hh₁1, fun h hh hle => ?_⟩
  have hle0 : h ≤ h₀ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle1 : h ≤ 1 := hle.trans hh₁1
  have hleδ : h < δ := by
    have : h ≤ δ / 2 := hle.trans (min_le_right _ _)
    linarith
  set M := tmg_mag d (pc d) h
  set H := tbu_H d (pc d) h
  have hM0 : 0 ≤ M := tmg_mag_nonneg d (pc d) hh
  have hH0 : 0 ≤ H := tbu_H_nonneg (pc d) h
  have hMm : M ≤ m := by
    refine (hδs ?_ (show h ∈ Ioi (0 : ℝ) from hh)).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hleδ
  have hah : a ^ 2 * h ≤ M ^ 2 := by
    have h1 := hlow h hh hle1
    have h2 : (a * Real.sqrt h) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt hh.le] at h2
  have hexp : 0 ≤ (Real.exp h - 1) * H := by
    have : 0 ≤ Real.exp h - 1 := by
      have := Real.add_one_le_exp h; linarith
    exact mul_nonneg this hH0
  have hineq' : ε * M ^ 2 * H - c₁ * h * M * H - c₂ * h ^ 2 * H ≤ M := by
    have := hineq h hh hle0
    linarith
  have hcore := tba_core hc₁ hc₂ ha hh.le hM0 hH0 hMm hah hmK hineq'
  rcases hM0.lt_or_eq with hMpos | hMz
  · have : ε / 2 * (M * H) * M ≤ 1 * M := by nlinarith
    exact le_of_mul_le_mul_right this hMpos
  · rw [← hMz, zero_mul, mul_zero]; exact zero_le_one

/-- **The Barsky–Aizenman magnetization bound from the finite-triangle inequality**:
`tba_BA91Prop31 d → tmg_BarskyAizenmanMag d` for `d ≥ 2`. No smallness of the triangle is
assumed (contrast `tbu_barskyAizenmanMag_of_HvdH`). -/
theorem tba_barskyAizenmanMag (hd : 2 ≤ d) (hP : tba_BA91Prop31 d) :
    tmg_BarskyAizenmanMag d := by
  intro hT
  obtain ⟨ε, hε, h₁, hh₁0, _, hMH⟩ := tba_magSusc_le hd hP hT
  have hlim := tba_tendsto_mag_pc (by omega) hT
  set C : ℝ := max (Real.sqrt (4 / ε)) (1 / Real.sqrt h₁) with hC
  have hC0 : 0 < C := lt_max_of_lt_left (Real.sqrt_pos.mpr (by positivity))
  refine ⟨C, hC0, fun h hh hh1 => ?_⟩
  rcases le_or_gt h h₁ with hle | hgt
  · -- small fields: the ODE
    have hsq : tmg_mag d (pc d) h ^ 2 ≤ 2 * h / (ε / 2) :=
      tbu_ode_magSq (by positivity) hh (fun s hs => tbu_hasDerivAt_mag (pc d) hs)
        (fun s hs hsh => hMH s hs (hsh.trans hle)) hlim
    have h4 : 2 * h / (ε / 2) = 4 / ε * h := by field_simp; ring
    rw [h4] at hsq
    calc tmg_mag d (pc d) h = Real.sqrt (tmg_mag d (pc d) h ^ 2) :=
          (Real.sqrt_sq (tmg_mag_nonneg d (pc d) hh)).symm
      _ ≤ Real.sqrt (4 / ε * h) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (4 / ε) * Real.sqrt h := Real.sqrt_mul (by positivity) h
      _ ≤ C * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg h)
  · -- large fields: `M ≤ 1 ≤ √h / √h₁`
    have hs1 : 0 < Real.sqrt h₁ := Real.sqrt_pos.mpr hh₁0
    have hratio : 1 ≤ 1 / Real.sqrt h₁ * Real.sqrt h := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hs1, one_mul]
      exact Real.sqrt_le_sqrt hgt.le
    calc tmg_mag d (pc d) h ≤ 1 := tmg_mag_le_one d (pc d) hh
      _ ≤ 1 / Real.sqrt h₁ * Real.sqrt h := hratio
      _ ≤ C * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg h)

/-- **`δ = 2` from the finite-triangle inequality** (`d ≥ 2`, triangle condition):
`log ℙ_{p_c}(|C| ≥ n) / log n → -1/2`. -/
theorem tba_delta_eq_two (hd : 2 ≤ d) (hP : tba_BA91Prop31 d) (hT : tri_TriangleCondition d) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbu_delta_eq_two_of_mag hd (tba_barskyAizenmanMag hd hP) hT

end Percolation

end StatMech
