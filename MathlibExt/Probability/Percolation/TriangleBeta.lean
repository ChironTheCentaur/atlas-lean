/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleDeltaMag
public import MathlibExt.Probability.Percolation.TriangleBALimit

/-!
# `β = 1` under the triangle condition

For Bernoulli bond percolation on `ℤ^d`, `d ≥ 2`, this file proves the Barsky–Aizenman (1991)
upper bound `θ(p) ≤ C (p - p_c)` near `p_c⁺` under the triangle condition `∇(p_c) < ∞`, and
hence discharges the named hypothesis `tbd_BarskyAizenmanTheorem`: `β = 1` follows from the
triangle condition alone.

## i. Overview

Barsky–Aizenman (1991), Section 4, obtain the bound on `θ` above `p_c` from the critical bound
`M(p_c, h) ≤ C √h` (their (4.1), here `tba_barskyAizenmanMag` with `tbz_BA91Prop31`) by an
extrapolation principle (Aizenman–Barsky 1987, Proposition 6.2(ii)), which rests only on the
first Aizenman–Barsky inequality `(1 - p) ∂M/∂p ≤ 2d M ∂M/∂h`.

Here that extrapolation is the line argument `tdm_mag_line_le` already used for the lower bound
`M(p_c, h) ≥ c √h`, run in the other direction. Fix `Δ > 0` small, put `a = (1 - p_c)/2`,
`s = 8 d C Δ / a`, `h₀ = s²`, `m = C s` and `K = 4 d m / a`. Then `K Δ = h₀ / 2`, and along the
line `h(q) = h₀ - K (q - p_c)` the magnetization stays `≤ m`, so

`θ(p_c + Δ) ≤ M(p_c + Δ, h₀ / 2) ≤ m = (8 d C² / a) Δ`.

The triangle condition enters only through `M(p_c, h) ≤ C √h`; no `p > p_c` version of BA91
(3.20) is needed.

## ii. Key results

- `tbe_theta_le` : `θ(p_c + Δ) ≤ (8 d C² / a) Δ` for `0 < Δ ≤ min a (a / (8 d C))`, given
  `M(p_c, h) ≤ C √h` on `(0, 1]`
- `tbe_theta_le_of_mag` : `tmg_BarskyAizenmanMag d → tbd_BarskyAizenmanTheorem d`, `d ≥ 2`
- `tbe_barskyAizenmanTheorem` : **`tbd_BarskyAizenmanTheorem d`** for `d ≥ 2`, no hypothesis
- `tbe_beta_eq_one` : **`β = 1`** under the triangle condition, `d ≥ 2`

## iii. Table of contents

- A. The extrapolation step
- B. `β = 1`

## iv. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, Proposition 4.1 and (4.6)–(4.7)
- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526, Proposition 6.2
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The extrapolation step -/

/-- **The extrapolation step.** Let `d ≥ 2`, `a = (1 - p_c)/2`, and suppose
`M(p_c, h) ≤ C √h` for `0 < h ≤ 1`. Then for `0 < Δ ≤ a` with `8 d C Δ ≤ a`,
`θ(p_c + Δ) ≤ (8 d C² / a) Δ`. -/
theorem tbe_theta_le (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C)
    (hM : ∀ h : ℝ, 0 < h → h ≤ 1 → tmg_mag d (pc d) h ≤ C * Real.sqrt h) {Δ : ℝ}
    (hΔ0 : 0 < Δ) (hΔa : Δ ≤ (1 - (pc d : ℝ)) / 2)
    (hΔC : 8 * d * C * Δ ≤ (1 - (pc d : ℝ)) / 2) :
    tbd_theta d (pc d + Δ) ≤ 8 * d * C ^ 2 / ((1 - (pc d : ℝ)) / 2) * Δ := by
  have hp0 : (0 : ℝ) ≤ pc d := NNReal.coe_nonneg _
  have hp1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (1 - (pc d : ℝ)) / 2 := ⟨_, rfl⟩
  rw [← ha_def] at hΔa hΔC ⊢
  have ha : 0 < a := by rw [ha_def]; linarith
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 8 * d * C * Δ / a := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs_def]; positivity
  have hs1 : s ≤ 1 := by rw [hs_def, div_le_one ha]; exact hΔC
  set h₀ : ℝ := s ^ 2 with hh0_def
  have hh0 : 0 < h₀ := by positivity
  have hh1 : h₀ ≤ 1 := by rw [hh0_def]; nlinarith
  have hsqrt : Real.sqrt h₀ = s := by rw [hh0_def]; exact Real.sqrt_sq hs0.le
  set m : ℝ := C * s with hm_def
  have hm0 : 0 < m := by positivity
  have hmM : tmg_mag d (pc d) h₀ ≤ m := by
    have := hM h₀ hh0 hh1; rwa [hsqrt] at this
  set K : ℝ := 4 * d * m / a with hK_def
  have hK : 0 < K := by positivity
  have hKa : K * a = 4 * d * m := by rw [hK_def]; field_simp
  have hKΔ : K * Δ = h₀ / 2 := by
    rw [hK_def, hm_def, hh0_def, hs_def]; field_simp; ring
  have hend : (pc d : ℝ) + Δ ≤ 1 - a := by rw [ha_def] at hΔa ⊢; linarith
  have hline := tdm_mag_line_le (d := d) hp0 ha hh0 hK hΔ0.le hend hKΔ.le hm0 hKa.ge hmM
  have hT1 : (pc d : ℝ) + Δ < 1 := by linarith
  have hθM : tbd_theta d (pc d + Δ) ≤ tmg_mag d (pc d + Δ) (h₀ - K * Δ) :=
    tmg_theta_le_mag hT1.le (by rw [hKΔ]; linarith)
  have hmeq : m = 8 * d * C ^ 2 / a * Δ := by
    rw [hm_def, hs_def]; field_simp
  linarith

/-- **The Barsky–Aizenman bound on `θ` from the critical magnetization bound.** For `d ≥ 2`,
`M(p_c, h) ≤ C √h` (`tmg_BarskyAizenmanMag`) implies `θ(p) ≤ C' (p - p_c)` near `p_c⁺`. -/
theorem tbe_theta_le_of_mag (hd : 2 ≤ d) (hM : tmg_BarskyAizenmanMag d) :
    tbd_BarskyAizenmanTheorem d := by
  intro hT
  obtain ⟨C, hC, hMC⟩ := hM hT
  have hp1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set a : ℝ := (1 - (pc d : ℝ)) / 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  set δ : ℝ := min a (a / (8 * d * C)) with hδ_def
  have hδ : 0 < δ := lt_min ha (by positivity)
  refine ⟨8 * d * C ^ 2 / a, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (pc d : ℝ) < pc d + δ by linarith)] with p hp
  have hΔ0 : 0 < p - pc d := sub_pos.mpr hp.1
  have hΔδ : p - pc d ≤ δ := by linarith [hp.2]
  have hΔa : p - pc d ≤ a := hΔδ.trans (min_le_left _ _)
  have hΔC : 8 * d * C * (p - pc d) ≤ a := by
    have h1 : p - pc d ≤ a / (8 * d * C) := hΔδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have := tbe_theta_le (d := d) hd hC hMC hΔ0 hΔa hΔC
  rwa [add_sub_cancel] at this

/-! ## B. `β = 1` -/

/-- **The Barsky–Aizenman theorem for `θ`, proved.** For `d ≥ 2`, the named hypothesis
`tbd_BarskyAizenmanTheorem d` holds: under the triangle condition, `θ(p) ≤ C (p - p_c)` near
`p_c⁺`. -/
theorem tbe_barskyAizenmanTheorem (hd : 2 ≤ d) : tbd_BarskyAizenmanTheorem d :=
  tbe_theta_le_of_mag hd (tba_barskyAizenmanMag hd (tbz_BA91Prop31 hd))

/-- **`β = 1` under the triangle condition.** For `d ≥ 2` and `∇(p_c) < ∞`,
`log θ(p) / log (p - p_c) → 1` as `p ↓ p_c`. No named hypothesis. -/
theorem tbe_beta_eq_one (hd : 2 ≤ d) (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tbd_theta d p) / Real.log (p - pc d)) (𝓝[>] (pc d : ℝ))
      (𝓝 1) :=
  tbd_beta_eq_one hd (tbe_barskyAizenmanTheorem hd) hT

end Percolation

end StatMech
