/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceBootstrapMu

/-!
# Lace expansion, part G3b rung 3c-3: the `f₃` improvement on the `μ_p` weight

Packet P37-G3b, rung 3c-3. P37-E1 (`LaceF3Improvement`) proved the `f₃` improvement from `Π̂`
bounds carrying the weight `1 - D̂(k)`. After the re-spec of the weighted diagram bounds to
`1 - μ_p D̂(k)` (rung 2), the `Π̂` inputs carry that weight instead (`lbm_abs_PiHat_sub_le`,
`lbm_abs_lap_PiHat_le`, `lbm_sq_odd_PiHat_le` with `W = lbm_W`). This file redoes the quotient
bound `lbf_core` on that weight and closes the high-dimensional bootstrap.

## The argument

Write `e_j = 1 - μ D_j` and `u_j = 1 - D_j`; `u_j ≤ 2 e_j` (`lbf_e_bounds`).

* Denominators (`lfm_den`): the cross term `m D (P₀₀ - P)` is now only `≥ -16x m e`, and
  `e ≤ (1 - μ) + (1 - D)`. The new `16x m (1 - μ)` is absorbed by `m (1 + P₀₀) ≤ 1` (the identity
  at `0`): the `(1 - μ)` coefficient drops from `15/16` to `2/3`, still enough for
  `b ≥ e/4` and `b ≥ (11/16) m u`.
* All differences go on the `e`-scale `S = 4(e_k² + 4 e_k e_0) ≥ u_k² + 4 u_k u_0`.
* The `μ` cosine split `e_k ≤ 2 e_{l±k} + 2 e_l` (`lfm_e_split`) follows from the SRW one.
* In the mixed terms `m S / b` is cancelled by `b ≥ e/4` (with `e/4` in place of `u`); the
  price is a larger scale `16 e_k`, so the constant grows from `500` to `4000`.

## Main results

* `lfm_core`: the quotient bound with `μ`-weighted `Π̂` hypotheses, constant `4000`.
* `lfm_abs_lap_tauHat_le`: `|Δ_k τ̂_p(l)| ≤ 4000 U_{μ_p}(k, l)` from `lbm_DiagAtMu`.
* `lfm_f3_le`: `f₃(p) ≤ 4000`.
* `lfm_laceInputMu`: `ltb_LaceInputMu d K` for `K ≥ 8000` from `lbc_BoxLimit`, `lzd_BoxTauLe`
  and the two `μ`-weighted `Prop`s.
* `lfm_triangleCondition`, `lfm_highDimPercolation`: the P37 target from `lbx_BoxConvergence`,
  `lbx_XSpaceIdentity`, `lzd_BoxTauLe` and `lz2_DiagramSumsNMu` alone; the weighted bubble
  `lz2_WeightedBubbleMu` is discharged by `lwm_weightedBubbleMu` (`d ≥ 32`,
  `A ≥ 288 + 256 K lwm_Q`).

## Scope

No new named `Prop`. `K ≥ 8000` (was `1000`); `A` depends on `K` through `lwm_weightedBubbleMu`,
which is harmless since `A` and `K` are fixed before `d` is chosen and `β_d = O(1/d)`.
-/

@[expose] public section

noncomputable section

namespace StatMech.Percolation

open StatMech.Lattice Filter Topology

variable {d : ℕ}

/-! ## A. Real algebra -/

/-- **Denominator lower bounds on the `μ` weight.** As `lbf_den`, with the `Π` difference bound
`|P₀₀ - P| ≤ 16x (1 - μ D)`: `b ≥ (1 - μ D)/4` and `b ≥ (11/16) m (1 - D)`. -/
theorem lfm_den {x m μ D P00 P : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 64) (hm0 : 0 ≤ m)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hD : |D| ≤ 1) (hP00 : |P00| ≤ 4 * x)
    (hd : |P00 - P| ≤ 16 * x * (1 - μ * D)) (hid : 1 - m * (1 + P00) = (1 + P00) * (1 - μ)) :
    (1 - μ * D) / 4 ≤ 1 - m * D * (1 + P) ∧
      11 / 16 * (m * (1 - D)) ≤ 1 - m * D * (1 + P) := by
  obtain ⟨hD1, hD2⟩ := abs_le.mp hD
  obtain ⟨hP1, hP2⟩ := abs_le.mp hP00
  have hv : 0 ≤ 1 - D := by linarith
  have h1μ : 0 ≤ 1 - μ := by linarith
  have hA0 : 15 / 16 ≤ 1 + P00 := by linarith
  have key : 1 - m * D * (1 + P) =
      (1 + P00) * (1 - μ) + m * ((1 + P00) * (1 - D) + D * (P00 - P)) := by linear_combination hid
  -- `1 - μ D ≤ (1 - μ) + (1 - D)`
  have he : 1 - μ * D ≤ (1 - μ) + (1 - D) := by nlinarith [mul_nonneg h1μ hv]
  have hDP : -(16 * x * ((1 - μ) + (1 - D))) ≤ D * (P00 - P) := by
    have : |D * (P00 - P)| ≤ 16 * x * ((1 - μ) + (1 - D)) := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hD).trans (hd.trans ?_)
      exact mul_le_mul_of_nonneg_left he (by positivity)
    exact (abs_le.mp this).1
  -- `m (1 + P₀₀) ≤ 1`, so `16 x m ≤ 4/15`
  have hmA : m * (1 + P00) ≤ 1 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + P00) h1μ]
  have hm1615 : m ≤ 16 / 15 := by nlinarith
  have hxm : 16 * x * m ≤ 4 / 15 := by nlinarith
  have hlow : 2 / 3 * (1 - μ) + 11 / 16 * (m * (1 - D)) ≤ 1 - m * D * (1 + P) := by
    rw [key]
    have h1 : (1 + P00) * (1 - μ) - 16 * x * m * (1 - μ) ≥ 2 / 3 * (1 - μ) := by
      have : (1 + P00) - 16 * x * m ≥ 2 / 3 := by linarith
      nlinarith
    have h2 : m * ((1 + P00) * (1 - D)) - 16 * x * m * (1 - D) ≥ 11 / 16 * (m * (1 - D)) := by
      have : (1 + P00) - 16 * x ≥ 11 / 16 := by linarith
      nlinarith [mul_nonneg hm0 hv]
    have h3 : m * (D * (P00 - P)) ≥ m * (-(16 * x * ((1 - μ) + (1 - D)))) :=
      mul_le_mul_of_nonneg_left hDP hm0
    nlinarith
  refine ⟨?_, by nlinarith [mul_nonneg h1μ (by norm_num : (0 : ℝ) ≤ 2 / 3)]⟩
  -- `m` is within `1/15` of `μ`
  have hmμ : (m - μ) * (1 + P00) = -P00 := by linear_combination -hid
  have hmμ' : μ - 1 / 15 ≤ m := by
    by_contra h
    push Not at h
    have : (μ - m) * (1 + P00) ≤ 4 * x := by nlinarith
    nlinarith
  have hmD : (μ - 1 / 15) * (1 - D) ≤ m * (1 - D) := mul_le_mul_of_nonneg_right hmμ' hv
  have eμ : 1 - μ * D = (1 - μ) + μ * (1 - D) := by ring
  rw [eμ]
  rcases le_or_gt μ (1 / 2) with hμ | hμ
  · nlinarith [mul_nonneg hμ0 hv]
  · nlinarith [mul_nonneg hμ0 hv]

/-- **`μ` cosine splitting** from the SRW one: `1 - μ D_k ≤ 2(1 - μ D_j) + 2(1 - μ D_0)`. -/
theorem lfm_e_split {μ Dk Dj D0 : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (h : 1 - Dk ≤ 2 * (1 - Dj) + 2 * (1 - D0)) :
    1 - μ * Dk ≤ 2 * (1 - μ * Dj) + 2 * (1 - μ * D0) := by
  nlinarith [mul_le_mul_of_nonneg_left h hμ0]

/-- `1 - D ≤ 2(1 - μ D)` for `0 ≤ μ ≤ 1`, `|D| ≤ 1`. -/
theorem lfm_one_sub_le {μ D : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hD : |D| ≤ 1) :
    1 - D ≤ 2 * (1 - μ * D) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hD
  rcases le_or_gt 0 D with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hμ1 h]
  · nlinarith

/-- `m (e/4) (1/b) ≤ 2` from `1/b ≤ 4/e`, `m ≤ 2`. -/
theorem lfm_mv {m e ib : ℝ} (hm : m ≤ 2) (he : 0 < e) (hib0 : 0 ≤ ib)
    (hib : ib ≤ 4 * (1 / e)) : m * (e / 4) * ib ≤ 2 := by
  have h1 : e * ib ≤ 4 := by
    have := mul_le_mul_of_nonneg_left hib he.le
    have e1 : e * (4 * (1 / e)) = 4 := by field_simp
    linarith
  have h2 : m * (e * ib) ≤ 2 * 4 := mul_le_mul hm h1 (by positivity) (by norm_num)
  have e2 : m * (e / 4) * ib = m * (e * ib) / 4 := by ring
  rw [e2]; linarith

/-- The scales of `lfm_core`: with `e_j = 1 - μ D_j`, `S = 4(e_k² + 4 e_k e_0)` dominates the
SRW scale, `S ≤ 10 (16 e_k)`, and `m S ≤ 16 e_k (2 m (e_j/4) + 6 m (e_0/4))` for `j = l ± k`. -/
theorem lfm_scales {μ m Dk D0 Dp Dm : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hDk : |Dk| ≤ 1)
    (hD0 : |D0| ≤ 1) (hDp : |Dp| ≤ 1) (hDm : |Dm| ≤ 1) (hm0 : 0 ≤ m)
    (hup : 1 - Dk ≤ 2 * (1 - Dp) + 2 * (1 - D0)) (hum : 1 - Dk ≤ 2 * (1 - Dm) + 2 * (1 - D0)) :
    (1 - Dk) ^ 2 + 4 * (1 - Dk) * (1 - D0) ≤
        4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0)) ∧
      (1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0) ≤
        4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0)) ∧
      4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0)) ≤ 10 * (16 * (1 - μ * Dk)) ∧
      m * (4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0))) ≤
        16 * (1 - μ * Dk) * (2 * (m * ((1 - μ * Dp) / 4)) + 6 * (m * ((1 - μ * D0) / 4))) ∧
      m * (4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0))) ≤
        16 * (1 - μ * Dk) * (2 * (m * ((1 - μ * Dm) / 4)) + 6 * (m * ((1 - μ * D0) / 4))) := by
  have hDk' := abs_le.mp hDk
  have hD0' := abs_le.mp hD0
  have hDp' := abs_le.mp hDp
  have hDm' := abs_le.mp hDm
  have ek0 : 0 ≤ 1 - μ * Dk := by nlinarith [mul_le_mul_of_nonneg_left hDk'.2 hμ0]
  have e00 : 0 ≤ 1 - μ * D0 := by nlinarith [mul_le_mul_of_nonneg_left hD0'.2 hμ0]
  have ek2 : 1 - μ * Dk ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hDk'.1 hμ0]
  have e02 : 1 - μ * D0 ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hD0'.1 hμ0]
  have huk : 1 - Dk ≤ 2 * (1 - μ * Dk) := lfm_one_sub_le hμ0 hμ1 hDk
  have hv0 : 1 - D0 ≤ 2 * (1 - μ * D0) := lfm_one_sub_le hμ0 hμ1 hD0
  have hu0 : 0 ≤ 1 - Dk := by linarith
  have hv00 : 0 ≤ 1 - D0 := by linarith
  have hepl := lfm_e_split hμ0 hμ1 hup
  have hemi := lfm_e_split hμ0 hμ1 hum
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 - Dk) ^ 2 ≤ (2 * (1 - μ * Dk)) ^ 2 := pow_le_pow_left₀ hu0 huk 2
    have h2 : (1 - Dk) * (1 - D0) ≤ (2 * (1 - μ * Dk)) * (2 * (1 - μ * D0)) :=
      mul_le_mul huk hv0 hv00 (by positivity)
    nlinarith
  · have : 0 ≤ (1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0) := by positivity
    linarith
  · have h1 := mul_le_mul_of_nonneg_left ek2 ek0
    have h2 := mul_le_mul_of_nonneg_left e02 ek0
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hepl ek0
    have h2 : 4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0)) ≤
        (1 - μ * Dk) * (8 * (1 - μ * Dp) + 24 * (1 - μ * D0)) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hm0
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hemi ek0
    have h2 : 4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0)) ≤
        (1 - μ * Dk) * (8 * (1 - μ * Dm) + 24 * (1 - μ * D0)) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hm0
    nlinarith

/-- **The quotient bound on the `μ` weight** (Slade, Lemma 5.7). As `lbf_core`, with the `Π`
hypotheses on `1 - μ D` (what `lbm_abs_PiHat_sub_le`, `lbm_abs_lap_PiHat_le` and
`lbm_sq_odd_PiHat_le` give with `W = lbm_W`): `|Δ_k τ(l)| ≤ 4000 U_μ(k, l)`. -/
theorem lfm_core {x m μ Dk D0 Dp Dm P00 P0 Pp Pm t0 tp tm : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 64) (hm0 : 0 ≤ m) (hm : m ≤ 2) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hDk : |Dk| ≤ 1) (hD0 : |D0| ≤ 1) (hDp : |Dp| ≤ 1) (hDm : |Dm| ≤ 1)
    (hP00 : |P00| ≤ 4 * x) (hP0 : |P0| ≤ 4 * x) (hPp : |Pp| ≤ 4 * x) (hPm : |Pm| ≤ 4 * x)
    (hd0 : |P00 - P0| ≤ 16 * x * (1 - μ * D0)) (hdp : |P00 - Pp| ≤ 16 * x * (1 - μ * Dp))
    (hdm : |P00 - Pm| ≤ 16 * x * (1 - μ * Dm))
    (hid : 1 - m * (1 + P00) = (1 + P00) * (1 - μ))
    (ht0 : t0 * (1 - m * D0 * (1 + P0)) = 1 + P0)
    (htp : tp * (1 - m * Dp * (1 + Pp)) = 1 + Pp)
    (htm : tm * (1 - m * Dm * (1 + Pm)) = 1 + Pm)
    (hDl : |Dp + Dm - 2 * D0| ≤ 2 * 1 * (1 - Dk))
    (hDq : (Dp - Dm) ^ 2 ≤ 16 * 1 ^ 2 * (1 - Dk) * (1 - D0))
    (hPl : |Pp + Pm - 2 * P0| ≤ 2 * (16 * x) * (1 - μ * Dk))
    (hPq : (Pp - Pm) ^ 2 ≤ 16 * (16 * x) ^ 2 * (1 - μ * Dk) * (1 - μ * D0))
    (hup : 1 - Dk ≤ 2 * (1 - Dp) + 2 * (1 - D0)) (hum : 1 - Dk ≤ 2 * (1 - Dm) + 2 * (1 - D0)) :
    |tp + tm - 2 * t0| ≤ 4000 * (16 * (1 - μ * Dk) * (1 / (1 - μ * Dm) * (1 / (1 - μ * D0)) +
      1 / (1 - μ * D0) * (1 / (1 - μ * Dp)) + 1 / (1 - μ * Dm) * (1 / (1 - μ * Dp)))) := by
  -- denominators
  obtain ⟨hb0e, hb0m⟩ := lfm_den hx0 hx hm0 hμ0 hμ1 hD0 hP00 hd0 hid
  obtain ⟨hbpe, hbpm⟩ := lfm_den hx0 hx hm0 hμ0 hμ1 hDp hP00 hdp hid
  obtain ⟨hbme, hbmm⟩ := lfm_den hx0 hx hm0 hμ0 hμ1 hDm hP00 hdm hid
  obtain ⟨he0, -, hie0, -⟩ := lbf_e_bounds hμ0 hμ1 hD0
  obtain ⟨hep, -, hiep, -⟩ := lbf_e_bounds hμ0 hμ1 hDp
  obtain ⟨hem, -, hiem, -⟩ := lbf_e_bounds hμ0 hμ1 hDm
  obtain ⟨hek, -, -, -⟩ := lbf_e_bounds hμ0 hμ1 hDk
  obtain ⟨hb0, hib00, hib0, -⟩ := lbf_inv_bounds he0 hb0e hb0m
  obtain ⟨hbp, hibp0, hibp, -⟩ := lbf_inv_bounds hep hbpe hbpm
  obtain ⟨hbm, hibm0, hibm, -⟩ := lbf_inv_bounds hem hbme hbmm
  have hmv0 := lfm_mv hm he0 hib00 hib0
  have hmvp := lfm_mv hm hep hibp0 hibp
  have hmvm := lfm_mv hm hem hibm0 hibm
  -- the `b` differences, `G = D (1 + P)`
  have hGp : (1 - m * Dp * (1 + Pp)) - (1 - m * D0 * (1 + P0)) =
      -m * ((1 + Pp) * (Dp - D0) + D0 * (Pp - P0)) := by ring
  have hGm : (1 - m * Dm * (1 + Pm)) - (1 - m * D0 * (1 + P0)) =
      -m * ((1 + Pm) * (Dm - D0) + D0 * (Pm - P0)) := by ring
  have hGl : (1 - m * Dp * (1 + Pp)) + (1 - m * Dm * (1 + Pm)) - 2 * (1 - m * D0 * (1 + P0)) =
      -m * (D0 * (Pp + Pm - 2 * P0) + (1 + P0) * (Dp + Dm - 2 * D0) +
        (Dp - D0) * (Pp - P0) + (Dm - D0) * (Pm - P0)) := by ring
  generalize 1 - m * D0 * (1 + P0) = b0 at *
  generalize 1 - m * Dp * (1 + Pp) = bp at *
  generalize 1 - m * Dm * (1 + Pm) = bm at *
  -- the quotient decomposition (Slade Lemma 5.7)
  have hdec : tp + tm - 2 * t0 =
      (Pp + Pm - 2 * P0) * (1 / b0) + (Pp - P0) * (b0 - bp) * (1 / b0) * (1 / bp) +
      (Pm - P0) * (b0 - bm) * (1 / b0) * (1 / bm) -
      (1 + P0) * (bp + bm - 2 * b0) * (1 / bp) * (1 / bm) -
      2 * (1 + P0) * (bp - b0) * (bm - b0) * (1 / b0) * (1 / bp) * (1 / bm) := by
    have e0 : t0 = (1 + P0) / b0 := by rw [eq_div_iff hb0.ne']; exact ht0
    have ep : tp = (1 + Pp) / bp := by rw [eq_div_iff hbp.ne']; exact htp
    have em : tm = (1 + Pm) / bm := by rw [eq_div_iff hbm.ne']; exact htm
    rw [e0, ep, em]
    field_simp
    ring
  -- scales: `S = 4 (e_k² + 4 e_k e_0)`, `U = 16 e_k`
  obtain ⟨hsS, hs'S, hS10, hmsp, hmsm⟩ := lfm_scales hμ0 hμ1.le hDk hD0 hDp hDm hm0 hup hum
  have hS0 : 0 ≤ 4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0)) := by positivity
  have hU0 : 0 ≤ 16 * (1 - μ * Dk) := by positivity
  set W := 16 * x with hW
  have hW0 : 0 ≤ W := by positivity
  have hW1 : W ≤ 1 / 4 := by rw [hW]; linarith
  have hPlU : |Pp + Pm - 2 * P0| ≤ 2 * W * (16 * (1 - μ * Dk)) :=
    hPl.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have huk := lfm_one_sub_le hμ0 hμ1.le hDk
  have hDlU : |Dp + Dm - 2 * D0| ≤ 2 * 1 * (16 * (1 - μ * Dk)) := hDl.trans (by linarith)
  have hUk : 16 * (1 - μ * Dk) ≤ 2 * (8 * (1 - μ * Dk)) := by linarith
  generalize hSdef : 4 * ((1 - μ * Dk) ^ 2 + 4 * (1 - μ * Dk) * (1 - μ * D0)) = S at *
  -- difference bounds
  obtain ⟨hDp2, hDm2, hDpm⟩ := lbf_diff_bounds (w := 1) hDl hDq
  obtain ⟨hPp2, hPm2, hPpm⟩ := lbf_diff_bounds (w := W) hPl hPq
  simp only [one_pow, mul_one, one_mul] at hDp2 hDm2 hDpm
  have hDp2' : (Dp - D0) ^ 2 ≤ 2 * S := hDp2.trans (by linarith)
  have hDm2' : (Dm - D0) ^ 2 ≤ 2 * S := hDm2.trans (by linarith)
  have hDpm' : |(Dp - D0) * (Dm - D0)| ≤ S := hDpm.trans hsS
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
  have hPp2' : (Pp - P0) ^ 2 ≤ 2 * W ^ 2 * S :=
    hPp2.trans (mul_le_mul_of_nonneg_left hs'S (by positivity))
  have hPm2' : (Pm - P0) ^ 2 ≤ 2 * W ^ 2 * S :=
    hPm2.trans (mul_le_mul_of_nonneg_left hs'S (by positivity))
  have hPpm' : |(Pp - P0) * (Pm - P0)| ≤ W ^ 2 * S :=
    hPpm.trans (mul_le_mul_of_nonneg_left hs'S hW2)
  have hDPp : |(Dp - D0) * (Pp - P0)| ≤ 2 * W * S := lbf_abs_mul_le hW0 hS0 hDp2' hPp2'
  have hDPm : |(Dm - D0) * (Pm - P0)| ≤ 2 * W * S := lbf_abs_mul_le hW0 hS0 hDm2' hPm2'
  have hDPpm : |(Dp - D0) * (Pm - P0)| ≤ 2 * W * S := lbf_abs_mul_le hW0 hS0 hDp2' hPm2'
  have hDPmp : |(Dm - D0) * (Pp - P0)| ≤ 2 * W * S := lbf_abs_mul_le hW0 hS0 hDm2' hPp2'
  have hA : ∀ P : ℝ, |P| ≤ 4 * x → |1 + P| ≤ 17 / 16 := fun P hP => by
    rw [abs_le] at hP ⊢; constructor <;> linarith
  have hA0 := hA P0 hP0
  have hAp := hA Pp hPp
  have hAm := hA Pm hPm
  have hXp := lbf_PX hW0 hW1 hS0 hD0 hAp hDPp hPp2'
  have hXm := lbf_PX hW0 hW1 hS0 hD0 hAm hDPm hPm2'
  have hXX := lbf_XX hW0 hW1 hS0 hD0 hAp hAm hDpm' hDPpm hDPmp hPpm'
  have hZ := lbf_Z hW0 hW1 hS0 hU0 hS10 hD0 hA0 hPlU hDlU hDPp hDPm
  rw [hdec]
  refine (lbf_assemble hx hm0 hm hU0 hS0 hUk hA0 hPlU (by rw [hGp]) (by rw [hGm])
    (by rw [hGl]) hXp hXm hXX hZ hmsp hmsm hmv0 hmvp hmvm hib00 hibp0 hibm0 hib0 hibp hibm
    hie0 hiep hiem).trans (le_of_eq ?_)
  ring

/-! ## B. The `f₃` improvement on the `μ` weight -/

section Improvement

variable {K A : ℝ}

/-- **`|Δ_k τ̂_p(l)| ≤ 4000 U_{μ_p}(k, l)`** from the box limit and the `μ`-weighted diagram
bounds at `p`, once `A β_d ≤ 1/64` and `2dp ≤ 2`. -/
theorem lfm_abs_lap_tauHat_le (hd : 0 < d) (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2)
    (hDp : lbm_DiagAtMu d p A) (k l : Fin d → ℝ) :
    |lsb_lap (fun l => (htc_tauHat d p l).re) k l| ≤ 4000 * lsb_U (lsb_mu d p) k l := by
  have hx0 : 0 ≤ A * lbc_beta d := mul_nonneg hA (lbc_beta_nonneg hd)
  have hx2 : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  have hid := (hL p hp0 hp).2 (fun N => (lbm_PiHatN_bounds hDp N).1)
    (lbm_summable_PiN hDp hx0 hx2)
  obtain ⟨hμ0, hμ1⟩ := lsb_mu_facts hd hp0 hp
  have hχ := tri_chi_pos hd hp0 hp
  have hμlt : lsb_mu d p < 1 := by
    have : 0 < 1 / tri_chi d p := by positivity
    linarith
  have hm0 : 0 ≤ 2 * (d : ℝ) * p := by positivity
  have hm : 2 * (d : ℝ) * p ≤ 2 := h1
  have hP := lbm_abs_PiHat_le hDp hx0 hx2
  have hW0 := lbm_W_nonneg hd hp0 hp
  have hPd : ∀ j, |lbc_PiHat d p 0 - lbc_PiHat d p j| ≤
      16 * (A * lbc_beta d) * (1 - lsb_mu d p * htc_Dhat j) := fun j =>
    lbm_abs_PiHat_sub_le hDp hx0 hx2 j (hW0 j)
  have h0 : 1 - 2 * (d : ℝ) * p * (1 + lbc_PiHat d p 0) =
      (1 + lbc_PiHat d p 0) * (1 - lsb_mu d p) := by
    have := hid 0
    rw [htc_tauHat_zero_re, htc_Dhat_zero hd, mul_one] at this
    exact lbm_one_sub_mA0 hd hp0 hp this
  obtain ⟨hup, hum⟩ := lbf_one_sub_Dhat_split hd k l
  have hDl := lbf_abs_lap_Dhat_le hd k l
  have hPl : |lsb_lap (lbc_PiHat d p) k l| ≤
      2 * (16 * (A * lbc_beta d)) * (1 - lsb_mu d p * htc_Dhat k) :=
    lbm_abs_lap_PiHat_le hDp hx0 hx2 k l (hW0 k)
  have hPq : (lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k)) ^ 2 ≤
      16 * (16 * (A * lbc_beta d)) ^ 2 * (1 - lsb_mu d p * htc_Dhat k) *
        (1 - lsb_mu d p * htc_Dhat l) :=
    lbm_sq_odd_PiHat_le hDp hx0 hx2 k l (hW0 k) (hW0 l)
  unfold lsb_lap at hDl hPl ⊢
  unfold lsb_U lsb_Chat
  exact lfm_core hx0 hsmall hm0 hm hμ0 hμlt (lsb_abs_Dhat_le hd k) (lsb_abs_Dhat_le hd l)
    (lsb_abs_Dhat_le hd (l + k)) (lsb_abs_Dhat_le hd (l - k)) (hP 0) (hP l) (hP (l + k))
    (hP (l - k)) (hPd l) (hPd (l + k)) (hPd (l - k)) h0 (hid l) (hid (l + k)) (hid (l - k))
    hDl (lbf_sq_odd_Dhat_le hd k l) hPl hPq hup hum

/-- **`f₃(p) ≤ 4000`** from the box limit and the `μ`-weighted diagram bounds at `p`. -/
theorem lfm_f3_le (hd : 0 < d) (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2)
    (hDp : lbm_DiagAtMu d p A) : lsb_f3 d p ≤ 4000 := by
  have hχ := tri_chi_pos hd hp0 hp
  refine ciSup_le fun kl => ?_
  have hU := lsb_U_ge hd hp0 hp (c := 1 / tri_chi d p) (by positivity) le_rfl kl.1 kl.2
  have hU0 : 0 < lsb_U (lsb_mu d p) kl.1 kl.2 := lt_of_lt_of_le (by positivity) hU
  unfold lsb_g3
  rw [div_le_iff₀ hU0]
  exact lfm_abs_lap_tauHat_le hd hA hsmall hL hp0 hp h1 hDp kl.1 kl.2

/-- **The lace input on the `μ` weight**, `ltb_LaceInputMu d K`, from `lbc_BoxLimit`,
`lzd_BoxTauLe` and the two `μ`-weighted `Prop`s, once `d ≥ 16`, `A ≥ 256`, `A β_d ≤ 1/64` and
`K ≥ 8000` (the `f₃` improvement is `lfm_f3_le`). -/
theorem lfm_laceInputMu (hd : 16 ≤ d) (hA : 256 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hK : 8000 ≤ K) (hL : lbc_BoxLimit d) (hT : lzd_BoxTauLe d)
    (hWB : lz2_WeightedBubbleMu d K A) (hDN : lz2_DiagramSumsNMu d K A) :
    ltb_LaceInputMu d K := by
  have hd0 : 0 < d := by omega
  have hA0 : 0 ≤ A := by linarith
  have hx0 : 0 ≤ A * lbc_beta d := mul_nonneg hA0 (lbc_beta_nonneg hd0)
  have hx : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  refine ⟨lbc_PiHat d, fun p hp0 hp h1 h2 h3 => ?_⟩
  have hDp := lbm_diagAtMu hd hA hL hT hWB hDN hp0 hp h1 h2 h3
  refine ⟨(hL p hp0 hp).2 (fun N => (lbm_PiHatN_bounds hDp N).1) (lbm_summable_PiN hDp hx0 hx),
    fun k => lbm_PiHat_bounds_mu hd0 hDp hp0 hp hx0 hsmall k, ?_⟩
  exact (lfm_f3_le hd0 hA0 hsmall hL hp0 hp h1 hDp).trans (by linarith)

/-! ## C. Assembly -/

/-- **The P37 target on the `μ` weight.** If, for one `K ≥ 8000` and one
`A ≥ 288 + 256 K lwm_Q`, `lbc_BoxLimit d`, `lzd_BoxTauLe d` and `lz2_DiagramSumsNMu d K A` hold
for all `d ≥ d₀`, then `∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d`. The weighted bubble
`lz2_WeightedBubbleMu` is discharged by `lwm_weightedBubbleMu`. -/
theorem lfm_triangleCondition (hK : 8000 ≤ K) (hA : 288 + 256 * K * lwm_Q ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lzd_BoxTauLe d ∧ lz2_DiagramSumsNMu d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  have hKQ : 0 ≤ 256 * K * lwm_Q := mul_nonneg (by linarith) lwm_Q_nonneg
  have hA256 : 256 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  set C := lsb_C 1 2 + lsb_C 1 3
  refine ⟨max d₀ (max 32 ⌈64 * A * C⌉₊), fun d hd => ?_⟩
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have h32 : 32 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hceil : ⌈64 * A * C⌉₊ ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAC : 64 * A * C ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  obtain ⟨hL, hT, hS⟩ := h d hd₀
  have hsmall : A * lbc_beta d ≤ 1 / 64 := by
    have hb := lbc_beta_le (show 24 ≤ d by omega)
    calc A * lbc_beta d ≤ A * (C / d) := mul_le_mul_of_nonneg_left hb hA0
      _ = A * C / d := by ring
      _ ≤ 1 / 64 := by rw [div_le_iff₀ hdpos]; linarith
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by norm_num) hK
  exact htc_triangleCondition_of_fourierIR (by omega)
    (lbm_fourierIR (by omega) hK0
      (lfm_laceInputMu (by omega) hA256 hsmall hK hL hT (lwm_weightedBubbleMu h32 hA) hS))

/-- **The lace `Prop`s on the `μ` weight**: box convergence, the `x`-space identity, the box
`τ` comparison and the `μ`-weighted `N`-step diagram sums. -/
def lfm_LacePropsMu (d : ℕ) (K A : ℝ) : Prop :=
  lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lzd_BoxTauLe d ∧ lz2_DiagramSumsNMu d K A

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from
the `μ`-weighted lace `Prop`s**: `γ = 1`, `β = 1`, `δ = 2`, `θ(p_c) = 0` and `Δ = 2`, for one
`K ≥ 8000` and one `A ≥ 288 + 256 K lwm_Q`. -/
theorem lfm_highDimPercolation (hK : 8000 ≤ K) (hA : 288 + 256 * K * lwm_Q ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lfm_LacePropsMu d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d := by
  obtain ⟨d₁, h₁⟩ := lfm_triangleCondition hK hA (d₀ := max d₀ 1) fun d hd => by
    obtain ⟨hC, hX, hT, hS⟩ := h d (le_trans (le_max_left _ _) hd)
    exact ⟨lbx_boxLimit (by omega) hC hX, hT, hS⟩
  refine ⟨max d₁ 2, fun d hd => ?_⟩
  exact hdp_meanFieldExponents_of_triangle (le_trans (le_max_right _ _) hd)
    (h₁ d (le_trans (le_max_left _ _) hd))

end Improvement

end StatMech.Percolation
