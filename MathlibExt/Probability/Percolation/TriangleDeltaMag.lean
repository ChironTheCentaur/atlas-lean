/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleMagnetizationBox
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Aizenman–Barsky lower bound `M(p_c, h) ≥ c √h`

For Bernoulli bond percolation on `ℤ^d`, `d ≥ 2`, this file proves, with no hypotheses, the
mean-field lower bound on the critical magnetization

`M(p_c, h)² ≥ c_d h` for `0 < h ≤ 1`, i.e. `M(p_c, h) ≥ c √h` (`δ ≥ 2` in magnetization form),

from the first Aizenman–Barsky inequality on boxes (`tmb_deriv_magBox_le`) and the linear lower
bound `θ(p) ≥ p - p_c` above `p_c` (`tbd_theta_ge_sub`).

## i. Overview

Write `m = M(p_c, h₀)`, `a = (1 - p_c)/2` and `K = 4 d m / a`, and follow the line
`h(s) = h₀ - K (s - p_c)` for `s ∈ [p_c, p_c + Δ]`, `Δ = min (h₀ / 2K) a`. Along it
`d/ds M_n(s, h(s)) = ∂_t M_n - K H_n ≤ (2d M / (1 - s) - K) H_n`, which is `≤ 0` as long as
`M(s, h(s)) ≤ 2m`. That a priori bound is propagated in finitely many short steps: on each step
`M` grows by at most `m` (Lipschitz bound in `t`, `tdm_mag_sub_le`, and monotonicity in `h`), so
the box magnetization does not increase and, in the limit, `M(s, h(s)) ≤ m` again at the next
grid point. At the end `Δ ≤ θ(p_c + Δ) ≤ M(p_c + Δ, h(p_c + Δ)) ≤ m`, and `Δ = h₀ a / (8 d m)`
gives `m² ≥ a h₀ / (8 d)`.

## ii. Key results

- `tdm_mul_magBoxH_le` : `h H_n ≤ 1`
- `tdm_mag_sub_le` : `M(y, h) - M(x, h) ≤ 2d / (a h) · (y - x)` for `0 ≤ x ≤ y ≤ 1 - a`
- `tdm_mag_mono_field` : `M(t, ·)` is monotone on `(0, ∞)`
- `tdm_hasDerivAt_curve` : the derivative of `M_n` along a line `h = c - K t`
- `tdm_magBox_curve_le` : `M_n` does not increase along such a line while `2 d M ≤ K (1 - t)`
- `tdm_mag_line_le` : the grid argument along the line `h(s) = h₀ - K (s - p)`
- `tdm_mag_pc_sq_ge` : **`min ((1 - p_c)/(16 d)) ((1 - p_c)²/4) · h ≤ M(p_c, h)²`**, `d ≥ 2`
- `tdm_mag_pc_ge_sqrt` : `∃ c > 0, ∀ h ∈ (0, 1], c √h ≤ M(p_c, h)`
- `tdm_mag_le_tailSum` : `M(p, 1/N) ≤ (2/N) 𝔼_p[|C(0)| ∧ N]`
- `tdm_tailSum_pc_ge` : `∃ c > 0, ∀ N ≥ 1, c √N ≤ 𝔼_{p_c}[|C(0)| ∧ N]`

The pointwise tail bound `ℙ_{p_c}(|C(0)| ≥ n) ≥ c / √n` (`tbd_AizenmanBarskyTail`) is not
derived here: a lower bound on `M` controls the truncated mean `𝔼[|C| ∧ N]`, not each tail.

## iii. Table of contents

- A. Bounds on the box derivatives
- B. Lipschitz and monotonicity bounds for `M`
- C. The box magnetization along a line
- D. The critical lower bound
- E. The truncated mean at `p_c`

## iv. References

- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Section 5.1
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Bounds on the box derivatives -/

/-- The `t`-derivative of the box magnetization given by Russo's formula. -/
noncomputable def tdm_dt (d n : ℕ) (t h : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (boxFinset d n).card, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
    ∑ e : ↥(edgesWithinFinset (boxFinset d n)),
      pivotalProb t ((edgesWithinFinset (boxFinset d n)).restrict ''
        tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1)) e

theorem tdm_hasDerivAt_t (n : ℕ) (t h : ℝ) :
    HasDerivAt (fun t => tmb_magBox d n t h) (tdm_dt d n t h) t :=
  tmb_hasDerivAt_magBox n t h

theorem tdm_dt_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    0 ≤ tdm_dt d n t h :=
  Finset.sum_nonneg fun k _ => mul_nonneg (tmg_weight_nonneg hh k)
    (Finset.sum_nonneg fun _ _ => pivotalProb_nonneg ht0 ht1 _ _)

theorem tdm_magBoxH_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) (h : ℝ) :
    0 ≤ tmb_magBoxH d n t h := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tmb_magBoxH_eq ht0 ht' n h]
  exact Finset.sum_nonneg fun K _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Real.exp_pos _).le _)) measureReal_nonneg

/-- `h k e^{-hk} ≤ 1 - e^{-hk}`. -/
theorem tdm_mul_pow_le (h : ℝ) (k : ℕ) :
    h * (k * Real.exp (-h) ^ k) ≤ 1 - Real.exp (-h) ^ k := by
  rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg]
  have hE := Real.exp_pos (k * h)
  have h1 := Real.add_one_le_exp (k * h)
  have hx : 0 < (Real.exp (k * h))⁻¹ := inv_pos.mpr hE
  have hkey : (k * h + 1) * (Real.exp (k * h))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hE]; exact h1
  nlinarith

/-- **`h H_n ≤ 1`.** Termwise `h |K| e^{-h|K|} ≤ 1 - e^{-h|K|}`, so `h H_n ≤ M_n ≤ M ≤ 1`. -/
theorem tdm_mul_magBoxH_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    h * tmb_magBoxH d n t h ≤ 1 := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  calc h * tmb_magBoxH d n t h ≤ tmb_magBox d n t h := by
        rw [tmb_magBoxH_eq ht0 ht' n h, tmb_magBox_eq_cluster ht0 ht' n h, Finset.mul_sum]
        refine Finset.sum_le_sum fun K _ => ?_
        rw [show ∀ x y z : ℝ, h * (x * y * z) = h * (x * y) * z by intros; ring]
        exact mul_le_mul_of_nonneg_right (tdm_mul_pow_le h K.card) measureReal_nonneg
    _ ≤ tmg_mag d t h := tmb_magBox_le_mag ht0 ht1 hh n
    _ ≤ 1 := tmg_mag_le_one d t hh

/-- **The `t`-derivative is bounded.** For `0 ≤ t ≤ 1 - a`, `∂M_n/∂t ≤ 2d / (a h)`. -/
theorem tdm_dt_le {a : ℝ} (ha : 0 < a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 - a) {h : ℝ}
    (hh : 0 < h) (n : ℕ) : tdm_dt d n t h ≤ 2 * d / (a * h) := by
  have ht1' : t ≤ 1 := by linarith
  have hD : (1 - t) * tdm_dt d n t h ≤ 2 * d * tmg_mag d t h * tmb_magBoxH d n t h :=
    tmb_deriv_magBox_le ht0 ht1' hh n
  have hH0 := tdm_magBoxH_nonneg (d := d) ht0 ht1' n h
  have hHh := tdm_mul_magBoxH_le (d := d) ht0 ht1' hh n
  have hM1 := tmg_mag_le_one d t hh
  have hD0 := tdm_dt_nonneg (d := d) ht0 ht1' hh n
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  have h2 : 2 * d * tmg_mag d t h * tmb_magBoxH d n t h ≤ 2 * d * tmb_magBoxH d n t h := by
    nlinarith [mul_le_mul_of_nonneg_right hM1 (mul_nonneg hd hH0)]
  have ha' : a * tdm_dt d n t h ≤ (1 - t) * tdm_dt d n t h :=
    mul_le_mul_of_nonneg_right (by linarith) hD0
  rw [le_div_iff₀ (mul_pos ha hh)]
  calc tdm_dt d n t h * (a * h) = a * tdm_dt d n t h * h := by ring
    _ ≤ 2 * d * tmb_magBoxH d n t h * h := mul_le_mul_of_nonneg_right (by linarith) hh.le
    _ = 2 * d * (h * tmb_magBoxH d n t h) := by ring
    _ ≤ 2 * d * 1 := mul_le_mul_of_nonneg_left hHh hd
    _ = 2 * d := mul_one _

/-! ## B. Lipschitz and monotonicity bounds for `M` -/

/-- **Lipschitz bound in `t` on the box.** -/
theorem tdm_magBox_sub_le {a : ℝ} (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1 - a) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    tmb_magBox d n y h - tmb_magBox d n x h ≤ 2 * d / (a * h) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => tmb_magBox d n t h)
    (fun t => tdm_dt d n t h) hlt
    (fun t _ => (tdm_hasDerivAt_t n t h).continuousAt.continuousWithinAt)
    (fun t _ => tdm_hasDerivAt_t n t h)
  have hb := tdm_dt_le (d := d) ha (hx.trans hc.1.le) (hc.2.le.trans hy) hh n
  rw [hcd, div_le_iff₀ (sub_pos.mpr hlt)] at hb
  exact hb

/-- **Lipschitz bound in `t`.** For `0 ≤ x ≤ y ≤ 1 - a` and `h > 0`,
`M(y, h) - M(x, h) ≤ 2d / (a h) · (y - x)`. -/
theorem tdm_mag_sub_le {a : ℝ} (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1 - a) {h : ℝ} (hh : 0 < h) :
    tmg_mag d y h - tmg_mag d x h ≤ 2 * d / (a * h) * (y - x) := by
  have hy1 : y ≤ 1 := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hlim := (tmb_tendsto_magBox (d := d) (hx.trans hxy) hy1 hh).sub
    (tmb_tendsto_magBox (d := d) hx hx1 hh)
  exact le_of_tendsto' hlim fun n => tdm_magBox_sub_le ha hx hxy hy hh n

/-- `M_n(t, ·)` is monotone. -/
theorem tdm_magBox_mono_field {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂)
    (n : ℕ) : tmb_magBox d n t h₁ ≤ tmb_magBox d n t h₂ := by
  rcases hh.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope (fun h => tmb_magBox d n t h)
    (fun h => tmb_magBoxH d n t h) hlt
    (fun h _ => (tmb_hasDerivAt_magBox_field ht0 ht1 n h).continuousAt.continuousWithinAt)
    (fun h _ => tmb_hasDerivAt_magBox_field ht0 ht1 n h)
  have h0 := tdm_magBoxH_nonneg (d := d) ht0 ht1 n c
  rw [hcd, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at h0
  linarith

/-- **`M(t, ·)` is monotone** on `(0, ∞)`. -/
theorem tdm_mag_mono_field {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh : h₁ ≤ h₂) : tmg_mag d t h₁ ≤ tmg_mag d t h₂ :=
  le_of_tendsto_of_tendsto' (tmb_tendsto_magBox (d := d) ht0 ht1 hh₁)
    (tmb_tendsto_magBox (d := d) ht0 ht1 (hh₁.trans_le hh))
    fun n => tdm_magBox_mono_field ht0 ht1 hh n

/-! ## C. The box magnetization along a line -/

/-- The field derivative of a ghost weight. -/
theorem tdm_hasDerivAt_weight (k : ℕ) (h : ℝ) :
    HasDerivAt (fun h : ℝ => (1 - Real.exp (-h)) * Real.exp (-h) ^ k)
      (Real.exp (-h) * Real.exp (-h) ^ k -
        (1 - Real.exp (-h)) * (k * Real.exp (-h) ^ (k - 1) * Real.exp (-h))) h := by
  have hexp : HasDerivAt (fun h : ℝ => Real.exp (-h)) (-Real.exp (-h)) h := by
    simpa using HasDerivAt.exp (hasDerivAt_neg h)
  convert (hexp.const_sub 1).mul (hexp.fun_pow k) using 1
  rcases k with _ | j
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- **The derivative along a line.** For `t ∈ [0, 1]`,
`d/ds M_n(s, c - K s) = ∂_t M_n(t, c - K t) - K H_n(t, c - K t)` at `s = t`. -/
theorem tdm_hasDerivAt_curve {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) (c K : ℝ) :
    HasDerivAt (fun s => tmb_magBox d n s (c - K * s))
      (tdm_dt d n t (c - K * t) - K * tmb_magBoxH d n t (c - K * t)) t := by
  set N := (boxFinset d n).card
  set F := edgesWithinFinset (boxFinset d n)
  set b : ℕ → ℝ → ℝ := fun k s =>
    prob s (F.restrict '' tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1))
  set b' : ℕ → ℝ → ℝ := fun k s => ∑ e : ↥F,
    pivotalProb s (F.restrict '' tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1)) e
  have hb : ∀ k s, HasDerivAt (b k) (b' k s) s := fun k s =>
    hasDerivAt_realProb_cylinder_pivotal _ (tmb_tailEvent_isIncreasing _ _) _ s
  set w : ℕ → ℝ → ℝ := fun k h => (1 - Real.exp (-h)) * Real.exp (-h) ^ k
  set w' : ℕ → ℝ → ℝ := fun k h => Real.exp (-h) * Real.exp (-h) ^ k -
    (1 - Real.exp (-h)) * (k * Real.exp (-h) ^ (k - 1) * Real.exp (-h))
  have hw : ∀ k h, HasDerivAt (w k) (w' k h) h := tdm_hasDerivAt_weight
  have hH : ∑ k ∈ Finset.range N, w' k (c - K * t) * b k t =
      tmb_magBoxH d n t (c - K * t) := by
    have h1 : HasDerivAt (fun h => ∑ k ∈ Finset.range N, w k h * b k t)
        (∑ k ∈ Finset.range N, w' k (c - K * t) * b k t) (c - K * t) :=
      HasDerivAt.fun_sum fun k _ => (hw k _).mul_const _
    exact h1.unique (tmb_hasDerivAt_magBox_field ht0 ht1 n _)
  have hlin : HasDerivAt (fun s : ℝ => c - K * s) (-K) t := by
    simpa using ((hasDerivAt_id t).const_mul K).const_sub c
  have hsum : HasDerivAt (fun s => ∑ k ∈ Finset.range N, w k (c - K * s) * b k s)
      (∑ k ∈ Finset.range N, (w' k (c - K * t) * (-K) * b k t + w k (c - K * t) * b' k t)) t :=
    HasDerivAt.fun_sum fun k _ => ((hw k _).comp t hlin).mul (hb k t)
  convert hsum using 1
  · rfl
  rw [Finset.sum_add_distrib, ← hH, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Monotonicity along a line.** If `0 ≤ x ≤ y < 1` and along `[x, y]` the line
`h(s) = c - K s` stays positive with `2 d M(s, h(s)) ≤ K (1 - s)`, then
`M_n(y, h(y)) ≤ M_n(x, h(x))`. -/
theorem tdm_magBox_curve_le {x y c K : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hK : ∀ s ∈ Icc x y, 0 < c - K * s ∧ 2 * d * tmg_mag d s (c - K * s) ≤ K * (1 - s))
    (n : ℕ) : tmb_magBox d n y (c - K * y) ≤ tmb_magBox d n x (c - K * x) := by
  have hanti : AntitoneOn (fun s => tmb_magBox d n s (c - K * s)) (Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
    · exact fun s hs => (tdm_hasDerivAt_curve (d := d) (hx.trans hs.1) (hs.2.trans hy.le) n c
        K).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun s hs => (tdm_hasDerivAt_curve (d := d) (hx.trans hs.1.le)
        (hs.2.le.trans hy.le) n c K).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := hx.trans hs.1.le
      have hs1 : s < 1 := hs.2.trans_le hy.le
      rw [(tdm_hasDerivAt_curve (d := d) hs0 hs1.le n c K).deriv]
      obtain ⟨hpos, hMK⟩ := hK s (Ioo_subset_Icc_self hs)
      have hD : (1 - s) * tdm_dt d n s (c - K * s) ≤
          2 * d * tmg_mag d s (c - K * s) * tmb_magBoxH d n s (c - K * s) :=
        tmb_deriv_magBox_le hs0 hs1.le hpos n
      have hH0 := tdm_magBoxH_nonneg (d := d) hs0 hs1.le n (c - K * s)
      have hprod := mul_le_mul_of_nonneg_right hMK hH0
      by_contra hc
      push Not at hc
      have := mul_pos (sub_pos.mpr hs1) hc
      nlinarith
  exact hanti (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

/-! ## D. The critical lower bound -/

/-- `ℙ_p(|C(0)| ≥ 1) = 1`. -/
theorem tdm_tail_one {p : ℝ} (hp1 : p ≤ 1) : tbd_tail d p 1 = 1 := by
  have h : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  unfold tbd_tail
  simp only [h, ↓reduceDIte]
  have hset : {ω : ConfigSpace (Sym2 (Site d)) | ((1 : ℕ) : ℕ∞) ≤
      (cluster d ω (origin d)).encard} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_one]
    exact Set.one_le_encard_iff_nonempty.mpr ⟨origin d, self_mem_cluster ω (origin d)⟩
  rw [hset]
  simp

/-- The magnetization is positive: `M(p, h) ≥ 1 - e^{-h} > 0`. -/
theorem tdm_mag_pos {p : ℝ} (hp1 : p ≤ 1) {h : ℝ} (hh : 0 < h) : 0 < tmg_mag d p h := by
  have h1 := tmg_tail_le_mag (d := d) p hh 1
  rw [tdm_tail_one hp1, pow_one, mul_one] at h1
  have : Real.exp (-h) < 1 := tmg_exp_neg_lt_one hh
  linarith

/-- **The line argument.** Let `0 ≤ p`, `0 < a`, `p + Δ ≤ 1 - a`, `0 < K`, `K Δ ≤ h₀ / 2` and
`4 d m ≤ K a` with `M(p, h₀) ≤ m`. Along the line `h(s) = h₀ - K (s - p)` the magnetization does
not exceed `m` at `s = p + Δ`. The a priori bound `M ≤ 2m` is propagated over a grid of `N` steps,
each short enough that `M` grows by at most `m` on it. -/
theorem tdm_mag_line_le {p a h₀ K Δ m : ℝ} (hp0 : 0 ≤ p) (ha : 0 < a) (hh0 : 0 < h₀)
    (hK : 0 < K) (hΔ0 : 0 ≤ Δ) (hend : p + Δ ≤ 1 - a) (hKΔ : K * Δ ≤ h₀ / 2) (hm0 : 0 < m)
    (hKm : 4 * d * m ≤ K * a) (hm : tmg_mag d p h₀ ≤ m) :
    tmg_mag d (p + Δ) (h₀ - K * Δ) ≤ m := by
  set c : ℝ := h₀ + K * p with hc_def
  set L : ℝ := 4 * d / (a * h₀) with hL_def
  have hL : 0 ≤ L := by positivity
  set N : ℕ := ⌈L * Δ / m⌉₊ + 1 with hN_def
  have hNpos : (0 : ℝ) < N := by positivity
  set δ : ℝ := Δ / N with hδ_def
  have hδ0 : 0 ≤ δ := by positivity
  have hLδ : L * δ ≤ m := by
    have hceil : L * Δ / m ≤ N := by
      rw [hN_def]; push_cast
      linarith [Nat.le_ceil (L * Δ / m)]
    rw [div_le_iff₀ hm0] at hceil
    rw [hδ_def, mul_div_assoc', div_le_iff₀ hNpos]
    linarith
  have hNδ : (N : ℝ) * δ = Δ := by rw [hδ_def]; field_simp
  have hline : ∀ s, p ≤ s → s ≤ p + Δ → h₀ / 2 ≤ c - K * s := by
    intro s hs1 hs2
    have : K * (s - p) ≤ K * Δ := mul_le_mul_of_nonneg_left (by linarith) hK.le
    rw [hc_def]; nlinarith
  have key : ∀ j : ℕ, j ≤ N → tmg_mag d (p + j * δ) (c - K * (p + j * δ)) ≤ m := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_mul, add_zero, hc_def, add_sub_cancel_right] using hm
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      set x := p + j * δ with hx_def
      set y := p + ((j + 1 : ℕ) : ℝ) * δ with hy_def
      have hjδ : (j : ℝ) * δ ≥ 0 := by positivity
      have hyx : y = x + δ := by rw [hy_def, hx_def]; push_cast; ring
      have hy_le : y ≤ p + Δ := by
        rw [hy_def, ← hNδ]
        have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
        nlinarith
      have hpx : p ≤ x := by rw [hx_def]; linarith
      have hxy : x ≤ y := by rw [hyx]; linarith
      have hx0 : 0 ≤ x := hp0.trans hpx
      have hy1 : y < 1 := by linarith
      have hhx : h₀ / 2 ≤ c - K * x := hline x hpx (hxy.trans hy_le)
      have hhy : h₀ / 2 ≤ c - K * y := hline y (hpx.trans hxy) hy_le
      have hbound : ∀ s ∈ Icc x y,
          0 < c - K * s ∧ 2 * d * tmg_mag d s (c - K * s) ≤ K * (1 - s) := by
        intro s hs
        have hs_line : h₀ / 2 ≤ c - K * s := hline s (hpx.trans hs.1) (hs.2.trans hy_le)
        have hspos : 0 < c - K * s := by linarith
        refine ⟨hspos, ?_⟩
        have hs1 : s ≤ 1 - a := hs.2.trans (hy_le.trans hend)
        have hKsx : K * x ≤ K * s := mul_le_mul_of_nonneg_left hs.1 hK.le
        have hmono : tmg_mag d s (c - K * s) ≤ tmg_mag d s (c - K * x) :=
          tdm_mag_mono_field (hx0.trans hs.1) (by linarith) hspos (by linarith)
        have hhxpos : 0 < c - K * x := by linarith
        have hlip := tdm_mag_sub_le (d := d) ha hx0 hs.1 hs1 hhxpos
        have hLx : 2 * d / (a * (c - K * x)) ≤ L := by
          rw [hL_def, show (4 : ℝ) * d / (a * h₀) = 2 * d / (a * (h₀ / 2)) by
            field_simp; ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hhx ha.le)
        have hsx : s - x ≤ δ := by have := hs.2; rw [hyx] at this; linarith
        have hgrow : 2 * d / (a * (c - K * x)) * (s - x) ≤ m :=
          (mul_le_mul hLx hsx (by linarith [hs.1]) hL).trans hLδ
        have h2m : tmg_mag d s (c - K * s) ≤ 2 * m := by linarith
        have h1s : K * a ≤ K * (1 - s) := mul_le_mul_of_nonneg_left (by linarith) hK.le
        have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2m hd0]
      refine le_of_tendsto' (tmb_tendsto_magBox (d := d) (hx0.trans hxy) hy1.le
        (by linarith : 0 < c - K * y)) fun n => ?_
      calc tmb_magBox d n y (c - K * y) ≤ tmb_magBox d n x (c - K * x) :=
            tdm_magBox_curve_le hx0 hxy hy1 hbound n
        _ ≤ tmg_mag d x (c - K * x) :=
            tmb_magBox_le_mag hx0 (by linarith) (by linarith) n
        _ ≤ m := ih
  have hfin := key N le_rfl
  rw [hNδ, hc_def, show h₀ + K * p - K * (p + Δ) = h₀ - K * Δ by ring] at hfin
  exact hfin

/-- **The Aizenman–Barsky critical lower bound, squared form.** For `d ≥ 2` and `0 < h ≤ 1`,
`min ((1 - p_c)/(16 d)) ((1 - p_c)/2)² · h ≤ M(p_c, h)²`. No hypotheses. -/
theorem tdm_mag_pc_sq_ge (hd : 2 ≤ d) {h₀ : ℝ} (hh0 : 0 < h₀) (hh1 : h₀ ≤ 1) :
    min ((1 - (pc d : ℝ)) / (16 * d)) (((1 - (pc d : ℝ)) / 2) ^ 2) * h₀ ≤
      tmg_mag d (pc d) h₀ ^ 2 := by
  have hp0 : (0 : ℝ) ≤ pc d := NNReal.coe_nonneg _
  have hp1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  have hd0 : 0 < d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (1 - (pc d : ℝ)) / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; linarith
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = tmg_mag d (pc d) h₀ := ⟨_, rfl⟩
  have hm : 0 < m := hm_def ▸ tdm_mag_pos hp1.le hh0
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = 4 * d * m / a := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hK_def]; positivity
  have hKa : K * a = 4 * d * m := by rw [hK_def]; field_simp
  obtain ⟨Δ, hΔ_def⟩ : ∃ Δ : ℝ, Δ = min (h₀ / (2 * K)) a := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := hΔ_def ▸ lt_min (by positivity) ha
  have hΔa : Δ ≤ a := hΔ_def ▸ min_le_right _ _
  have hKΔ : K * Δ ≤ h₀ / 2 := by
    have hle : Δ ≤ h₀ / (2 * K) := hΔ_def ▸ min_le_left _ _
    calc K * Δ ≤ K * (h₀ / (2 * K)) := mul_le_mul_of_nonneg_left hle hK.le
      _ = h₀ / 2 := by field_simp
  have hend : (pc d : ℝ) + Δ ≤ 1 - a := by rw [ha_def] at hΔa ⊢; linarith
  have hfin := tdm_mag_line_le (d := d) hp0 ha hh0 hK hΔ0.le hend hKΔ hm hKa.ge hm_def.ge
  have hT1 : (pc d : ℝ) + Δ < 1 := by linarith
  have hθ : (pc d : ℝ) + Δ - pc d ≤ tbd_theta d (pc d + Δ) :=
    tbd_theta_ge_sub hd0 (by linarith) hT1
  have hθM : tbd_theta d (pc d + Δ) ≤ tmg_mag d (pc d + Δ) (h₀ - K * Δ) :=
    tmg_theta_le_mag hT1.le (by linarith)
  have hΔm : Δ ≤ m := by linarith
  rw [← hm_def, show ((1 - (pc d : ℝ)) / 2) = a from ha_def.symm]
  rcases le_total (h₀ / (2 * K)) a with hcase | hcase
  · have hΔeq : Δ = h₀ / (2 * K) := hΔ_def.trans (min_eq_left hcase)
    rw [hΔeq, div_le_iff₀ (by positivity)] at hΔm
    -- `h₀ ≤ 2 K m` and `K a = 4 d m` give `a h₀ ≤ 8 d m²`
    have h8 : a * h₀ ≤ 8 * d * m ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΔm ha.le
      nlinarith [hKa]
    have hmin : min ((1 - (pc d : ℝ)) / (16 * d)) (a ^ 2) ≤ a / (8 * d) := by
      refine (min_le_left _ _).trans (le_of_eq ?_)
      rw [ha_def]; field_simp; ring
    calc min ((1 - (pc d : ℝ)) / (16 * d)) (a ^ 2) * h₀ ≤ a / (8 * d) * h₀ :=
          mul_le_mul_of_nonneg_right hmin hh0.le
      _ ≤ m ^ 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  · have hΔeq : Δ = a := hΔ_def.trans (min_eq_right hcase)
    rw [hΔeq] at hΔm
    calc min ((1 - (pc d : ℝ)) / (16 * d)) (a ^ 2) * h₀ ≤ a ^ 2 * h₀ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hh0.le
      _ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hh1 (by positivity)
      _ = a ^ 2 := mul_one _
      _ ≤ m ^ 2 := pow_le_pow_left₀ ha.le hΔm 2

/-- **`δ ≥ 2` in magnetization form** (Aizenman–Barsky 1987), `d ≥ 2`, no hypotheses:
`∃ c > 0, ∀ h ∈ (0, 1], c √h ≤ M(p_c, h)`. -/
theorem tdm_mag_pc_ge_sqrt (hd : 2 ≤ d) :
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → c * Real.sqrt h ≤ tmg_mag d (pc d) h := by
  have hp1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set κ := min ((1 - (pc d : ℝ)) / (16 * d)) (((1 - (pc d : ℝ)) / 2) ^ 2) with hκ
  have hκ0 : 0 < κ := lt_min (by apply div_pos <;> [linarith; positivity])
    (by apply pow_pos; linarith)
  refine ⟨Real.sqrt κ, Real.sqrt_pos.mpr hκ0, fun h hh hh1 => ?_⟩
  have hM0 := (tdm_mag_pos (d := d) hp1.le hh).le
  rw [← Real.sqrt_mul hκ0.le, ← Real.sqrt_sq hM0]
  exact Real.sqrt_le_sqrt (tdm_mag_pc_sq_ge hd hh hh1)

/-! ## E. The truncated mean at `p_c` -/

/-- **The magnetization against the truncated mean.** For `N ≥ 1`,
`M(p, 1/N) ≤ (2/N) ∑_{k < N} ℙ_p(|C(0)| ≥ k + 1) = (2/N) 𝔼_p[|C(0)| ∧ N]`. -/
theorem tdm_mag_le_tailSum (p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    tmg_mag d p (1 / N) ≤ 2 / N * ∑ k ∈ Finset.range N, tbd_tail d p (k + 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set h : ℝ := 1 / N with hh_def
  have hh : 0 < h := by positivity
  set w : ℕ → ℝ := fun k => (1 - Real.exp (-h)) * Real.exp (-h) ^ k with hw_def
  set S := ∑ k ∈ Finset.range N, tbd_tail d p (k + 1)
  have hw0 : ∀ k, 0 ≤ w k := tmg_weight_nonneg hh
  have hwh : ∀ k, w k ≤ h := by
    intro k
    have h1 : 1 - Real.exp (-h) ≤ h := by linarith [Real.add_one_le_exp (-h)]
    have h2 : Real.exp (-h) ^ k ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (tmg_exp_neg_lt_one hh).le
    calc w k ≤ (1 - Real.exp (-h)) * 1 :=
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (tmg_exp_neg_lt_one hh).le)
      _ ≤ h := by rw [mul_one]; exact h1
  have hsplit := (Summable.sum_add_tsum_nat_add N (tmg_summable d p hh)).symm
  have hwsplit := Summable.sum_add_tsum_nat_add N (tmg_summable_weight hh)
  rw [tmg_tsum_weight hh] at hwsplit
  have hwtail : Summable fun k => w (k + N) := (summable_nat_add_iff N).mpr (tmg_summable_weight hh)
  have hwsum : ∑' k, w (k + N) ≤ 1 := by
    have : 0 ≤ ∑ k ∈ Finset.range N, w k := Finset.sum_nonneg fun k _ => hw0 k
    linarith
  -- the head
  have hhead : ∑ k ∈ Finset.range N, w k * tbd_tail d p (k + 1) ≤ h * S := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hwh k) (tbd_tail_nonneg d p _)
  -- the tail of the series
  have htailN : (N : ℝ) * tbd_tail d p N ≤ S := by
    have hc : ∑ _k ∈ Finset.range N, tbd_tail d p N = (N : ℝ) * tbd_tail d p N := by simp
    rw [← hc]
    exact Finset.sum_le_sum fun k hk =>
      tmg_tail_anti p (by rw [Finset.mem_range] at hk; omega)
  have htail : ∑' k, w (k + N) * tbd_tail d p (k + N + 1) ≤ h * S := by
    calc ∑' k, w (k + N) * tbd_tail d p (k + N + 1) ≤ ∑' k, w (k + N) * tbd_tail d p N :=
          ((summable_nat_add_iff N).mpr (tmg_summable d p hh)).tsum_le_tsum
            (fun k => mul_le_mul_of_nonneg_left (tmg_tail_anti p (by omega)) (hw0 _))
            (hwtail.mul_right _)
      _ = (∑' k, w (k + N)) * tbd_tail d p N := tsum_mul_right
      _ ≤ 1 * tbd_tail d p N :=
          mul_le_mul_of_nonneg_right hwsum (tbd_tail_nonneg d p _)
      _ ≤ h * S := by
          rw [one_mul, hh_def, one_div, inv_mul_eq_div, le_div_iff₀ hNpos, mul_comm]
          exact htailN
  have hM : tmg_mag d p h = ∑ k ∈ Finset.range N, w k * tbd_tail d p (k + 1) +
      ∑' k, w (k + N) * tbd_tail d p (k + N + 1) := hsplit
  rw [hM]
  calc _ ≤ h * S + h * S := add_le_add hhead htail
    _ = 2 / N * S := by rw [hh_def]; ring

/-- **The truncated mean at `p_c`** (`d ≥ 2`, no hypotheses):
`∃ c > 0, ∀ N ≥ 1, c √N ≤ ∑_{k < N} ℙ_{p_c}(|C(0)| ≥ k + 1) = 𝔼_{p_c}[|C(0)| ∧ N]`. -/
theorem tdm_tailSum_pc_ge (hd : 2 ≤ d) :
    ∃ c > 0, ∀ N : ℕ, 1 ≤ N →
      c * Real.sqrt N ≤ ∑ k ∈ Finset.range N, tbd_tail d (pc d) (k + 1) := by
  obtain ⟨c, hc, hM⟩ := tdm_mag_pc_ge_sqrt hd
  refine ⟨c / 2, by positivity, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := hM (1 / N) (by positivity) (by rw [div_le_one hNpos]; exact hN1)
  have h2 := h1.trans (tdm_mag_le_tailSum (d := d) (pc d) hN)
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [one_div, Real.sqrt_inv] at h2
  set S := ∑ k ∈ Finset.range N, tbd_tail d (pc d) (k + 1)
  -- `c / √N ≤ 2 S / N` gives `c √N ≤ 2 S`
  have h3 : c * Real.sqrt N ≤ 2 * S := by
    have := mul_le_mul_of_nonneg_right h2 hNpos.le
    have e1 : c * (Real.sqrt N)⁻¹ * N = c * Real.sqrt N := by
      rw [mul_assoc, inv_mul_eq_div, Real.div_sqrt]
    have e2 : 2 / (N : ℝ) * S * N = 2 * S := by field_simp
    rw [e1, e2] at this
    exact this
  linarith

end Percolation

end StatMech
