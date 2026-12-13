/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBetaDelta

/-!
# The percolation magnetization and the tail exponent `δ`

The magnetization `M(p, h) = 𝔼_p[1 - e^{-h |C(0)|}]` of Bernoulli bond percolation on `ℤ^d`,
the order parameter of the Aizenman–Barsky ghost-field method. This file sets it up and proves
the elementary comparisons between `M(p_c, h)` and the critical tail `ℙ_{p_c}(|C(0)| ≥ n)`, so
that the `δ = 2` statements of `TriangleBetaDelta` rest on the Barsky–Aizenman bound in the form
they prove it, `M(p_c, h) ≤ C √h` under `∇(p_c) < ∞`.

## i. Overview

`M` is written through the tail, `M(p, h) = ∑_{k ≥ 0} (1 - e^{-h}) e^{-hk} ℙ_p(|C| ≥ k + 1)`,
which is `𝔼[1 - e^{-h|C|}]` summed by parts and needs no measurability of `|C|`. Truncating the
sum at `n` and using that the tail is nonincreasing gives `(1 - e^{-hn}) ℙ_p(|C| ≥ n) ≤ M(p, h)`;
with `h = 1/n` this turns `M(p_c, h) ≤ C √h` into `ℙ_{p_c}(|C| ≥ n) ≤ C' / √n`, and with
`n = ⌈1/h⌉` it turns `ℙ_{p_c}(|C| ≥ n) ≥ c / √n` into `M(p_c, h) ≥ c' √h`.

## ii. Key results

- `tmg_mag_nonneg`, `tmg_mag_le_one`, `tmg_theta_le_mag` : `θ(p) ≤ M(p, h) ≤ 1`
- `tmg_tail_le_mag`, `tmg_tail_le_mag'` : `(1 - e^{-hn}) ℙ_p(|C| ≥ n) ≤ M(p, h)`
- `tmg_tail_of_mag` : `M(p_c, h) ≤ C √h` ⇒ `ℙ_{p_c}(|C| ≥ n) ≤ C' / √n`
- `tmg_mag_ge_of_tail` : `ℙ_{p_c}(|C| ≥ n) ≥ c / √n` ⇒ `M(p_c, h) ≥ c' √h`
- `tmg_delta_eq_two`, `tmg_theta_pc_eq_zero` : `δ = 2` and `θ(p_c) = 0` from the magnetization
  bound (named hypothesis `tmg_BarskyAizenmanMag`)

## iii. Table of contents

- A. The cluster-size tail
- B. The magnetization
- C. Tail exponents from magnetization exponents

## iv. References

- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526
- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The cluster-size tail -/

theorem tmg_tail_le_one (d : ℕ) (p : ℝ) (n : ℕ) : tbd_tail d p n ≤ 1 := by
  unfold tbd_tail
  split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

/-- The tail `ℙ_p(|C(0)| ≥ n)` is nonincreasing in `n`. -/
theorem tmg_tail_anti (p : ℝ) {m n : ℕ} (hmn : m ≤ n) : tbd_tail d p n ≤ tbd_tail d p m := by
  unfold tbd_tail
  split_ifs
  · refine measureReal_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_trans (by exact_mod_cast hmn) hω
  · exact le_rfl

/-! ## B. The magnetization -/

/-- The **magnetization** `M(p, h) = 𝔼_p[1 - e^{-h |C(0)|}]` (with `e^{-∞} = 0`), written through
the tail: `M(p, h) = ∑_{k ≥ 0} (1 - e^{-h}) e^{-hk} ℙ_p(|C(0)| ≥ k + 1)`. It is the probability
that the cluster of the origin meets a ghost field of density `1 - e^{-h}`. -/
noncomputable def tmg_mag (d : ℕ) (p h : ℝ) : ℝ :=
  ∑' k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d p (k + 1)

theorem tmg_exp_neg_lt_one {h : ℝ} (hh : 0 < h) : Real.exp (-h) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)

theorem tmg_summable_weight {h : ℝ} (hh : 0 < h) :
    Summable fun k : ℕ => (1 - Real.exp (-h)) * Real.exp (-h) ^ k :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le (tmg_exp_neg_lt_one hh)).mul_left _

theorem tmg_tsum_weight {h : ℝ} (hh : 0 < h) :
    ∑' k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ k = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (tmg_exp_neg_lt_one hh)]
  have : 1 - Real.exp (-h) ≠ 0 := (sub_pos.mpr (tmg_exp_neg_lt_one hh)).ne'
  field_simp

theorem tmg_weight_nonneg {h : ℝ} (hh : 0 < h) (k : ℕ) :
    0 ≤ (1 - Real.exp (-h)) * Real.exp (-h) ^ k :=
  mul_nonneg (sub_nonneg.mpr (tmg_exp_neg_lt_one hh).le) (pow_nonneg (Real.exp_pos _).le _)

theorem tmg_summable (d : ℕ) (p : ℝ) {h : ℝ} (hh : 0 < h) :
    Summable fun k : ℕ => (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d p (k + 1) :=
  (tmg_summable_weight hh).of_nonneg_of_le
    (fun k => mul_nonneg (tmg_weight_nonneg hh k) (tbd_tail_nonneg d p _))
    (fun k => mul_le_of_le_one_right (tmg_weight_nonneg hh k) (tmg_tail_le_one d p _))

/-- `0 ≤ M(p, h)`. -/
theorem tmg_mag_nonneg (d : ℕ) (p : ℝ) {h : ℝ} (hh : 0 < h) : 0 ≤ tmg_mag d p h :=
  tsum_nonneg fun k => mul_nonneg (tmg_weight_nonneg hh k) (tbd_tail_nonneg d p _)

/-- `M(p, h) ≤ 1`. -/
theorem tmg_mag_le_one (d : ℕ) (p : ℝ) {h : ℝ} (hh : 0 < h) : tmg_mag d p h ≤ 1 := by
  rw [← tmg_tsum_weight hh]
  exact (tmg_summable d p hh).tsum_le_tsum
    (fun k => mul_le_of_le_one_right (tmg_weight_nonneg hh k) (tmg_tail_le_one d p _))
    (tmg_summable_weight hh)

/-- `θ(p) ≤ M(p, h)`: an infinite cluster meets every ghost field. -/
theorem tmg_theta_le_mag {p : ℝ} (hp1 : p ≤ 1) {h : ℝ} (hh : 0 < h) :
    tbd_theta d p ≤ tmg_mag d p h := by
  calc tbd_theta d p = ∑' k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_theta d p := by
        rw [tsum_mul_right, tmg_tsum_weight hh, one_mul]
    _ ≤ tmg_mag d p h :=
        ((tmg_summable_weight hh).mul_right _).tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_left (tbd_theta_le_tail hp1 _) (tmg_weight_nonneg hh k))
          (tmg_summable d p hh)

/-- **The tail is controlled by the magnetization.** `(1 - e^{-hn}) ℙ_p(|C| ≥ n) ≤ M(p, h)`. -/
theorem tmg_tail_le_mag (p : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (1 - Real.exp (-h) ^ n) * tbd_tail d p n ≤ tmg_mag d p h := by
  calc (1 - Real.exp (-h) ^ n) * tbd_tail d p n
      = ∑ k ∈ Finset.range n, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d p n := by
        rw [← Finset.sum_mul, ← geom_sum_mul_neg]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ ≤ ∑ k ∈ Finset.range n, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d p (k + 1) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (tmg_tail_anti p (Finset.mem_range.mp hk)) (tmg_weight_nonneg hh k)
    _ ≤ tmg_mag d p h := (tmg_summable d p hh).sum_le_tsum _
          (fun k _ => mul_nonneg (tmg_weight_nonneg hh k) (tbd_tail_nonneg d p _))

/-- `e^{-h} ^ n ≤ e^{-1}` once `h n ≥ 1`. -/
theorem tmg_pow_le {h : ℝ} {n : ℕ} (hn : 1 ≤ h * n) : Real.exp (-h) ^ n ≤ Real.exp (-1) := by
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem tmg_one_sub_exp_pos : 0 < 1 - Real.exp (-1) :=
  sub_pos.mpr (tmg_exp_neg_lt_one one_pos)

/-- `(1 - e^{-1}) ℙ_p(|C| ≥ n) ≤ M(p, h)` whenever `h n ≥ 1`. -/
theorem tmg_tail_le_mag' (p : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ h * n) :
    (1 - Real.exp (-1)) * tbd_tail d p n ≤ tmg_mag d p h :=
  (mul_le_mul_of_nonneg_right (by linarith [tmg_pow_le hn]) (tbd_tail_nonneg d p n)).trans
    (tmg_tail_le_mag p hh n)

/-! ## C. Tail exponents from magnetization exponents -/

/-- **Barsky–Aizenman magnetization bound** (named hypothesis): under the triangle condition,
`M(p_c, h) ≤ C √h` for `0 < h ≤ 1`. The form in which Barsky–Aizenman (Ann. Probab. 19 (1991)
1520–1536) prove `δ = 2`; **not proved here**. -/
def tmg_BarskyAizenmanMag (d : ℕ) : Prop :=
  tri_TriangleCondition d →
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → tmg_mag d (pc d) h ≤ C * Real.sqrt h

/-- **Tail upper bound from the magnetization bound.** `M(p_c, h) ≤ C √h` gives
`ℙ_{p_c}(|C| ≥ n) ≤ C' / √n` (take `h = 1/n`). -/
theorem tmg_tail_of_mag (hM : tmg_BarskyAizenmanMag d) : tbd_BarskyAizenmanTail d := by
  intro hT
  obtain ⟨C, hC, hle⟩ := hM hT
  refine ⟨C / (1 - Real.exp (-1)), div_pos hC tmg_one_sub_exp_pos, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (0 : ℝ) < 1 / n := by positivity
  have hh1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
  have h1 := tmg_tail_le_mag' (d := d) (pc d) hh (n := n) (by field_simp; exact le_rfl)
  have h2 := hle (1 / n) hh hh1
  rw [Real.sqrt_div' 1 hn'.le, Real.sqrt_one, mul_one_div] at h2
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have h3 := h1.trans h2
  rw [le_div_iff₀ hs] at h3
  rw [div_div, div_eq_mul_inv, le_mul_inv_iff₀ (mul_pos tmg_one_sub_exp_pos hs)]
  linarith [show tbd_tail d (pc d) n * ((1 - Real.exp (-1)) * Real.sqrt n) =
    (1 - Real.exp (-1)) * tbd_tail d (pc d) n * Real.sqrt n by ring]

/-- **Magnetization lower bound from the tail.** `ℙ_{p_c}(|C| ≥ n) ≥ c / √n` gives
`M(p_c, h) ≥ c' √h` for `0 < h ≤ 1` (take `n = ⌈1/h⌉`). -/
theorem tmg_mag_ge_of_tail (hAB : tbd_AizenmanBarskyTail d) :
    ∃ c' > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → c' * Real.sqrt h ≤ tmg_mag d (pc d) h := by
  obtain ⟨c, hc, hlo⟩ := hAB
  refine ⟨(1 - Real.exp (-1)) * c / Real.sqrt 2,
    div_pos (mul_pos tmg_one_sub_exp_pos hc) (by positivity), ?_⟩
  intro h hh hh1
  set n := ⌈1 / h⌉₊
  have hn1 : 1 / h ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1h : (1 : ℝ) ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  have hnpos : (1 : ℝ) ≤ n := h1h.trans hn1
  have hn : 1 ≤ n := by exact_mod_cast hnpos
  have hhn : 1 ≤ h * n := by
    have := mul_le_mul_of_nonneg_left hn1 hh.le
    rwa [mul_one_div_cancel hh.ne'] at this
  have hhn2 : h * n ≤ 2 := by
    have := mul_lt_mul_of_pos_left hn2 hh
    rw [mul_add, mul_one_div_cancel hh.ne'] at this
    linarith
  have hsq : Real.sqrt h * Real.sqrt n ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_mul hh.le]; exact Real.sqrt_le_sqrt hhn2
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hkey : c * Real.sqrt h / Real.sqrt 2 ≤ c / Real.sqrt n := by
    rw [div_le_div_iff₀ hs2 hsn]
    calc c * Real.sqrt h * Real.sqrt n = c * (Real.sqrt h * Real.sqrt n) := by ring
      _ ≤ c * Real.sqrt 2 := mul_le_mul_of_nonneg_left hsq hc.le
  calc (1 - Real.exp (-1)) * c / Real.sqrt 2 * Real.sqrt h
      = (1 - Real.exp (-1)) * (c * Real.sqrt h / Real.sqrt 2) := by ring
    _ ≤ (1 - Real.exp (-1)) * tbd_tail d (pc d) n :=
        mul_le_mul_of_nonneg_left (hkey.trans (hlo n hn)) tmg_one_sub_exp_pos.le
    _ ≤ tmg_mag d (pc d) h := tmg_tail_le_mag' (pc d) hh hhn

/-- **`δ = 2` from the magnetization bound.** The Aizenman–Barsky tail bound, the Barsky–Aizenman
magnetization bound and `∇(p_c) < ∞` give `log ℙ_{p_c}(|C(0)| ≥ n) / log n → -1/2`. -/
theorem tmg_delta_eq_two (hAB : tbd_AizenmanBarskyTail d) (hM : tmg_BarskyAizenmanMag d)
    (hT : tri_TriangleCondition d) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbd_delta_eq_two hAB (tmg_tail_of_mag hM) hT

/-- **No percolation at `p_c` from the magnetization bound.** -/
theorem tmg_theta_pc_eq_zero (hM : tmg_BarskyAizenmanMag d) (hT : tri_TriangleCondition d) :
    tbd_theta d (pc d) = 0 :=
  tbd_theta_pc_eq_zero_of_tail (tmg_tail_of_mag hM) hT

end Percolation

end StatMech
