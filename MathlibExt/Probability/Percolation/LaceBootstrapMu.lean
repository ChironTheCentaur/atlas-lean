/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceZdWeightedBubbleMu

/-!
# Lace expansion, part G3b rung 3c: the bootstrap on the `μ_p` weight

Packet P37-G3b, rung 3c. Rung 2 re-specified the weighted halves of the diagram bounds to carry
`1 - μ_p D̂(k)` (`μ_p = 1 - 1/χ(p)`, `lsb_mu`) instead of `1 - D̂(k)` (Sky's call, 2026-12-03).
This file adapts the consumers, starting with the `f₂` improvement.

## What is proved (rung 1)

* `lbm_improve_abs`: **the `f₂` improvement step on the `μ` weight**, as real algebra. With
  `m = 2dp` (the coefficient in `τ̂ (1 - m D̂ A) = A`, *not* `μ_p`), `A = 1 + Π̂(k)`,
  `A₀ = 1 + Π̂(0)`: if `|A - 1|, |A₀ - 1| ≤ β ≤ 1/4`, `|A₀ - A| ≤ β (1 - μ D)`, `μ ≤ 1` and the
  `k = 0` identity `1 - m A₀ = A₀ (1 - μ)` holds, then `|τ̂| (1 - D) ≤ 9/2`.
* `lbm_one_sub_mA0`: that identity, `1 - 2dp A₀ = A₀ (1 - μ_p)`, from `χ (1 - 2dp A₀) = A₀`.
* `ltb_LaceInputMu`, `lbm_bootstrap_closes`, `lbm_fourierIR`, `lbm_abs_tauHat_IR`: the two-sided
  bootstrap with the `Π̂` difference bound on the `μ_p` weight; it closes with the same constants
  (`f₁ ≤ 4/3`, `f₂^{abs} ≤ 7`, `f₃ ≤ K/2`) as `ltb_bootstrap_closes`.

## The argument for `lbm_improve_abs`

`Den = 1 - m D A = (1 - m A₀) + m A₀ (1 - D) + m D (A₀ - A)`. The cross term is at least
`-m β (1 - μ D) ≥ -m β (1 - μ) - m β (1 - D)`, using `(1 - μ)(1 - D) ≥ 0`. The new piece
`m β (1 - μ)` is absorbed by `1 - m A₀ = A₀ (1 - μ)`: `m ≤ 1/A₀ ≤ 4/3` gives `m β ≤ (4/9) A₀`, so
`Den ≥ (5/9)(1 - m A₀) + (m/2)(1 - D) ≥ (5/18)(1 - D)` (split at `m = 5/9`, `1 - D ≤ 2`). Then
`τ̂ = A / Den ≥ 0` and `τ̂ (1 - D) ≤ (5/4)(18/5) = 9/2`. The step needs `m A₀ ≤ 1`, which is the
`k = 0` identity with `μ ≤ 1`, not the bootstrap's `f₁ ≤ 2`.

## Still open (R3c rungs 2-3)

* `ltb_DiagAt` and the `Π̂` bounds (`ltb_abs_PiHat_sub_le`, `ltb_abs_lap_PiHat_le`) on the `μ`
  weight; the `f₃` improvement (`lbf_core`) with `μ`-weighted `Π̂` hypotheses; the capstone.
-/

@[expose] public section

noncomputable section

namespace StatMech.Percolation

open StatMech.Lattice Filter Topology

variable {d : ℕ}

/-! ## A. The `f₂` improvement on the `μ` weight -/

/-- **The `f₂` improvement step on the `μ` weight.** `m = 2dp`, `μ = μ_p`; the extra
`m β (1 - μ)` in the cross term is absorbed by the `k = 0` identity `1 - m A₀ = A₀ (1 - μ)`. -/
theorem lbm_improve_abs {m μ D A A0 t β : ℝ} (hm : 0 ≤ m) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (hμ1 : μ ≤ 1) (hD1 : D ≤ 1) (hD2 : -1 ≤ D) (hA : |A - 1| ≤ β)
    (hA0 : |A0 - 1| ≤ β) (hdiff : |A0 - A| ≤ β * (1 - μ * D))
    (hk0 : 1 - m * A0 = A0 * (1 - μ)) (ht : t * (1 - m * D * A) = A) :
    |t| * (1 - D) ≤ 9 / 2 := by
  have hA' := abs_le.mp hA
  have hA0' := abs_le.mp hA0
  have h1D : 0 ≤ 1 - D := by linarith
  have h1μ : 0 ≤ 1 - μ := by linarith
  have hA0pos : 3 / 4 ≤ A0 := by linarith
  have hE : 0 ≤ 1 - m * A0 := by rw [hk0]; exact mul_nonneg (by linarith) h1μ
  have hm43 : m ≤ 4 / 3 := by nlinarith
  -- the cross term: `m D (A₀ - A) ≥ -m β (1 - μ D)`
  have hcross : -(m * (β * (1 - μ * D))) ≤ m * D * (A0 - A) := by
    have h1 : |D * (A0 - A)| ≤ β * (1 - μ * D) := by
      rw [abs_mul]
      calc |D| * |A0 - A| ≤ 1 * |A0 - A| :=
            mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hD2, hD1⟩) (abs_nonneg _)
        _ ≤ β * (1 - μ * D) := by rw [one_mul]; exact hdiff
    have h2 := (abs_le.mp h1).1
    have : m * (-(β * (1 - μ * D))) ≤ m * (D * (A0 - A)) := mul_le_mul_of_nonneg_left h2 hm
    linarith
  -- `1 - μ D ≤ (1 - μ) + (1 - D)`
  have hsplitμ : 1 - μ * D ≤ (1 - μ) + (1 - D) := by nlinarith
  have hmβ : m * β * (1 - μ * D) ≤ m * β * (1 - μ) + m * β * (1 - D) :=
    by nlinarith [mul_nonneg hm hβ0]
  -- absorb `m β (1 - μ)` into `1 - m A₀ = A₀ (1 - μ)`
  have hmβA0 : m * β ≤ 4 / 9 * A0 := by nlinarith
  have hab : m * β * (1 - μ) ≤ 4 / 9 * (1 - m * A0) := by
    rw [hk0]; nlinarith
  have hsecond : m / 2 * (1 - D) ≤ m * A0 * (1 - D) - m * β * (1 - D) := by
    have : (1 : ℝ) / 2 ≤ A0 - β := by linarith
    nlinarith [mul_nonneg hm h1D]
  set Den := 1 - m * D * A with hDen
  have hsplit : Den = (1 - m * A0) + m * A0 * (1 - D) + m * D * (A0 - A) := by ring
  have hlow : 5 / 9 * (1 - m * A0) + m / 2 * (1 - D) ≤ Den := by
    rw [hsplit]; nlinarith
  have hDen_ge : 5 / 18 * (1 - D) ≤ Den := by
    rcases le_or_gt (5 / 9) m with hm5 | hm5
    · nlinarith [mul_le_mul_of_nonneg_right hm5 h1D]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 9 - m) (by linarith : (0 : ℝ) ≤ 1 + D)]
  have hApos : 0 < A := by linarith
  have hDen_nn : 0 ≤ Den := by nlinarith [mul_nonneg hm h1D]
  have hDen_pos : 0 < Den := by
    rcases hDen_nn.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, mul_zero] at ht; linarith
  have ht0 : 0 ≤ t := by
    by_contra hneg
    push Not at hneg
    have : t * Den < 0 := mul_neg_of_neg_of_pos hneg hDen_pos
    linarith
  rw [abs_of_nonneg ht0]
  have htA : t = A / Den := by rw [eq_div_iff hDen_pos.ne']; exact ht
  rw [htA, div_mul_eq_mul_div, div_le_iff₀ hDen_pos]
  nlinarith

/-- **The `k = 0` identity.** From `χ (1 - 2dp A₀) = A₀` (the lace identity at `k = 0`),
`1 - 2dp A₀ = A₀ (1 - μ_p)`. -/
theorem lbm_one_sub_mA0 (hd : 0 < d) {p A0 : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (hid : tri_chi d p * (1 - 2 * d * p * A0) = A0) :
    1 - 2 * d * p * A0 = A0 * (1 - lsb_mu d p) := by
  have hchi := tri_chi_pos hd hp0 hp
  rw [(lsb_mu_facts hd hp0 hp).2]
  field_simp
  linarith

/-! ## B. The two-sided bootstrap on the `μ` weight -/

/-- **The two-sided lace input on the `μ_p` weight**: as `ltb_LaceInputAbs`, with
`|Π̂(0) - Π̂(k)| ≤ (1/4)(1 - μ_p D̂(k))`. Neither input implies the other (`1 - D̂ ≤ 1 - μ_p D̂`
exactly where `D̂ ≥ 0`); this one is what the `μ`-weighted diagram bounds give. -/
def ltb_LaceInputMu (d : ℕ) (K : ℝ) : Prop :=
  ∃ Pi : ℝ → (Fin d → ℝ) → ℝ, ∀ p : ℝ, 0 ≤ p → p < pc d →
    lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
      (∀ k, (htc_tauHat d p k).re * (1 - 2 * d * p * htc_Dhat k * (1 + Pi p k)) = 1 + Pi p k) ∧
      (∀ k, |Pi p k| ≤ 1 / 4 ∧ |Pi p 0 - Pi p k| ≤ 1 / 4 * (1 - lsb_mu d p * htc_Dhat k)) ∧
      lsb_f3 d p ≤ K / 2

/-- **The two-sided bootstrap closes on the `μ` weight**, with the constants of
`ltb_bootstrap_closes`: `2dp ≤ 4/3`, `|τ̂_p(k)| (1 - D̂(k)) ≤ 7`, `f₃(p) ≤ K/2`. -/
theorem lbm_bootstrap_closes (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : ltb_LaceInputMu d K) :
    ∀ p : ℝ, 0 ≤ p → p < pc d →
      lsb_f1 d p ≤ 4 / 3 ∧ lsb_f2_abs d p ≤ 7 ∧ lsb_f3 d p ≤ K / 2 := by
  obtain ⟨Pi, hPi⟩ := h
  refine lsb_bootstrap3 (b₁ := 2) (b₂ := 8) (b₃ := K) (by norm_num) (by norm_num) (by linarith)
    (fun r hr => ⟨lsb_continuousOn_f1 r, ltb_continuousOn_f2_abs hd hr,
      lsb_continuousOn_f3 hd hr⟩)
    ⟨by norm_num [lsb_f1], (ltb_f2_abs_zero hd).trans (by norm_num),
      by rw [lsb_f3_zero]; linarith⟩ ?_
  intro p hp0 hp h1 h2 h3
  obtain ⟨hid, hb, hf3⟩ := hPi p hp0 hp h1 h2 h3
  have h0 := hb 0
  have hA0 : |(1 + Pi p 0) - 1| ≤ 1 / 4 := by simpa using h0.1
  have hA0pos : 3 / 4 ≤ 1 + Pi p 0 := by have := (abs_le.mp h0.1).1; linarith
  have hm : 0 ≤ 2 * (d : ℝ) * p := by positivity
  obtain ⟨hμ0, hμ1'⟩ := lsb_mu_facts hd hp0 hp
  have hμ1 : lsb_mu d p ≤ 1 := by
    have : 0 < 1 / tri_chi d p := by have := tri_chi_pos hd hp0 hp; positivity
    linarith
  have hk0 : 1 - 2 * d * p * (1 + Pi p 0) = (1 + Pi p 0) * (1 - lsb_mu d p) := by
    have hid0 := hid 0
    rw [htc_tauHat_zero_re, htc_Dhat_zero hd, mul_one] at hid0
    exact lbm_one_sub_mA0 hd hp0 hp hid0
  have hmA0 : 2 * (d : ℝ) * p * (1 + Pi p 0) < 1 := by
    have h1μ : 0 < 1 - lsb_mu d p := by
      rw [hμ1']; have := tri_chi_pos hd hp0 hp; positivity
    have : 0 < (1 + Pi p 0) * (1 - lsb_mu d p) := mul_pos (by linarith) h1μ
    linarith
  refine ⟨?_, ?_, hf3⟩
  · unfold lsb_f1
    nlinarith
  · refine ciSup_le fun k => ?_
    have hk := hb k
    have hAk : |(1 + Pi p k) - 1| ≤ 1 / 4 := by simpa using hk.1
    have hdiff : |(1 + Pi p 0) - (1 + Pi p k)| ≤ 1 / 4 * (1 - lsb_mu d p * htc_Dhat k) := by
      simpa using hk.2
    exact (lbm_improve_abs hm (by norm_num) le_rfl hμ1 (htc_Dhat_le_one hd k)
      (htc_neg_one_le_Dhat hd k) hAk hA0 hdiff hk0 (hid k)).trans (by norm_num)

/-- **`μ`-weighted lace input ⇒ Fourier infrared bound** (constant `7`). -/
theorem lbm_fourierIR (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : ltb_LaceInputMu d K) :
    htc_FourierIRBound d :=
  ⟨7, by norm_num, fun p hp0 hp k => (htc_bootG_le_bootF hd hp0 hp k).trans
    ((ltb_bootF_le_f2_abs hd hp0 hp).trans (lbm_bootstrap_closes hd hK h p hp0 hp).2.1)⟩

/-- **Two-sided infrared bound from the `μ`-weighted input**: `|τ̂_p(k)| (1 - D̂(k)) ≤ 7`. -/
theorem lbm_abs_tauHat_IR (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : ltb_LaceInputMu d K)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k : Fin d → ℝ) :
    |(htc_tauHat d p k).re| * (1 - htc_Dhat k) ≤ 7 :=
  (ltb_absG_le_f2_abs hd hp0 hp k).trans (lbm_bootstrap_closes hd hK h p hp0 hp).2.1

/-- `1 - D̂ ≤ 2(1 - μ D̂)` for `0 ≤ μ ≤ 1`: a `Π̂` difference bound `(1/8)(1 - D̂)` gives the
`μ`-weighted `(1/4)(1 - μ D̂)`. -/
theorem lbm_one_sub_Dhat_le (hd : 0 < d) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (k : Fin d → ℝ) :
    1 - htc_Dhat k ≤ 2 * (1 - μ * htc_Dhat k) := by
  have h1 := htc_Dhat_le_one hd k
  have h2 := htc_neg_one_le_Dhat hd k
  nlinarith

/-! ## C. The diagram bounds with a general weight

`ltb_DiagAt` with `1 - D̂(k)` replaced by any weight `W k ≥ 0`; `ltb_DiagAt d p A` is
`lbm_DiagAtW d p A (fun k => 1 - htc_Dhat k)` by `Iff.rfl`, and the `μ` case is
`W k = 1 - μ_p D̂(k)`. The proofs are those of P37-G3a with the weight left abstract. -/

/-- **The diagram bounds at one `p`, with weight `W`.** -/
def lbm_DiagAtW (d : ℕ) (p A : ℝ) (W : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ N : ℕ, (∀ S : Finset (Site d), ∑ x ∈ S, |lbc_Pi d p N x| ≤ (A * lbc_beta d) ^ max N 1) ∧
    ∀ (k : Fin d → ℝ) (S : Finset (Site d)),
      ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |lbc_Pi d p N x| ≤
        (A * lbc_beta d) ^ max (N - 1) 1 * W k

theorem lbm_diagAt_iff {p A : ℝ} :
    ltb_DiagAt d p A ↔ lbm_DiagAtW d p A (fun k => 1 - htc_Dhat k) :=
  Iff.rfl

/-- The `μ_p` weight `1 - μ_p D̂(k)`. -/
def lbm_W (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℝ := 1 - lsb_mu d p * htc_Dhat k

theorem lbm_mu_le_one (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    lsb_mu d p ≤ 1 := by
  have h := (lsb_mu_facts hd hp0 hp).2
  have : 0 < 1 / tri_chi d p := by have := tri_chi_pos hd hp0 hp; positivity
  linarith

theorem lbm_W_nonneg (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k : Fin d → ℝ) :
    0 ≤ lbm_W d p k := by
  have hμ0 := (lsb_mu_facts hd hp0 hp).1
  have hμ1 := lbm_mu_le_one hd hp0 hp
  have h1 := htc_Dhat_le_one hd k
  have h2 := htc_neg_one_le_Dhat hd k
  unfold lbm_W
  rcases le_total 0 (htc_Dhat k) with hD | hD
  · nlinarith [mul_le_mul_of_nonneg_right hμ1 hD]
  · nlinarith [mul_nonneg hμ0 (neg_nonneg.mpr hD)]

/-- **The diagram bounds at one `p` on the `μ_p` weight.** -/
def lbm_DiagAtMu (d : ℕ) (p A : ℝ) : Prop := lbm_DiagAtW d p A (lbm_W d p)

section PiW

variable {p A : ℝ} {W : (Fin d → ℝ) → ℝ}

theorem lbm_PiHatN_bounds (hDp : lbm_DiagAtW d p A W) (N : ℕ) :
    Summable (fun x => |lbc_Pi d p N x|) ∧
      ∑' x, |lbc_Pi d p N x| ≤ (A * lbc_beta d) ^ max N 1 ∧
      (∀ k, |lbc_PiHatN d p N k| ≤ (A * lbc_beta d) ^ max N 1) ∧
      ∀ k, |lbc_PiHatN d p N 0 - lbc_PiHatN d p N k| ≤
        (A * lbc_beta d) ^ max (N - 1) 1 * W k := by
  obtain ⟨hS, hW⟩ := hDp N
  obtain ⟨hs, ht⟩ := lbc_summable_abs_of_le hS
  refine ⟨hs, ht, fun k => (lbc_abs_tsum_cos_le hs k).trans ht, fun k => ?_⟩
  exact lbc_abs_tsum_sub_cos_le hs k (hW k)

theorem lbm_summable_PiN (hDp : lbm_DiagAtW d p A W) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) : Summable fun N => ∑' x, |lbc_Pi d p N x| := by
  refine Summable.of_nonneg_of_le (fun N => tsum_nonneg fun x => abs_nonneg _) (fun N => ?_)
    (lbc_summable_geom (2 * (A * lbc_beta d)))
  exact (lbm_PiHatN_bounds hDp N).2.1.trans (lbc_pow_max_le hx0 hx N)

theorem lbm_abs_PiHatN_geom (hDp : lbm_DiagAtW d p A W) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (N : ℕ) (k : Fin d → ℝ) :
    ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤ 2 * (A * lbc_beta d) * (1 / 2) ^ N := by
  rw [lbf_norm_neg_one_pow_mul]
  exact ((lbm_PiHatN_bounds hDp N).2.2.1 k).trans (lbc_pow_max_le hx0 hx N)

theorem lbm_summable_PiHatN (hDp : lbm_DiagAtW d p A W) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
  Summable.of_norm_bounded (lbc_summable_geom _) (lbm_abs_PiHatN_geom hDp hx0 hx · k)

/-- `|Π̂_p(k)| ≤ 4 A β`. -/
theorem lbm_abs_PiHat_le (hDp : lbm_DiagAtW d p A W) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    |lbc_PiHat d p k| ≤ 4 * (A * lbc_beta d) := by
  have hb := (lbm_abs_PiHatN_geom hDp hx0 hx · k)
  have hs := lbm_summable_PiHatN hDp hx0 hx k
  unfold lbc_PiHat
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine (hs.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- `|Π̂_p(0) - Π̂_p(k)| ≤ 16 A β W(k)`. -/
theorem lbm_abs_PiHat_sub_le (hDp : lbm_DiagAtW d p A W) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) (hW0 : 0 ≤ W k) :
    |lbc_PiHat d p 0 - lbc_PiHat d p k| ≤ 16 * (A * lbc_beta d) * W k := by
  set x := A * lbc_beta d
  have hs : ∀ k', Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k' :=
    lbm_summable_PiHatN hDp hx0 hx
  have hb' : ∀ N, ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N 0 - (-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤
      8 * x * W k * (1 / 2) ^ N := fun N => by
    rw [← mul_sub, lbf_norm_neg_one_pow_mul]
    refine ((lbm_PiHatN_bounds hDp N).2.2.2 k).trans ?_
    have := lbc_pow_max_pred_le hx0 hx N
    nlinarith
  have hsd : Summable fun N =>
      (-1 : ℝ) ^ N * lbc_PiHatN d p N 0 - (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
    (hs 0).sub (hs k)
  unfold lbc_PiHat
  rw [← (hs 0).tsum_sub (hs k), ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsd.norm).trans ?_
  refine (hsd.norm.tsum_le_tsum hb' (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- `|Δ_k Π̂^{(N)}_p(l)| ≤ 2 (A β)^{max(N-1,1)} W(k)`. -/
theorem lbm_abs_lap_PiHatN_le (hDp : lbm_DiagAtW d p A W) (N : ℕ) (k l : Fin d → ℝ) :
    |lsb_lap (lbc_PiHatN d p N) k l| ≤
      2 * ((A * lbc_beta d) ^ max (N - 1) 1 * W k) := by
  obtain ⟨hS, hW⟩ := hDp N
  obtain ⟨hs, -⟩ := lbc_summable_abs_of_le hS
  set f := lbc_Pi d p N
  have hsum : ∀ c : Fin d → ℝ, Summable fun x => f x * Real.cos (htc_dot c x) := fun c =>
    lbc_summable_mul_of_abs hs fun x => lbc_abs_cos_le_two _
  have hw : ∀ x, |Real.cos (htc_dot l x) * (1 - Real.cos (htc_dot k x))| ≤ 2 := fun x => by
    rw [abs_mul]
    calc _ ≤ 1 * 2 := mul_le_mul (Real.abs_cos_le_one _) (lbc_abs_one_sub_cos_le_two _)
          (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hsw := lbc_summable_mul_of_abs hs hw
  have heq : lsb_lap (lbc_PiHatN d p N) k l =
      -2 * ∑' x, f x * (Real.cos (htc_dot l x) * (1 - Real.cos (htc_dot k x))) := by
    unfold lsb_lap lbc_PiHatN
    rw [← (hsum (l + k)).tsum_add (hsum (l - k)), ← (hsum l).tsum_mul_left,
      ← ((hsum (l + k)).add (hsum (l - k))).tsum_sub ((hsum l).mul_left 2),
      ← hsw.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [lbf_dot_add, lbf_dot_sub, Real.cos_add, Real.cos_sub]
    ring
  have hwk : ∀ x, 0 ≤ (1 - Real.cos (htc_dot k x)) * |f x| := fun x =>
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (abs_nonneg _)
  have hsk : Summable fun x => (1 - Real.cos (htc_dot k x)) * |f x| :=
    summable_of_sum_le hwk (hW k)
  rw [heq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsw.norm).trans ?_
  refine (hsw.norm.tsum_le_tsum (fun x => ?_) hsk).trans (hsk.tsum_le_of_sum_le (hW k))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  have := Real.abs_cos_le_one (htc_dot l x)
  have h0 : 0 ≤ 1 - Real.cos (htc_dot k x) := sub_nonneg.mpr (Real.cos_le_one _)
  nlinarith [abs_nonneg (f x), abs_nonneg (Real.cos (htc_dot l x)),
    mul_nonneg h0 (abs_nonneg (f x))]

/-- `|Δ_k Π̂_p(l)| ≤ 32 A β W(k)`. -/
theorem lbm_abs_lap_PiHat_le (hDp : lbm_DiagAtW d p A W)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k l : Fin d → ℝ)
    (hW0 : 0 ≤ W k) :
    |lsb_lap (lbc_PiHat d p) k l| ≤ 2 * (16 * (A * lbc_beta d)) * W k := by
  set x := A * lbc_beta d
  have hs := lbm_summable_PiHatN hDp hx0 hx
  have e : lsb_lap (lbc_PiHat d p) k l =
      ∑' N : ℕ, (-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l := by
    unfold lsb_lap lbc_PiHat
    rw [← (hs (l + k)).tsum_add (hs (l - k)), ← (hs l).tsum_mul_left,
      ← ((hs (l + k)).add (hs (l - k))).tsum_sub ((hs l).mul_left 2)]
    exact tsum_congr fun N => by ring
  have hb : ∀ N : ℕ, ‖(-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l‖ ≤
      16 * x * W k * (1 / 2) ^ N := fun N => by
    rw [lbf_norm_neg_one_pow_mul]
    have h := lbm_abs_lap_PiHatN_le hDp N k l
    have h8 := mul_le_mul_of_nonneg_right (lbc_pow_max_pred_le hx0 hx N) hW0
    nlinarith
  have hsb : Summable fun N : ℕ => (-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l :=
    Summable.of_norm_bounded (lbc_summable_geom _) hb
  rw [e, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsb.norm).trans ?_
  refine (hsb.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- The odd part of `Π̂^{(N)}`: for every `t > 0`,
`|Π̂^{(N)}(l + k) - Π̂^{(N)}(l - k)| ≤ 2t w W(l) + 2 w W(k)/t`, `w = (A β)^{max(N-1,1)}`. -/
theorem lbm_abs_odd_PiHatN_le (hDp : lbm_DiagAtW d p A W) (N : ℕ) (k l : Fin d → ℝ) {t : ℝ}
    (ht : 0 < t) :
    |lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k)| ≤
      2 * t * ((A * lbc_beta d) ^ max (N - 1) 1 * W l) +
        2 * ((A * lbc_beta d) ^ max (N - 1) 1 * W k) / t := by
  obtain ⟨hS, hW⟩ := hDp N
  obtain ⟨hs, -⟩ := lbc_summable_abs_of_le hS
  set f := lbc_Pi d p N
  set w := (A * lbc_beta d) ^ max (N - 1) 1
  have hsum : ∀ c : Fin d → ℝ, Summable fun x => f x * Real.cos (htc_dot c x) := fun c =>
    lbc_summable_mul_of_abs hs fun x => lbc_abs_cos_le_two _
  have hwk : ∀ c : Fin d → ℝ, ∀ x, 0 ≤ (1 - Real.cos (htc_dot c x)) * |f x| := fun c x =>
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (abs_nonneg _)
  have hsk : ∀ c : Fin d → ℝ, Summable fun x => (1 - Real.cos (htc_dot c x)) * |f x| :=
    fun c => summable_of_sum_le (hwk c) (hW c)
  have htk : ∀ c : Fin d → ℝ,
      ∑' x, (1 - Real.cos (htc_dot c x)) * |f x| ≤ w * W c :=
    fun c => (hsk c).tsum_le_of_sum_le (hW c)
  have e : lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k) =
      ∑' x, f x * (Real.cos (htc_dot (l + k) x) - Real.cos (htc_dot (l - k) x)) := by
    unfold lbc_PiHatN
    rw [← (hsum (l + k)).tsum_sub (hsum (l - k))]
    exact tsum_congr fun x => by ring
  set g := fun x => 2 * t * ((1 - Real.cos (htc_dot l x)) * |f x|) +
    2 / t * ((1 - Real.cos (htc_dot k x)) * |f x|) with hg
  have hgs : Summable g := ((hsk l).mul_left _).add ((hsk k).mul_left _)
  have hpt : ∀ x,
      ‖f x * (Real.cos (htc_dot (l + k) x) - Real.cos (htc_dot (l - k) x))‖ ≤ g x :=
    fun x => by
      rw [Real.norm_eq_abs, abs_mul, lbf_dot_add, lbf_dot_sub, hg]
      have := mul_le_mul_of_nonneg_left
        (lbf_abs_cos_add_sub_cos_sub_le (htc_dot l x) (htc_dot k x) ht) (abs_nonneg (f x))
      have e2 : |f x| * (2 * t * (1 - Real.cos (htc_dot l x)) +
          2 * (1 - Real.cos (htc_dot k x)) / t) =
          2 * t * ((1 - Real.cos (htc_dot l x)) * |f x|) +
            2 / t * ((1 - Real.cos (htc_dot k x)) * |f x|) := by ring
      linarith
  have hfs : Summable fun x =>
      f x * (Real.cos (htc_dot (l + k) x) - Real.cos (htc_dot (l - k) x)) :=
    Summable.of_norm_bounded hgs hpt
  rw [e, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hfs.norm).trans ((hfs.norm.tsum_le_tsum hpt hgs).trans ?_)
  rw [hg, ((hsk l).mul_left _).tsum_add ((hsk k).mul_left _), (hsk l).tsum_mul_left,
    (hsk k).tsum_mul_left]
  have a := mul_le_mul_of_nonneg_left (htk l) (by positivity : (0 : ℝ) ≤ 2 * t)
  have b := mul_le_mul_of_nonneg_left (htk k) (by positivity : (0 : ℝ) ≤ 2 / t)
  have e3 : 2 / t * (w * W k) = 2 * (w * W k) / t := by ring
  linarith

/-- The odd part of `Π̂`: `(Π̂(l + k) - Π̂(l - k))² ≤ 16 (16 A β)² W(k) W(l)`. -/
theorem lbm_sq_odd_PiHat_le (hDp : lbm_DiagAtW d p A W)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k l : Fin d → ℝ)
    (hu : 0 ≤ W k) (hv : 0 ≤ W l) :
    (lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k)) ^ 2 ≤
      16 * (16 * (A * lbc_beta d)) ^ 2 * W k * W l := by
  set x := A * lbc_beta d
  have hs := lbm_summable_PiHatN hDp hx0 hx
  have e : lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k) =
      ∑' N : ℕ, (-1 : ℝ) ^ N * (lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k)) := by
    unfold lbc_PiHat
    rw [← (hs (l + k)).tsum_sub (hs (l - k))]
    exact tsum_congr fun N => by ring
  have hf : ∀ t : ℝ, 0 < t → |lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k)| ≤
      t * (32 * x * W l) + 32 * x * W k / t := by
    intro t ht
    set c := 2 * t * W l + 2 * W k / t with hc
    have hc0 : 0 ≤ c := by positivity
    have hb : ∀ N : ℕ,
        ‖(-1 : ℝ) ^ N * (lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k))‖ ≤
        8 * x * c * (1 / 2) ^ N := fun N => by
      rw [lbf_norm_neg_one_pow_mul]
      have h := lbm_abs_odd_PiHatN_le hDp N k l ht
      have h8 := lbc_pow_max_pred_le hx0 hx N
      have e2 : 2 * t * (x ^ max (N - 1) 1 * W l) +
          2 * (x ^ max (N - 1) 1 * W k) / t = x ^ max (N - 1) 1 * c := by
        rw [hc]; ring
      rw [e2] at h
      have := mul_le_mul_of_nonneg_right h8 hc0
      nlinarith
    have hsb := Summable.of_norm_bounded (lbc_summable_geom _) hb
    rw [e, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsb.norm).trans ?_
    refine (hsb.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
    rw [lbc_tsum_geom, hc]; ring
  have := lbf_sq_le_of_forall (by positivity) (by positivity) hf
  nlinarith

end PiW

/-! ## D. The diagram bounds on the `μ_p` weight from the `ℤ^d` diagram sums -/

/-- The diagram sums at one `p`, weighted halves with weight `W` (`ltb_ZdSumsAt` is
`W = 1 - D̂`). -/
def lbm_ZdSumsAtW (d : ℕ) (p A : ℝ) (W : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ n : ℕ,
    (∑ x : lbc_Box d n, (1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2 ≤
        A * lbc_beta d) ∧
    (∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
        ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2) ≤
        A * lbc_beta d * W k) ∧
    ∀ N : ℕ,
      (∑ x : lbc_Box d n,
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ (N + 1)) ∧
      ∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ max N 1 * W k

theorem lbm_zdSumsAt_iff {p A : ℝ} :
    ltb_ZdSumsAt d p A ↔ lbm_ZdSumsAtW d p A (fun k => 1 - htc_Dhat k) :=
  Iff.rfl

/-- Unweighted box bound from the weighted diagram sums at `p`. -/
theorem lbm_boxBound (hT : lzd_BoxTauLe d) {p A : ℝ} {W : (Fin d → ℝ) → ℝ}
    (hS : lbm_ZdSumsAtW d p A W) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n N : ℕ)
    (S : Finset (Site d)) :
    ∑ x ∈ S, |lbc_PiBox d p n N x| ≤ (A * lbc_beta d) ^ max N 1 := by
  have hS' := hS n
  have hA := lzd_sum_PiBox_le p n N (fun _ => 1) (fun _ => zero_le_one) S
  have hB := lzd_box_weighted_le hT hp0 hp1 n N (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hA hB
  refine hA.trans (hB.trans ?_)
  rcases N with _ | N
  · simpa using hS'.1
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show max (N + 1) 1 = N + 1 by omega]
    exact (hS'.2.2 N).1

/-- Weighted box bound from the weighted diagram sums at `p`. -/
theorem lbm_boxBound_cos (hT : lzd_BoxTauLe d) {p A : ℝ} {W : (Fin d → ℝ) → ℝ}
    (hS : lbm_ZdSumsAtW d p A W) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n N : ℕ) (k : Fin d → ℝ)
    (S : Finset (Site d)) :
    ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |lbc_PiBox d p n N x| ≤
      (A * lbc_beta d) ^ max (N - 1) 1 * W k := by
  have hS' := hS n
  have hw := lzd_one_sub_cos_nonneg (d := d) k
  refine (lzd_sum_PiBox_le p n N _ hw S).trans
    ((lzd_box_weighted_le hT hp0 hp1 n N _ hw).trans ?_)
  rcases N with _ | N
  · simpa using hS'.2.1 k
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact (hS'.2.2 N).2 k

/-- **The diagram bounds at `p` with weight `W`** from box convergence at `p`, `lzd_BoxTauLe`
and the weighted diagram sums at `p`. -/
theorem lbm_diagAtW (hT : lzd_BoxTauLe d) {p A : ℝ} {W : (Fin d → ℝ) → ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hconv : ∀ N x, Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 (lbc_Pi d p N x)))
    (hS : lbm_ZdSumsAtW d p A W) : lbm_DiagAtW d p A W := by
  intro N
  refine ⟨fun S => ?_, fun k S => ?_⟩
  · have := lzd_le_of_tendsto (fun _ => 1) (hconv N) S
      (fun n => by simpa using lbm_boxBound hT hS hp0 hp1 n N S)
    simpa using this
  · exact lzd_le_of_tendsto (fun x => 1 - Real.cos (htc_dot k x)) (hconv N) S
      (fun n => lbm_boxBound_cos hT hS hp0 hp1 n N k S)

/-- **The `μ`-weighted diagram sums at `p`** from the proved open bubble (`lzs_bubble`, first
bond `lz2_firstBond`) and the two re-spec'd `Prop`s, for `d ≥ 16`, `A ≥ 256`. -/
theorem lbm_zdSumsAtMu (hd : 16 ≤ d) {K A : ℝ} (hA : 256 ≤ A)
    (hWB : lz2_WeightedBubbleMu d K A) (hDN : lz2_DiagramSumsNMu d K A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8)
    (h3 : lsb_f3 d p ≤ K) : lbm_ZdSumsAtW d p A (lbm_W d p) := by
  intro n
  refine ⟨?_, fun k => hWB p hp0 hp h1 h2 h3 n k, fun N => hDN p hp0 hp h1 h2 h3 n N⟩
  exact (lzs_bubble hd lz2_firstBond hp0 hp h1 h2 n).trans
    (mul_le_mul_of_nonneg_right hA (lbc_beta_nonneg (by omega)))

/-- **The `μ`-weighted diagram bounds at `p`**, `lbm_DiagAtMu d p A`, from `lbc_BoxLimit`,
`lzd_BoxTauLe` and the re-spec'd `Prop`s (the weighted bubble is proved for `d ≥ 32` by
`lwm_weightedBubbleMu`). -/
theorem lbm_diagAtMu (hd : 16 ≤ d) {K A : ℝ} (hA : 256 ≤ A) (hL : lbc_BoxLimit d)
    (hT : lzd_BoxTauLe d) (hWB : lz2_WeightedBubbleMu d K A) (hDN : lz2_DiagramSumsNMu d K A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8)
    (h3 : lsb_f3 d p ≤ K) : lbm_DiagAtMu d p A :=
  lbm_diagAtW hT hp0 (hp.le.trans (tri_pc_le_one d)) ((hL p hp0 hp).1)
    (lbm_zdSumsAtMu hd hA hWB hDN hp0 hp h1 h2 h3)

/-- **The `Π̂` bounds of the lace input on the `μ` weight**: `|Π̂_p(k)| ≤ 4Aβ` and
`|Π̂_p(0) - Π̂_p(k)| ≤ 16 A β (1 - μ_p D̂(k))`; with `A β ≤ 1/64` both are `≤ 1/4`-sized as in
`ltb_LaceInputMu`. -/
theorem lbm_PiHat_bounds_mu (hd : 0 < d) {p A : ℝ} (hDp : lbm_DiagAtMu d p A)
    (hp0 : 0 ≤ p) (hp : p < pc d) (hx0 : 0 ≤ A * lbc_beta d) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (k : Fin d → ℝ) :
    |lbc_PiHat d p k| ≤ 1 / 4 ∧
      |lbc_PiHat d p 0 - lbc_PiHat d p k| ≤ 1 / 4 * (1 - lsb_mu d p * htc_Dhat k) := by
  have hx : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  have hW0 := lbm_W_nonneg hd hp0 hp k
  refine ⟨(lbm_abs_PiHat_le hDp hx0 hx k).trans (by linarith), ?_⟩
  refine (lbm_abs_PiHat_sub_le hDp hx0 hx k hW0).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) hW0

end StatMech.Percolation
