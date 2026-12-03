/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBoxRusso
public import MathlibExt.Probability.Percolation.HalfSpaceSlab

/-!
# The exponents `β` and `δ` under the triangle condition

Consequences of the triangle condition `∇(p_c) < ∞` for Bernoulli bond percolation on `ℤ^d`
beyond `γ = 1` (`TriangleExponents`, `TriangleBoxRusso`): the percolation probability vanishes
linearly, `θ(p) ≍ p - p_c` (`β = 1`), the critical cluster-size tail is
`ℙ_{p_c}(|C(0)| ≥ n) ≍ n^{-1/2}` (`δ = 2`), and `θ(p_c) = 0`. Unconditional and conditional
statements are kept apart.

## i. Overview

The lower half `θ(p) ≥ (p - p_c) / (p (1 - p_c))` is the Duminil-Copin–Tassion mean-field bound
(`sharp_phase_transition`), so `β ≤ 1` holds with no hypothesis for `d ≥ 2`. The matching upper
bound `θ(p) ≤ C (p - p_c)` under the triangle condition is the Barsky–Aizenman theorem, kept as
the named hypothesis `tbd_BarskyAizenmanTheorem`; with it `β = 1`, and monotonicity of `θ` gives
`θ(p_c) = 0`. For `δ`, both tail bounds are named hypotheses (Aizenman–Barsky 1987 below,
unconditional in the literature; Barsky–Aizenman 1991 above, under `∇(p_c) < ∞`); the exponent
statements are proved from them, and `θ(p_c) ≤ ℙ_{p_c}(|C| ≥ n)` gives `θ(p_c) = 0` from the
tail bound alone.

Exponents are stated as limits of log-ratios: `log θ(p) / log (p - p_c) → β` as `p ↓ p_c`, and
`log ℙ_{p_c}(|C| ≥ n) / log n → -1/δ` as `n → ∞`.

## ii. Key results

- `tbd_theta_ge_sub`, `tbd_theta_pos` : `θ(p) ≥ p - p_c > 0` for `p_c < p < 1` (unconditional)
- `tbd_beta_le_one` : `β ≤ 1` for `d ≥ 2` (unconditional)
- `tbd_beta_eq_one` : `β = 1` from `∇(p_c) < ∞` + Barsky–Aizenman
- `tbd_theta_pc_eq_zero`, `tbd_theta_pc_eq_zero_of_tail` : `θ(p_c) = 0` under the triangle
  condition, from either Barsky–Aizenman bound
- `tbd_delta_le_two` : `δ ≤ 2` from the Aizenman–Barsky tail lower bound
- `tbd_delta_eq_two` : `δ = 2` from both tail bounds and `∇(p_c) < ∞`

## iii. Table of contents

- A. Exponents of power laws at `b⁺` and at `∞`
- B. The percolation probability `θ` and the cluster-size tail
- C. `β ≤ 1` unconditionally
- D. `β = 1` and `θ(p_c) = 0` under the triangle condition
- E. `δ = 2` under the triangle condition

## iv. References

- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526
- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Comm. Math. Phys. 343 (2016) 725–745
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Exponents of power laws at `b⁺` and at `∞` -/

/-- `p - b → 0⁺` as `p → b⁺`. -/
theorem tbd_tendsto_sub_nhdsGT (b : ℝ) :
    Tendsto (fun p : ℝ => p - b) (𝓝[>] b) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun p : ℝ => p - b) (𝓝 b) (𝓝 (b - b)) :=
      (continuous_id.sub continuous_const).tendsto b
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact sub_pos.mpr hp

/-- `log (p - b) → -∞` as `p → b⁺`. -/
theorem tbd_tendsto_log_sub (b : ℝ) :
    Tendsto (fun p : ℝ => Real.log (p - b)) (𝓝[>] b) atBot :=
  Real.tendsto_log_nhdsGT_zero.comp (tbd_tendsto_sub_nhdsGT b)

/-- **Exponent at most one.** If `f(p) ≥ k (p - b)` near `b⁺` with `k > 0`, then for every
`ε > 0`, eventually `log f(p) / log (p - b) ≤ 1 + ε`. -/
theorem tbd_log_ratio_le {f : ℝ → ℝ} {b k : ℝ} (hk : 0 < k)
    (hlo : ∀ᶠ p in 𝓝[>] b, k * (p - b) ≤ f p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[>] b, Real.log (f p) / Real.log (p - b) ≤ 1 + ε := by
  have hL := tbd_tendsto_log_sub b
  have hsmall : Tendsto (fun p => Real.log k / Real.log (p - b)) (𝓝[>] b) (𝓝 0) :=
    tendsto_const_nhds.div_atBot hL
  have hev : ∀ᶠ p in 𝓝[>] b, Real.log k / Real.log (p - b) < ε :=
    hsmall.eventually (gt_mem_nhds hε)
  filter_upwards [hlo, hev, hL.eventually_lt_atBot 0, self_mem_nhdsWithin] with p hf hk' hneg hp
  have hpb : 0 < p - b := sub_pos.mpr hp
  have hlog : Real.log k + Real.log (p - b) ≤ Real.log (f p) := by
    rw [← Real.log_mul hk.ne' hpb.ne']
    exact Real.log_le_log (by positivity) hf
  have := div_le_div_of_nonpos_of_le hneg.le hlog
  rw [add_div, div_self hneg.ne] at this
  linarith

/-- **Exponent exactly one.** If `k₁ (p - b) ≤ f(p) ≤ k₂ (p - b)` near `b⁺` with `k₁, k₂ > 0`, then
`log f(p) / log (p - b) → 1` as `p → b⁺`. -/
theorem tbd_log_ratio_tendsto_one {f : ℝ → ℝ} {b k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hlo : ∀ᶠ p in 𝓝[>] b, k₁ * (p - b) ≤ f p) (hhi : ∀ᶠ p in 𝓝[>] b, f p ≤ k₂ * (p - b)) :
    Tendsto (fun p => Real.log (f p) / Real.log (p - b)) (𝓝[>] b) (𝓝 1) := by
  have hL := tbd_tendsto_log_sub b
  have hside : ∀ k : ℝ, Tendsto (fun p => 1 + Real.log k / Real.log (p - b)) (𝓝[>] b) (𝓝 1) := by
    intro k
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atBot hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hside k₂) (hside k₁) ?_ ?_
  · filter_upwards [hlo, hhi, hL.eventually_lt_atBot 0, self_mem_nhdsWithin] with p h1 h2 hneg hp
    have hpb : 0 < p - b := sub_pos.mpr hp
    have hf : 0 < f p := lt_of_lt_of_le (by positivity) h1
    have hlog : Real.log (f p) ≤ Real.log k₂ + Real.log (p - b) := by
      rw [← Real.log_mul hk₂.ne' hpb.ne']
      exact Real.log_le_log hf h2
    have := div_le_div_of_nonpos_of_le hneg.le hlog
    rw [add_div, div_self hneg.ne] at this
    linarith
  · filter_upwards [hlo, hL.eventually_lt_atBot 0, self_mem_nhdsWithin] with p h1 hneg hp
    have hpb : 0 < p - b := sub_pos.mpr hp
    have hlog : Real.log k₁ + Real.log (p - b) ≤ Real.log (f p) := by
      rw [← Real.log_mul hk₁.ne' hpb.ne']
      exact Real.log_le_log (by positivity) h1
    have := div_le_div_of_nonpos_of_le hneg.le hlog
    rw [add_div, div_self hneg.ne] at this
    linarith

/-- `log c / log n - 1/2 → -1/2` as `n → ∞`. -/
theorem tbd_tendsto_side (k : ℝ) :
    Tendsto (fun n : ℕ => Real.log k / Real.log n - 1 / 2) atTop (𝓝 (-1 / 2)) := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := Real.log k)).div_atTop hL
  convert h.sub_const (1 / 2 : ℝ) using 2
  norm_num

/-- `log (c / √n) / log n = log c / log n - 1/2` for `n ≥ 2`. -/
theorem tbd_log_div_sqrt {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < Real.log n) :
    Real.log (c / Real.sqrt n) / Real.log n = Real.log c / Real.log n - 1 / 2 := by
  have hn' : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [this, Real.log_zero] at hn
    exact lt_irrefl 0 hn
  rw [Real.log_div hc.ne' (Real.sqrt_pos.mpr hn').ne', Real.log_sqrt hn'.le]
  field_simp

/-- **Tail exponent, one side.** If `g(n) ≥ c / √n` eventually with `c > 0`, then for every
`ε > 0`, eventually `log g(n) / log n ≥ -1/2 - ε`. -/
theorem tbd_log_ratio_sqrt_ge {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ᶠ n : ℕ in atTop, c / Real.sqrt n ≤ g n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -1 / 2 - ε ≤ Real.log (g n) / Real.log n := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := (tbd_tendsto_side c).eventually (lt_mem_nhds (by linarith : -1 / 2 - ε < -1 / 2))
  filter_upwards [hlo, hev, hL.eventually_gt_atTop 0, eventually_gt_atTop 0]
    with n h1 h2 hpos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < c / Real.sqrt n := div_pos hc (Real.sqrt_pos.mpr hn')
  have := div_le_div_of_nonneg_right (Real.log_le_log hs h1) hpos.le
  rw [tbd_log_div_sqrt hc hpos] at this
  linarith

/-- **Tail exponent `1/2`.** If `c / √n ≤ g(n) ≤ C / √n` eventually with `c, C > 0`, then
`log g(n) / log n → -1/2`. -/
theorem tbd_log_ratio_sqrt_tendsto {g : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ᶠ n : ℕ in atTop, c / Real.sqrt n ≤ g n)
    (hhi : ∀ᶠ n : ℕ in atTop, g n ≤ C / Real.sqrt n) :
    Tendsto (fun n : ℕ => Real.log (g n) / Real.log n) atTop (𝓝 (-1 / 2)) := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tbd_tendsto_side c) (tbd_tendsto_side C)
    ?_ ?_
  · filter_upwards [hlo, hL.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 hpos hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < c / Real.sqrt n := div_pos hc (Real.sqrt_pos.mpr hn')
    have := div_le_div_of_nonneg_right (Real.log_le_log hs h1) hpos.le
    rwa [tbd_log_div_sqrt hc hpos] at this
  · filter_upwards [hlo, hhi, hL.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with n h1 h2 hpos hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < c / Real.sqrt n := div_pos hc (Real.sqrt_pos.mpr hn')
    have := div_le_div_of_nonneg_right (Real.log_le_log (hs.trans_le h1) h2) hpos.le
    rwa [tbd_log_div_sqrt hC hpos] at this

/-! ## B. The percolation probability `θ` and the cluster-size tail -/

/-- The percolation probability `θ(p) = ℙ_p(|C(0)| = ∞)` as a function of a real `p`
(`0` for `p > 1`). -/
noncomputable def tbd_theta (d : ℕ) (p : ℝ) : ℝ :=
  if hp : p.toNNReal ≤ 1 then theta d p.toNNReal hp else 0

/-- The cluster-size tail `ℙ_p(|C(0)| ≥ n)` as a function of a real `p` (`0` for `p > 1`). -/
noncomputable def tbd_tail (d : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  if hp : p.toNNReal ≤ 1 then
    (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp).real
      {ω | (n : ℕ∞) ≤ (cluster d ω (origin d)).encard}
  else 0

theorem tbd_theta_of_le_one {p : ℝ} (hp1 : p ≤ 1) :
    tbd_theta d p = theta d p.toNNReal (by rwa [Real.toNNReal_le_one]) := by
  have h : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  simp [tbd_theta, h]

theorem tbd_theta_nonneg (d : ℕ) (p : ℝ) : 0 ≤ tbd_theta d p := by
  unfold tbd_theta
  split_ifs
  · exact theta_nonneg _ _ _
  · exact le_rfl

theorem tbd_tail_nonneg (d : ℕ) (p : ℝ) (n : ℕ) : 0 ≤ tbd_tail d p n := by
  unfold tbd_tail
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

/-- **`θ` is nondecreasing** on `(-∞, 1]`. -/
theorem tbd_theta_mono {p q : ℝ} (hpq : p ≤ q) (hq1 : q ≤ 1) :
    tbd_theta d p ≤ tbd_theta d q := by
  rw [tbd_theta_of_le_one (hpq.trans hq1), tbd_theta_of_le_one hq1, ← thetaInSet_univ,
    ← thetaInSet_univ]
  exact thetaInSet_mono_p d Set.univ _ _ (Real.toNNReal_le_toNNReal hpq)

/-- **`θ` is below every tail.** `θ(p) ≤ ℙ_p(|C(0)| ≥ n)`: an infinite cluster has at least `n`
sites. -/
theorem tbd_theta_le_tail {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) : tbd_theta d p ≤ tbd_tail d p n := by
  have h : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tbd_theta_of_le_one hp1]
  simp only [tbd_tail, h, dite_true, theta]
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, (Set.encard_eq_top_iff.mpr hω)]
  exact le_top

/-! ## C. `β ≤ 1` unconditionally -/

/-- **Mean-field lower bound** (Duminil-Copin–Tassion): `θ(p) ≥ (p - p_c) / (p (1 - p_c))` for
`p_c < p < 1`, `d ≥ 1`. -/
theorem tbd_theta_ge_meanField (hd : 0 < d) {p : ℝ} (hpc : (pc d : ℝ) < p) (hp1 : p < 1) :
    (p - pc d) / (p * (1 - pc d)) ≤ tbd_theta d p := by
  obtain ⟨heq, -, hmf⟩ := sharp_phase_transition (d := d) hd
  have hp0 : 0 ≤ p := (NNReal.coe_nonneg _).trans hpc.le
  rw [tbd_theta_of_le_one hp1.le]
  have hgt : tildePc d < p.toNNReal := by
    rw [heq]; exact Real.lt_toNNReal_iff_coe_lt.mpr hpc
  have := hmf p.toNNReal (Real.toNNReal_le_one.mpr hp1.le) hgt
    (by rwa [Real.coe_toNNReal _ hp0])
  rw [Real.coe_toNNReal _ hp0, heq] at this
  exact this

/-- **Linear lower bound.** `θ(p) ≥ p - p_c` for `p_c < p < 1`, `d ≥ 1`. -/
theorem tbd_theta_ge_sub (hd : 0 < d) {p : ℝ} (hpc : (pc d : ℝ) < p) (hp1 : p < 1) :
    p - pc d ≤ tbd_theta d p := by
  have hpc0 : (0 : ℝ) ≤ pc d := NNReal.coe_nonneg _
  have hpc1 : (pc d : ℝ) ≤ 1 := tri_pc_le_one d
  have hden : 0 < p * (1 - pc d) := mul_pos (by linarith) (by linarith)
  have hden1 : p * (1 - pc d) ≤ 1 := by nlinarith
  exact (le_div_self (by linarith) hden hden1).trans (tbd_theta_ge_meanField hd hpc hp1)

/-- **`θ > 0` above `p_c`** for `d ≥ 1` and `p_c < p ≤ 1`. -/
theorem tbd_theta_pos (hd : 0 < d) {p : ℝ} (hpc : (pc d : ℝ) < p) (hp1 : p ≤ 1) :
    0 < tbd_theta d p := by
  have hpc1 : (pc d : ℝ) ≤ 1 := tri_pc_le_one d
  obtain ⟨q, hq1, hq2⟩ := exists_between (lt_of_lt_of_le hpc (le_refl p))
  have hq : q < 1 := lt_of_lt_of_le hq2 hp1
  have hpos : 0 < q - pc d := by linarith
  exact hpos.trans_le ((tbd_theta_ge_sub hd hq1 hq).trans (tbd_theta_mono hq2.le hp1))

/-- **`β ≤ 1` unconditionally.** For `d ≥ 2` and every `ε > 0`, eventually as `p ↓ p_c`,
`log θ(p) / log (p - p_c) ≤ 1 + ε`. -/
theorem tbd_beta_le_one (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[>] (pc d : ℝ), Real.log (tbd_theta d p) / Real.log (p - pc d) ≤ 1 + ε := by
  have hpc1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  refine tbd_log_ratio_le one_pos ?_ hε
  filter_upwards [Ioo_mem_nhdsGT hpc1] with p hp
  rw [one_mul]
  exact tbd_theta_ge_sub (by omega) hp.1 hp.2

/-! ## D. `β = 1` and `θ(p_c) = 0` under the triangle condition -/

/-- **Barsky–Aizenman theorem for `θ`** (named hypothesis): under the triangle condition,
`θ(p) ≤ C (p - p_c)` near `p_c⁺`. A theorem in the literature (D. J. Barsky, M. Aizenman,
*Percolation critical exponents under the triangle condition*, Ann. Probab. 19 (1991) 1520–1536),
**not proved here**. -/
def tbd_BarskyAizenmanTheorem (d : ℕ) : Prop :=
  tri_TriangleCondition d → ∃ C > 0, ∀ᶠ p in 𝓝[>] (pc d : ℝ), tbd_theta d p ≤ C * (p - pc d)

/-- **`β = 1` under the triangle condition.** For `d ≥ 2`, the Barsky–Aizenman theorem and
`∇(p_c) < ∞` give `log θ(p) / log (p - p_c) → 1` as `p ↓ p_c`. -/
theorem tbd_beta_eq_one (hd : 2 ≤ d) (hBA : tbd_BarskyAizenmanTheorem d)
    (hT : tri_TriangleCondition d) :
    Tendsto (fun p => Real.log (tbd_theta d p) / Real.log (p - pc d)) (𝓝[>] (pc d : ℝ))
      (𝓝 1) := by
  have hpc1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  obtain ⟨C, hC, hhi⟩ := hBA hT
  refine tbd_log_ratio_tendsto_one one_pos hC ?_ hhi
  filter_upwards [Ioo_mem_nhdsGT hpc1] with p hp
  rw [one_mul]
  exact tbd_theta_ge_sub (by omega) hp.1 hp.2

/-- **No percolation at `p_c` under the triangle condition.** For `d ≥ 2`, the Barsky–Aizenman
bound and `∇(p_c) < ∞` give `θ(p_c) = 0` (by monotonicity of `θ`). -/
theorem tbd_theta_pc_eq_zero (hd : 2 ≤ d) (hBA : tbd_BarskyAizenmanTheorem d)
    (hT : tri_TriangleCondition d) : tbd_theta d (pc d) = 0 := by
  have hpc1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  obtain ⟨C, -, hhi⟩ := hBA hT
  have hlim : Tendsto (fun p : ℝ => C * (p - pc d)) (𝓝[>] (pc d : ℝ)) (𝓝 0) := by
    have : Tendsto (fun p : ℝ => C * (p - pc d)) (𝓝 (pc d : ℝ)) (𝓝 (C * (pc d - pc d))) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).tendsto _
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ p in 𝓝[>] (pc d : ℝ), tbd_theta d (pc d) ≤ C * (p - pc d) := by
    filter_upwards [hhi, Ioo_mem_nhdsGT hpc1] with p hp hp1
    exact (tbd_theta_mono hp1.1.le hp1.2.le).trans hp
  exact le_antisymm (ge_of_tendsto hlim hle) (tbd_theta_nonneg d _)

/-! ## E. `δ = 2` under the triangle condition -/

/-- **Pointwise tail lower bound** (named hypothesis): `ℙ_{p_c}(|C(0)| ≥ n) ≥ c / √n`.
Aizenman–Barsky (Comm. Math. Phys. 108 (1987) 489–526, Theorem 1.2) prove only the generating
function form `M(p_c, h) ≥ c √h` (`tdm_mag_pc_ge_sqrt`); the pointwise form is derived from the
triangle-condition upper bound (Heydenreich–van der Hofstad, Theorem 9.2;
`tbu_aizenmanBarskyTail_of_mag`). **Not proved in this file.** -/
def tbd_AizenmanBarskyTail (d : ℕ) : Prop :=
  ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c / Real.sqrt n ≤ tbd_tail d (pc d) n

/-- **Barsky–Aizenman tail upper bound** (named hypothesis): under the triangle condition,
`ℙ_{p_c}(|C(0)| ≥ n) ≤ C / √n` (Barsky–Aizenman 1991), **not proved here**. -/
def tbd_BarskyAizenmanTail (d : ℕ) : Prop :=
  tri_TriangleCondition d → ∃ C > 0, ∀ n : ℕ, 1 ≤ n → tbd_tail d (pc d) n ≤ C / Real.sqrt n

/-- **`δ ≤ 2`** from the Aizenman–Barsky lower bound: eventually
`log ℙ_{p_c}(|C| ≥ n) / log n ≥ -1/2 - ε`. -/
theorem tbd_delta_le_two (hAB : tbd_AizenmanBarskyTail d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -1 / 2 - ε ≤ Real.log (tbd_tail d (pc d) n) / Real.log n := by
  obtain ⟨c, hc, hlo⟩ := hAB
  exact tbd_log_ratio_sqrt_ge hc ((eventually_ge_atTop 1).mono hlo) hε

/-- **`δ = 2` under the triangle condition.** The two tail bounds give
`log ℙ_{p_c}(|C(0)| ≥ n) / log n → -1/2`, i.e. `ℙ_{p_c}(|C| ≥ n) = n^{-1/δ + o(1)}`, `δ = 2`. -/
theorem tbd_delta_eq_two (hAB : tbd_AizenmanBarskyTail d) (hBA : tbd_BarskyAizenmanTail d)
    (hT : tri_TriangleCondition d) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) := by
  obtain ⟨c, hc, hlo⟩ := hAB
  obtain ⟨C, hC, hhi⟩ := hBA hT
  exact tbd_log_ratio_sqrt_tendsto hc hC ((eventually_ge_atTop 1).mono hlo)
    ((eventually_ge_atTop 1).mono hhi)

/-- **No percolation at `p_c` from the tail bound.** The Barsky–Aizenman tail bound and
`∇(p_c) < ∞` give `θ(p_c) = 0`, since `θ(p_c) ≤ ℙ_{p_c}(|C| ≥ n) ≤ C / √n` for every `n`. -/
theorem tbd_theta_pc_eq_zero_of_tail (hBA : tbd_BarskyAizenmanTail d)
    (hT : tri_TriangleCondition d) : tbd_theta d (pc d) = 0 := by
  obtain ⟨C, -, hhi⟩ := hBA hT
  have hlim : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hs
  have hle : ∀ᶠ n : ℕ in atTop, tbd_theta d (pc d) ≤ C / Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (tbd_theta_le_tail (tri_pc_le_one d) n).trans (hhi n hn)
  exact le_antisymm (ge_of_tendsto hlim hle) (tbd_theta_nonneg d _)


end Percolation

end StatMech
