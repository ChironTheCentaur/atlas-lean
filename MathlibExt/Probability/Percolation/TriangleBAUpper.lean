/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleThetaPc
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Barsky–Aizenman magnetization bound from a ghost second-moment bound

For Bernoulli bond percolation on `ℤ^d`, this file reduces the Barsky–Aizenman upper bound
`M(p_c, h) ≤ C √h` (`tmg_BarskyAizenmanMag`) to one probabilistic input, a lower bound on the
second field derivative of the magnetization, and proves everything else: the field derivatives
of `M` and the differential-inequality (ODE) argument.

## i. Overview

Write `π_m = ℙ_p(|C(0)| = m) = ℙ_p(|C| ≥ m) - ℙ_p(|C| ≥ m + 1)` (`tbu_pm`, `tbu_pm_eq`). Summing
the tail form of `M` by parts gives `M(p, h) = 1 - ∑_m e^{-hm} π_m` for `h > 0` (`tbu_mag_eq`).
Differentiating term by term,

* `∂_h M = H(p, h) := ∑_m m e^{-hm} π_m = 𝔼[|C| e^{-h|C|}; |C| < ∞]` (`tbu_hasDerivAt_mag`),
* `∂_h H = -Q(p, h)`, `Q(p, h) := ∑_m m² e^{-hm} π_m = 𝔼[|C|² e^{-h|C|}; |C| < ∞]`
  (`tbu_hasDerivAt_H`).

The named hypothesis `tbu_GhostSecondMoment` asks, under the triangle condition, for `c > 0` with
`Q(p_c, h) ≥ c H(p_c, h)³` on `(0, 1]`. Then `d/dh (1 / H²) = 2Q / H³ ≥ 2c`, so
`H(p_c, h) ≤ 1 / √(2ch)` (`tbu_ode_sq`). Since `θ(p_c) = 0` under the triangle condition
(`ttp_theta_pc_eq_zero`), `M(p_c, h) → 0` as `h ↓ 0` (`tbu_tendsto_mag`), and integrating
`∂_h M = H ≤ 1 / √(2ch)` gives `M(p_c, h) ≤ √(2h / c)` (`tbu_ode_mag`).

## ii. Key results

- `tbu_mag_eq` : `M(p, h) = ℙ_p(|C| ≥ 0) - ∑_m e^{-hm} ℙ_p(|C| = m)`
- `tbu_hasDerivAt_mag`, `tbu_hasDerivAt_H` : `∂_h M = H`, `∂_h H = -Q`
- `tbu_tendsto_tail`, `tbu_tendsto_mag` : `ℙ_p(|C| ≥ n) → θ(p)` and `M(p, h) → θ(p)` as `h ↓ 0`
- `tbu_ode_sq`, `tbu_ode_mag` : the two differential inequalities, as real analysis
- `tbu_barskyAizenmanMag` : **`tbu_GhostSecondMoment d → tmg_BarskyAizenmanMag d`**, `d ≥ 1`
- `tbu_barskyAizenmanTail`, `tbu_delta_eq_two` : the tail bound and `δ = 2` from it

## iii. Table of contents

- A. Point masses of the cluster size
- B. Field sums and their derivatives
- C. The magnetization as a field sum
- D. Small fields
- E. The differential inequalities
- F. The magnetization bound

## iv. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536
- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation
  models*, J. Stat. Phys. 36 (1984) 107–143
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Point masses of the cluster size -/

/-- The point mass `ℙ_p(|C(0)| = m)`, written as `ℙ_p(|C| ≥ m) - ℙ_p(|C| ≥ m + 1)`
(see `tbu_pm_eq`). -/
noncomputable def tbu_pm (d : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  tbd_tail d p m - tbd_tail d p (m + 1)

theorem tbu_pm_nonneg (p : ℝ) (m : ℕ) : 0 ≤ tbu_pm d p m :=
  sub_nonneg.mpr (tmg_tail_anti p (Nat.le_succ m))

theorem tbu_abs_pm_le (p : ℝ) (m : ℕ) : |tbu_pm d p m| ≤ 1 := by
  rw [abs_of_nonneg (tbu_pm_nonneg p m)]
  unfold tbu_pm
  linarith [tmg_tail_le_one d p m, tbd_tail_nonneg d p (m + 1)]

/-- `tbu_pm` is the point mass: `tbu_pm d p m = ℙ_p(|C(0)| = m)`. -/
theorem tbu_pm_eq {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    tbu_pm d p m = (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal
      (by rwa [Real.toNNReal_le_one])).real {ω | (cluster d ω (origin d)).encard = m} := by
  have h : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal h
  have hset : {ω : ConfigSpace (Sym2 (Site d)) | (m : ℕ∞) ≤ (cluster d ω (origin d)).encard} =
      {ω | (cluster d ω (origin d)).encard = m} ∪
        {ω | ((m + 1 : ℕ) : ℕ∞) ≤ (cluster d ω (origin d)).encard} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    push_cast
    rw [ENat.add_one_le_iff (ENat.natCast_ne_top m), le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint {ω : ConfigSpace (Sym2 (Site d)) | (cluster d ω (origin d)).encard = m}
      {ω | ((m + 1 : ℕ) : ℕ∞) ≤ (cluster d ω (origin d)).encard} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact absurd (ENat.natCast_le_natCast.mp h2) (by omega)
  have hu := measureReal_union (μ := μ) hdisj (ttp_measurableSet_tail (m + 1) (origin d))
  rw [← hset] at hu
  unfold tbu_pm tbd_tail
  simp only [h, ↓reduceDIte]
  change μ.real _ - μ.real _ = _
  linarith

/-! ## B. Field sums and their derivatives -/

/-- The field sum `S_j(a)(h) = ∑_m m^j e^{-hm} a_m`. -/
noncomputable def tbu_fsum (j : ℕ) (a : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ j * Real.exp (-h * m) * a m

theorem tbu_summable (j : ℕ) {a : ℕ → ℝ} (ha : ∀ m, |a m| ≤ 1) {h : ℝ} (hh : 0 < h) :
    Summable fun m : ℕ => (m : ℝ) ^ j * Real.exp (-h * m) * a m := by
  refine Summable.of_norm_bounded (Real.summable_pow_mul_exp_neg_nat_mul j hh) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (ha m)

theorem tbu_fsum_nonneg (j : ℕ) {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (h : ℝ) :
    0 ≤ tbu_fsum j a h :=
  tsum_nonneg fun m => mul_nonneg (by positivity) (ha m)

/-- **Term-by-term differentiation.** For `|a_m| ≤ 1` and `h > 0`, `∂_h S_j(a) = -S_{j+1}(a)`. -/
theorem tbu_hasDerivAt_fsum (j : ℕ) {a : ℕ → ℝ} (ha : ∀ m, |a m| ≤ 1) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (tbu_fsum j a) (-tbu_fsum (j + 1) a h) h := by
  have hr : 0 < h / 2 := half_pos hh
  have hterm : ∀ (m : ℕ) (y : ℝ), HasDerivAt (fun z => (m : ℝ) ^ j * Real.exp (-z * m) * a m)
      (-((m : ℝ) ^ (j + 1) * Real.exp (-y * m) * a m)) y := by
    intro m y
    have h1 : HasDerivAt (fun z : ℝ => -z * m) (-(m : ℝ)) y := by
      simpa using (hasDerivAt_id y).neg.mul_const (m : ℝ)
    have := (h1.exp.const_mul ((m : ℝ) ^ j)).mul_const (a m)
    convert this using 1
    ring
  have hbound : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioi (h / 2) →
      ‖-((m : ℝ) ^ (j + 1) * Real.exp (-y * m) * a m)‖ ≤
        (m : ℝ) ^ (j + 1) * Real.exp (-(h / 2) * m) := by
    intro m y hy
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hy' : h / 2 < y := hy
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (m : ℝ) ^ (j + 1) * Real.exp (-y * m) * |a m|
        ≤ (m : ℝ) ^ (j + 1) * Real.exp (-y * m) := mul_le_of_le_one_right (by positivity) (ha m)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hmem : h ∈ Set.Ioi (h / 2) := by simp only [Set.mem_Ioi]; linarith
  have := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_mul_exp_neg_nat_mul (j + 1) hr)
    isOpen_Ioi isPreconnected_Ioi (fun m y _ => hterm m y) hbound hmem (tbu_summable j ha hh) hmem
  rw [tsum_neg] at this
  exact this

/-! ## C. The magnetization as a field sum -/

/-- The field derivative `H(p, h) = ∑_m m e^{-hm} ℙ_p(|C| = m) = 𝔼_p[|C| e^{-h|C|}; |C| < ∞]`. -/
noncomputable def tbu_H (d : ℕ) (p h : ℝ) : ℝ := tbu_fsum 1 (tbu_pm d p) h

/-- The second moment `Q(p, h) = ∑_m m² e^{-hm} ℙ_p(|C| = m) = 𝔼_p[|C|² e^{-h|C|}; |C| < ∞]`,
`= -∂_h H`. -/
noncomputable def tbu_Q (d : ℕ) (p h : ℝ) : ℝ := tbu_fsum 2 (tbu_pm d p) h

theorem tbu_H_nonneg (p h : ℝ) : 0 ≤ tbu_H d p h :=
  tbu_fsum_nonneg 1 (tbu_pm_nonneg p) h

/-- **Summation by parts.** `M(p, h) = ℙ_p(|C| ≥ 0) - ∑_m e^{-hm} ℙ_p(|C| = m)` for `h > 0`. -/
theorem tbu_mag_eq (p : ℝ) {h : ℝ} (hh : 0 < h) :
    tmg_mag d p h = tbd_tail d p 0 - tbu_fsum 0 (tbu_pm d p) h := by
  set T := tbd_tail d p
  have hT : ∀ m, |T m| ≤ 1 := fun m =>
    abs_le.mpr ⟨by linarith [tbd_tail_nonneg d p m], tmg_tail_le_one d p m⟩
  set f : ℕ → ℝ := fun m => (m : ℝ) ^ 0 * Real.exp (-h * m) * T m
  set g : ℕ → ℝ := fun m => (m : ℝ) ^ 0 * Real.exp (-h * m) * T (m + 1)
  have hf : Summable f := tbu_summable 0 hT hh
  have hg : Summable g := tbu_summable 0 (a := fun m => T (m + 1)) (fun m => hT _) hh
  have hf1 : Summable fun m => f (m + 1) := (summable_nat_add_iff 1).mpr hf
  have hterm : ∀ k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * T (k + 1) = g k - f (k + 1) := by
    intro k
    have e1 : Real.exp (-h) ^ k = Real.exp (-h * k) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have e2 : Real.exp (-h * ((k + 1 : ℕ) : ℝ)) = Real.exp (-h) * Real.exp (-h * k) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    simp only [f, g, e1, e2, pow_zero, one_mul]
    ring
  have hM : tmg_mag d p h = ∑' k, g k - ∑' k, f (k + 1) := by
    unfold tmg_mag
    rw [tsum_congr hterm, hg.tsum_sub hf1]
  have hshift : ∑' k, f k = f 0 + ∑' k, f (k + 1) := hf.tsum_eq_zero_add
  have hf0 : f 0 = T 0 := by simp [f]
  have hS : tbu_fsum 0 (tbu_pm d p) h = ∑' k, f k - ∑' k, g k := by
    unfold tbu_fsum tbu_pm
    rw [← hf.tsum_sub hg]
    exact tsum_congr fun m => by simp only [f, g]; ring
  rw [hM, hS, hshift, hf0]
  ring

/-- **`∂_h M = H`** for `h > 0`. -/
theorem tbu_hasDerivAt_mag (p : ℝ) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (tmg_mag d p) (tbu_H d p h) h := by
  have hd := (tbu_hasDerivAt_fsum 0 (tbu_abs_pm_le (d := d) p) hh).const_sub (tbd_tail d p 0)
  rw [neg_neg] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hh] with s hs
  exact tbu_mag_eq p hs

/-- **`∂_h H = -Q`** for `h > 0`. -/
theorem tbu_hasDerivAt_H (p : ℝ) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (tbu_H d p) (-tbu_Q d p h) h :=
  tbu_hasDerivAt_fsum 1 (tbu_abs_pm_le (d := d) p) hh

/-- `H` vanishes nowhere on `(0, ∞)` once it is positive somewhere there. -/
theorem tbu_H_pos_of_pos (p : ℝ) {s t : ℝ} (hHs : 0 < tbu_H d p s) (ht : 0 < t) :
    0 < tbu_H d p t := by
  by_contra hneg
  push Not at hneg
  have hall : ∀ m : ℕ, (m : ℝ) ^ 1 * Real.exp (-s * m) * tbu_pm d p m = 0 := by
    intro m
    by_contra hm
    have hm0 : 0 < (m : ℝ) ^ 1 * Real.exp (-s * m) * tbu_pm d p m :=
      lt_of_le_of_ne (mul_nonneg (by positivity) (tbu_pm_nonneg p m)) (Ne.symm hm)
    have hmpos : (0 : ℝ) < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hm0
      · exact_mod_cast h0
    have hpm : 0 < tbu_pm d p m := by
      by_contra hp
      push Not at hp
      have : (m : ℝ) ^ 1 * Real.exp (-s * m) * tbu_pm d p m ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
      linarith
    have hle : (m : ℝ) ^ 1 * Real.exp (-t * m) * tbu_pm d p m ≤ tbu_H d p t :=
      (tbu_summable 1 (tbu_abs_pm_le (d := d) p) ht).le_tsum m
        (fun j _ => mul_nonneg (by positivity) (tbu_pm_nonneg p j))
    have : 0 < (m : ℝ) ^ 1 * Real.exp (-t * m) * tbu_pm d p m := by positivity
    linarith
  have : tbu_H d p s = 0 := by
    unfold tbu_H tbu_fsum
    simp only [hall, tsum_zero]
  linarith

/-! ## D. Small fields -/

/-- **The tail tends to `θ`.** `ℙ_p(|C(0)| ≥ n) → θ(p)` as `n → ∞`. -/
theorem tbu_tendsto_tail {p : ℝ} (hp1 : p ≤ 1) :
    Tendsto (tbd_tail d p) atTop (𝓝 (tbd_theta d p)) := by
  have h : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal h
  set s : ℕ → Set (ConfigSpace (Sym2 (Site d))) :=
    fun n => {ω | (n : ℕ∞) ≤ (cluster d ω (origin d)).encard}
  have hanti : Antitone s := fun m n hmn ω hω => by
    simp only [s, Set.mem_ofPred_eq] at hω ⊢
    exact le_trans (by exact_mod_cast hmn) hω
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (ttp_measurableSet_tail n (origin d)).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  have hI : (⋂ n, s n) = {ω | (cluster d ω (origin d)).Infinite} := ttp_iInter_tail (origin d)
  rw [hI] at hlim
  have htheta : tbd_theta d p = μ.real {ω | (cluster d ω (origin d)).Infinite} := by
    rw [tbd_theta_of_le_one hp1, ttp_infinite_eq_theta h (origin d)]
  have htail : tbd_tail d p = fun n => μ.real (s n) := by
    funext n
    unfold tbd_tail
    simp only [h, ↓reduceDIte]
    rfl
  rw [htheta, htail]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim

/-- `M(p, h) ≤ (1 - e^{-hK}) + ℙ_p(|C| ≥ K)` for `p ≤ 1`, `h > 0`. -/
theorem tbu_mag_le_trunc {p : ℝ} (hp1 : p ≤ 1) {h : ℝ} (hh : 0 < h) (K : ℕ) :
    tmg_mag d p h ≤ (1 - Real.exp (-h * K)) + tbd_tail d p K := by
  have hT0 : tbd_tail d p 0 = 1 := by
    have h' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
    unfold tbd_tail
    simp only [h', ↓reduceDIte, Nat.cast_zero, zero_le, Set.ofPred_true]
    simp
  have hsum : ∑ m ∈ Finset.range K, (m : ℝ) ^ 0 * Real.exp (-h * m) * tbu_pm d p m ≤
      tbu_fsum 0 (tbu_pm d p) h :=
    (tbu_summable 0 (tbu_abs_pm_le (d := d) p) hh).sum_le_tsum _
      (fun j _ => mul_nonneg (by positivity) (tbu_pm_nonneg p j))
  have hlow : Real.exp (-h * K) * (tbd_tail d p 0 - tbd_tail d p K) ≤
      ∑ m ∈ Finset.range K, (m : ℝ) ^ 0 * Real.exp (-h * m) * tbu_pm d p m := by
    have htel : tbd_tail d p 0 - tbd_tail d p K = ∑ m ∈ Finset.range K, tbu_pm d p m := by
      unfold tbu_pm
      rw [Finset.sum_range_sub']
    rw [htel, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [pow_zero, one_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (tbu_pm_nonneg p m)
    have : (m : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hm).le
    nlinarith
  rw [tbu_mag_eq p hh, hT0]
  rw [hT0] at hlow
  have he : Real.exp (-h * K) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)])
  have hTK := tbd_tail_nonneg d p K
  have hTK1 := tmg_tail_le_one d p K
  nlinarith [Real.exp_pos (-h * K)]

/-- **Small-field limit.** `M(p, h) → θ(p)` as `h ↓ 0`, for `p ≤ 1`. -/
theorem tbu_tendsto_mag {p : ℝ} (hp1 : p ≤ 1) :
    Tendsto (tmg_mag d p) (𝓝[>] 0) (𝓝 (tbd_theta d p)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ha.trans_le (tmg_theta_le_mag hp1 hh)
  · intro b hb
    set θ := tbd_theta d p
    obtain ⟨K, hK⟩ := ((tendsto_order.1 (tbu_tendsto_tail (d := d) hp1)).2
      ((θ + b) / 2) (by linarith)).exists
    have hcont : Tendsto (fun h : ℝ => 1 - Real.exp (-h * K)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => 1 - Real.exp (-h * K) := by fun_prop
      have h0 := this.tendsto 0
      simp only [neg_zero, zero_mul, Real.exp_zero, sub_self] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    have hev := (tendsto_order.1 hcont).2 ((b - θ) / 2) (by linarith)
    filter_upwards [hev, self_mem_nhdsWithin] with h h1 hh
    have := tbu_mag_le_trunc (d := d) hp1 hh K
    linarith

/-! ## E. The differential inequalities -/

/-- **The `1/H²` inequality.** If `H' = -Q` on `(0, ∞)`, `H > 0` and `Q ≥ c H³` on `(0, h]`,
then `2 c h H(h)² ≤ 1`, i.e. `H(h) ≤ 1 / √(2ch)`. -/
theorem tbu_ode_sq {H Q : ℝ → ℝ} {c h : ℝ} (hh : 0 < h)
    (hder : ∀ s, 0 < s → HasDerivAt H (-Q s) s)
    (hpos : ∀ s, 0 < s → s ≤ h → 0 < H s)
    (hQ : ∀ s, 0 < s → s ≤ h → c * H s ^ 3 ≤ Q s) :
    2 * c * h * H h ^ 2 ≤ 1 := by
  set f : ℝ → ℝ := fun s => (H s ^ 2)⁻¹ - 2 * c * s
  have hfd : ∀ s, 0 < s → s ≤ h → HasDerivAt f
      (-((2 : ℕ) * H s ^ (2 - 1) * -Q s) / (H s ^ 2) ^ 2 - 2 * c * 1) s := by
    intro s hs hsh
    have h2 := ((hder s hs).pow 2).inv (pow_ne_zero 2 (hpos s hs hsh).ne')
    exact h2.sub ((hasDerivAt_id s).const_mul (2 * c))
  have hmono : MonotoneOn f (Set.Ioc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 h) ?_ ?_ ?_
    · exact fun s hs => (hfd s hs.1 hs.2).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun s hs => (hfd s hs.1 hs.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro s hs
      rw [(hfd s hs.1 hs.2.le).deriv]
      have hH := hpos s hs.1 hs.2.le
      have hQs := hQ s hs.1 hs.2.le
      have hH4 : 0 < (H s ^ 2) ^ 2 := by positivity
      have : 2 * c ≤ -((2 : ℕ) * H s ^ (2 - 1) * -Q s) / (H s ^ 2) ^ 2 := by
        rw [le_div_iff₀ hH4]
        push_cast
        have := mul_le_mul_of_nonneg_left hQs (by linarith : (0 : ℝ) ≤ 2 * H s)
        nlinarith
      linarith
  have hbound : ∀ ε, 0 < ε → ε < h → 2 * c * (h - ε) ≤ (H h ^ 2)⁻¹ := by
    intro ε hε hεh
    have := hmono ⟨hε, hεh.le⟩ ⟨hh, le_rfl⟩ hεh.le
    have hpos' : 0 < (H ε ^ 2)⁻¹ := by
      have := hpos ε hε hεh.le
      positivity
    simp only [f] at this
    linarith
  have hlim : Tendsto (fun ε : ℝ => 2 * c * (h - ε)) (𝓝[>] 0) (𝓝 (2 * c * h)) := by
    have : Continuous fun ε : ℝ => 2 * c * (h - ε) := by fun_prop
    have h0 := this.tendsto 0
    simp only [sub_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hX : 2 * c * h ≤ (H h ^ 2)⁻¹ := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hh] with ε hε
    exact hbound ε hε.1 hε.2
  have hHh : 0 < H h ^ 2 := by have := hpos h hh le_rfl; positivity
  calc 2 * c * h * H h ^ 2 ≤ (H h ^ 2)⁻¹ * H h ^ 2 :=
        mul_le_mul_of_nonneg_right hX hHh.le
    _ = 1 := inv_mul_cancel₀ hHh.ne'

/-- **Integrating the `√h` bound.** If `M' = H` on `(0, ∞)`, `H(s) √s ≤ A` on `(0, h]` and
`M(s) → 0` as `s ↓ 0`, then `M(h) ≤ 2 A √h`. -/
theorem tbu_ode_mag {M H : ℝ → ℝ} {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h)
    (hder : ∀ s, 0 < s → HasDerivAt M (H s) s)
    (hH : ∀ s, 0 < s → s ≤ h → H s * Real.sqrt s ≤ A)
    (hlim : Tendsto M (𝓝[>] 0) (𝓝 0)) :
    M h ≤ 2 * A * Real.sqrt h := by
  set g : ℝ → ℝ := fun s => M s - 2 * A * Real.sqrt s
  have hgd : ∀ s, 0 < s → HasDerivAt g (H s - 2 * A * (1 / (2 * Real.sqrt s))) s := fun s hs =>
    (hder s hs).sub ((Real.hasDerivAt_sqrt hs.ne').const_mul (2 * A))
  have hanti : AntitoneOn g (Set.Ioc 0 h) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 h) ?_ ?_ ?_
    · exact fun s hs => (hgd s hs.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun s hs => (hgd s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro s hs
      rw [(hgd s hs.1).deriv]
      have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
      have h1 : 2 * A * (1 / (2 * Real.sqrt s)) = A / Real.sqrt s := by
        field_simp
      rw [h1, sub_nonpos, le_div_iff₀ hsq]
      exact hH s hs.1 hs.2.le
  have hbound : ∀ ε, 0 < ε → ε < h → M h - 2 * A * Real.sqrt h ≤ M ε := by
    intro ε hε hεh
    have := hanti ⟨hε, hεh.le⟩ ⟨hh, le_rfl⟩ hεh.le
    simp only [g] at this
    have : 0 ≤ 2 * A * Real.sqrt ε := by positivity
    linarith
  have : M h - 2 * A * Real.sqrt h ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hh] with ε hε
    exact hbound ε hε.1 hε.2
  linarith

/-! ## F. The magnetization bound -/

/-- **Ghost second-moment bound** (named hypothesis): under the triangle condition there is
`c > 0` with `Q(p_c, h) ≥ c H(p_c, h)³` for `0 < h ≤ 1`, i.e.
`𝔼_{p_c}[|C|² e^{-h|C|}; |C| < ∞] ≥ c 𝔼_{p_c}[|C| e^{-h|C|}; |C| < ∞]³`.
The ghost-field analogue of the Aizenman–Newman lower bound `𝔼|C|² ≥ c (𝔼|C|)³` (a tree-graph
bound reversed with triangle-diagram error terms); it is the input from which Barsky–Aizenman's
`δ = 2` follows by the differential inequality below. **Not proved here**, and not claimed to
be a lemma stated in that form in the literature. -/
def tbu_GhostSecondMoment (d : ℕ) : Prop :=
  tri_TriangleCondition d → ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
    c * tbu_H d (pc d) h ^ 3 ≤ tbu_Q d (pc d) h

/-- **`H(p_c, h) √h ≤ 1 / √(2c)`** on `(0, 1]` from the ghost second-moment bound. -/
theorem tbu_H_sqrt_le {p c : ℝ} (hc : 0 < c)
    (hQ : ∀ h : ℝ, 0 < h → h ≤ 1 → c * tbu_H d p h ^ 3 ≤ tbu_Q d p h)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    tbu_H d p s * Real.sqrt s ≤ Real.sqrt (1 / (2 * c)) := by
  rcases (tbu_H_nonneg (d := d) p s).lt_or_eq with hpos | hzero
  · have hsq := tbu_ode_sq (H := tbu_H d p) (Q := tbu_Q d p) hs
      (fun t ht => tbu_hasDerivAt_H p ht) (fun t ht _ => tbu_H_pos_of_pos p hpos ht)
      (fun t ht hts => hQ t ht (hts.trans hs1))
    have hnn : 0 ≤ tbu_H d p s * Real.sqrt s := mul_nonneg hpos.le (Real.sqrt_nonneg s)
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hs.le, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [← hzero, zero_mul]
    exact Real.sqrt_nonneg _

/-- **The Barsky–Aizenman magnetization bound from the ghost second-moment bound.** For `d ≥ 1`,
`tbu_GhostSecondMoment d` gives `M(p_c, h) ≤ C √h` on `(0, 1]` under the triangle condition,
with `C = 2 / √(2c)`. -/
theorem tbu_barskyAizenmanMag (hd : 1 ≤ d) (hG : tbu_GhostSecondMoment d) :
    tmg_BarskyAizenmanMag d := by
  intro hT
  obtain ⟨c, hc, hQ⟩ := hG hT
  set A := Real.sqrt (1 / (2 * c))
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  refine ⟨2 * A, by positivity, fun h hh hh1 => ?_⟩
  have hlim : Tendsto (tmg_mag d (pc d)) (𝓝[>] 0) (𝓝 0) := by
    have := tbu_tendsto_mag (d := d) (tri_pc_le_one d)
    rwa [ttp_theta_pc_eq_zero hd hT] at this
  exact tbu_ode_mag hA.le hh (fun s hs => tbu_hasDerivAt_mag (pc d) hs)
    (fun s hs hsh => tbu_H_sqrt_le hc hQ hs (hsh.trans hh1)) hlim

/-- **Tail upper bound** `ℙ_{p_c}(|C| ≥ n) ≤ C / √n` from the ghost second-moment bound. -/
theorem tbu_barskyAizenmanTail (hd : 1 ≤ d) (hG : tbu_GhostSecondMoment d) :
    tbd_BarskyAizenmanTail d :=
  tmg_tail_of_mag (tbu_barskyAizenmanMag hd hG)

/-- **`δ = 2`** from the Aizenman–Barsky lower tail, the ghost second-moment bound and
`∇(p_c) < ∞`. -/
theorem tbu_delta_eq_two (hd : 1 ≤ d) (hAB : tbd_AizenmanBarskyTail d)
    (hG : tbu_GhostSecondMoment d) (hT : tri_TriangleCondition d) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tmg_delta_eq_two hAB (tbu_barskyAizenmanMag hd hG) hT

end Percolation

end StatMech
