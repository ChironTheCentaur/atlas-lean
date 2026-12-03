/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleThetaPc
public import MathlibExt.Probability.Percolation.TriangleDeltaMag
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
`∂_h M = H ≤ 1 / √(2ch)` gives `M(p_c, h) ≤ √(2h / c)` (`tbu_ode_mag`). That second-moment form is
not stated in any source we could read.

The literature's input (section G) is Heydenreich–van der Hofstad Lemma 9.1 (= Borgs et al.
Lemma 5.5), a variant of the Barsky–Aizenman inequality, named `tbu_HvdHLemma91`: at `p_c`,
`κ M² H ≤ M` with an explicit `κ(p_c)` built from `∇_{p_c}^max = sup_x (∇_{p_c}(x) - δ_{0,x})`
(`tbu_triMax`, `tbu_kappa`). When `∇_{p_c}^max < ∞` and `κ(p_c) > 0` (a smallness condition on the
triangle), `∂_h M² = 2MH ≤ 2/κ`, so `M(p_c, h) ≤ √(2h/κ)` (`tbu_ode_magSq`,
`tbu_barskyAizenmanMag_of_HvdH`). Section H turns any bound `M(p_c, h) ≤ C √h` into the pointwise
lower tail `ℙ_{p_c}(|C| ≥ n) ≥ c / √n` for every `n ≥ 1` (Heydenreich–van der Hofstad (9.2.7),
`tbu_mag_le_tail_add`, `tbu_aizenmanBarskyTail_of_mag`), so `δ = 2` needs no lower-tail
hypothesis (`tbu_delta_eq_two_of_mag`).

## ii. Key results

- `tbu_mag_eq` : `M(p, h) = ℙ_p(|C| ≥ 0) - ∑_m e^{-hm} ℙ_p(|C| = m)`
- `tbu_hasDerivAt_mag`, `tbu_hasDerivAt_H` : `∂_h M = H`, `∂_h H = -Q`
- `tbu_tendsto_tail`, `tbu_tendsto_mag` : `ℙ_p(|C| ≥ n) → θ(p)` and `M(p, h) → θ(p)` as `h ↓ 0`
- `tbu_ode_sq`, `tbu_ode_mag` : the two differential inequalities, as real analysis
- `tbu_barskyAizenmanMag` : **`tbu_GhostSecondMoment d → tmg_BarskyAizenmanMag d`**, `d ≥ 1`
- `tbu_barskyAizenmanTail`, `tbu_delta_eq_two` : the tail bound and `δ = 2` from it
- `tbu_barskyAizenmanMag_of_HvdH` : **Lemma 9.1 + `∇_{p_c}^max < ∞` + `κ(p_c) > 0` →
  `tmg_BarskyAizenmanMag d`**, `d ≥ 1`
- `tbu_aizenmanBarskyTail_of_mag` : `M(p_c, h) ≤ C √h` → pointwise `ℙ_{p_c}(|C| ≥ n) ≥ c / √n`,
  `d ≥ 2`, no other hypothesis
- `tbu_delta_eq_two_of_mag`, `tbu_delta_eq_two_of_HvdH`, `tbu_delta_eq_two_of_ghost` : `δ = 2`

## iii. Table of contents

- A. Point masses of the cluster size
- B. Field sums and their derivatives
- C. The magnetization as a field sum
- D. Small fields
- E. The differential inequalities
- F. The magnetization bound
- G. The Heydenreich–van der Hofstad form of the Barsky–Aizenman inequality
- H. The pointwise lower tail from the magnetization bound

## iv. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536
- M. Heydenreich, R. van der Hofstad, *Progress in high-dimensional percolation and random
  graphs*, CRM Short Courses, Springer (2017), Lemma 9.1, Theorem 9.2, §9.4
- C. Borgs, J. T. Chayes, R. van der Hofstad, G. Slade, J. Spencer, *Random subgraphs of finite
  graphs I*, Random Structures Algorithms 27 (2005) 137–184, Lemma 5.5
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

/-! ## G. The Heydenreich–van der Hofstad form of the Barsky–Aizenman inequality

Heydenreich–van der Hofstad (2017), Lemma 9.1 (= Borgs–Chayes–van der Hofstad–Slade–Spencer,
Lemma 5.5), a variant of the Barsky–Aizenman inequality: for `p ∈ [0, p_c]` and ghost probability
`γ ∈ (0, 1)`, `M ≥ κ(p) (1 - γ) M² ∂M/∂γ`. With `γ = 1 - e^{-h}`, `(1 - γ) ∂_γ M = ∂_h M = H`, so
at `p_c` it reads `κ M² H ≤ M`. When `κ(p_c) > 0` this gives `κ M H ≤ 1`, hence
`∂_h M² = 2 M H ≤ 2 / κ` and `M(p_c, h) ≤ √(2h / κ)`. -/

/-- The open triangle `∇_p(x) = ∑_{u, v} τ_p(0, u) τ_p(u, v) τ_p(v, x)` (Heydenreich–van der
Hofstad (4.2.1)); `tbu_triAt d p 0 = tri_triangle d p`. -/
noncomputable def tbu_triAt (d : ℕ) (p : ℝ) (x : Site d) : ℝ≥0∞ :=
  ∑' u : Site d, ∑' v : Site d, ENNReal.ofReal (tri_conn d p (origin d) u) *
    ENNReal.ofReal (tri_conn d p u v) * ENNReal.ofReal (tri_conn d p v x)

/-- `∇_p^max = sup_x (∇_p(x) - δ_{0,x})` (Heydenreich–van der Hofstad (9.1.2)). -/
noncomputable def tbu_triMax (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ x : Site d, (tbu_triAt d p x - if x = origin d then 1 else 0)

/-- `κ(p)` of Heydenreich–van der Hofstad (9.1.6), as a function of `p` and of the value `T` of
`∇_p^max`: `κ = [C(2d, 2) p² (1 - p)^{2d - 2} ((1 - T)² - T) - p - T] 2dp`. -/
noncomputable def tbu_kappa (d : ℕ) (p T : ℝ) : ℝ :=
  (((2 * d).choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (2 * d - 2) * ((1 - T) ^ 2 - T) - p - T) *
    (2 * d * p)

/-- **Heydenreich–van der Hofstad Lemma 9.1 at `p = p_c`** (named hypothesis), in the field
variable `h`: if `∇_{p_c}^max < ∞` then `κ(p_c) M(p_c, h)² H(p_c, h) ≤ M(p_c, h)` for `h > 0`.
Stated there (p. 109) for `p ∈ [0, p_c]` and proved in its §9.4 following Borgs et al.
(arXiv math/0401069, Lemma 5.5, whose `κ` has `(1 - ∇^max)³` in place of
`(1 - ∇^max)² - ∇^max`). The Barsky–Aizenman 1991 original was not read. **Not proved here.** -/
def tbu_HvdHLemma91 (d : ℕ) : Prop :=
  tbu_triMax d (pc d) < ⊤ → ∀ h : ℝ, 0 < h →
    tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal * tmg_mag d (pc d) h ^ 2 *
      tbu_H d (pc d) h ≤ tmg_mag d (pc d) h

theorem tbu_triAt_origin (p : ℝ) : tbu_triAt d p (origin d) = tri_triangle d p := rfl

/-- `∇_p^max < ∞` implies the triangle condition at `p`. -/
theorem tbu_triangle_lt_top_of_triMax {p : ℝ} (h : tbu_triMax d p < ⊤) :
    tri_triangle d p < ⊤ := by
  have h1 : tbu_triAt d p (origin d) - 1 ≤ tbu_triMax d p := by
    unfold tbu_triMax
    exact le_iSup_of_le (origin d) (by simp)
  rw [← tbu_triAt_origin]
  have h2 : tbu_triAt d p (origin d) ≤ tbu_triMax d p + 1 := tsub_le_iff_right.mp h1
  exact lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨h, ENNReal.one_lt_top⟩)

/-- **The squared-magnetization ODE.** If `M' = H` on `(0, ∞)`, `κ M H ≤ 1` on `(0, h]` with
`κ > 0`, and `M → 0` at `0⁺`, then `M(h)² ≤ 2h / κ`. -/
theorem tbu_ode_magSq {M H : ℝ → ℝ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hder : ∀ s, 0 < s → HasDerivAt M (H s) s)
    (hMH : ∀ s, 0 < s → s ≤ h → κ * (M s * H s) ≤ 1)
    (hlim : Tendsto M (𝓝[>] 0) (𝓝 0)) :
    M h ^ 2 ≤ 2 * h / κ := by
  set g : ℝ → ℝ := fun s => M s ^ 2 - 2 / κ * s
  have hgd : ∀ s, 0 < s → HasDerivAt g (2 * M s * H s - 2 / κ) s := by
    intro s hs
    have key : HasDerivAt (fun t => M t * M t - 2 / κ * t) (H s * M s + M s * H s - 2 / κ * 1) s :=
      ((hder s hs).mul (hder s hs)).sub ((hasDerivAt_id' s).const_mul (2 / κ))
    convert key using 1
    · funext t; simp only [g, sq]
    · ring
  have hanti : AntitoneOn g (Set.Ioc 0 h) := by
    have hcont : ContinuousOn g (Set.Ioc 0 h) := fun s hs =>
      (hgd s hs.1).continuousAt.continuousWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 h) hcont ?_ ?_
    · intro s hs
      rw [interior_Ioc] at hs
      exact (hgd s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioc] at hs
      rw [(hgd s hs.1).deriv]
      have := hMH s hs.1 hs.2.le
      have h3 : M s * H s ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith
      have h4 : 2 * M s * H s ≤ 2 / κ := by
        calc 2 * M s * H s = 2 * (M s * H s) := by ring
          _ ≤ 2 * (1 / κ) := by linarith
          _ = 2 / κ := by ring
      linarith
  have hgl : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s => M s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim.pow 2
    have h2 : Tendsto (fun s : ℝ => 2 / κ * s) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => 2 / κ * s) (𝓝 0) (𝓝 (2 / κ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using h1.sub h2
  have hle : g h ≤ 0 := by
    refine ge_of_tendsto hgl ?_
    filter_upwards [Ioo_mem_nhdsGT hh] with ε hε
    exact hanti ⟨hε.1, hε.2.le⟩ ⟨hh, le_rfl⟩ hε.2.le
  have : M h ^ 2 - 2 / κ * h ≤ 0 := hle
  have h5 : 2 / κ * h = 2 * h / κ := by ring
  linarith

/-- From Lemma 9.1: `κ(p_c) M(p_c, h) H(p_c, h) ≤ 1` for `h > 0` (trivial when `κ ≤ 0`). -/
theorem tbu_magSusc_le_of_HvdH (hL : tbu_HvdHLemma91 d) (hfin : tbu_triMax d (pc d) < ⊤)
    {h : ℝ} (hh : 0 < h) :
    tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal *
      (tmg_mag d (pc d) h * tbu_H d (pc d) h) ≤ 1 := by
  set κ := tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal
  have hL' := hL hfin h hh
  rcases (tmg_mag_nonneg d (pc d) hh).lt_or_eq with hM | hM
  · have : κ * (tmg_mag d (pc d) h * tbu_H d (pc d) h) * tmg_mag d (pc d) h ≤
        1 * tmg_mag d (pc d) h := by nlinarith
    exact le_of_mul_le_mul_right this hM
  · rw [← hM, zero_mul, mul_zero]; exact zero_le_one

/-- **`M(p_c, h)² ≤ 2h / κ(p_c)`** for `d ≥ 1` and `h > 0`, from Lemma 9.1, `∇_{p_c}^max < ∞` and
`κ(p_c) > 0`. -/
theorem tbu_mag_sq_le_of_HvdH (hd : 1 ≤ d) (hL : tbu_HvdHLemma91 d)
    (hfin : tbu_triMax d (pc d) < ⊤)
    (hκ : 0 < tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal) {h : ℝ} (hh : 0 < h) :
    tmg_mag d (pc d) h ^ 2 ≤ 2 * h / tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal := by
  have hT : tri_TriangleCondition d := tbu_triangle_lt_top_of_triMax hfin
  have hlim : Tendsto (tmg_mag d (pc d)) (𝓝[>] 0) (𝓝 0) := by
    have := tbu_tendsto_mag (d := d) (tri_pc_le_one d)
    rwa [ttp_theta_pc_eq_zero hd hT] at this
  exact tbu_ode_magSq hκ hh (fun s hs => tbu_hasDerivAt_mag (pc d) hs)
    (fun s hs _ => tbu_magSusc_le_of_HvdH hL hfin hs) hlim

/-- **The Barsky–Aizenman magnetization bound from Lemma 9.1** when `∇_{p_c}^max < ∞` and
`κ(p_c) > 0`, `d ≥ 1`. -/
theorem tbu_barskyAizenmanMag_of_HvdH (hd : 1 ≤ d) (hL : tbu_HvdHLemma91 d)
    (hfin : tbu_triMax d (pc d) < ⊤)
    (hκ : 0 < tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal) :
    tmg_BarskyAizenmanMag d := by
  intro _
  set κ := tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal
  refine ⟨Real.sqrt (2 / κ), Real.sqrt_pos.mpr (by positivity), fun h hh _ => ?_⟩
  have hsq := tbu_mag_sq_le_of_HvdH hd hL hfin hκ hh
  rw [← Real.sqrt_mul (by positivity)]
  rw [← Real.sqrt_sq (tmg_mag_nonneg d (pc d) hh)]
  refine Real.sqrt_le_sqrt ?_
  calc tmg_mag d (pc d) h ^ 2 ≤ 2 * h / κ := hsq
    _ = 2 / κ * h := by ring

/-! ## H. The pointwise lower tail from the magnetization bound

Heydenreich–van der Hofstad (9.2.7): `ℙ(|C| ≥ n) ≥ M(h) - h e^{h̃ n} M(h̃) / (1 - e^{-h̃})`
(here in the field variable `h`), and with `h̃ = 1/n`, the upper bound `M(p_c, 1/n) ≤ C/√n` and the
unconditional lower bound `M(p_c, h) ≥ c √h` (`tdm_mag_pc_ge_sqrt`) it gives
`ℙ_{p_c}(|C| ≥ n) ≥ c' / √n` for every `n ≥ 1`. -/

/-- `M(p, h) ≤ ℙ_p(|C| ≥ n) + h e^{h̃ n} M(p, h̃) / (1 - e^{-h̃})` for `h, h̃ > 0`. -/
theorem tbu_mag_le_tail_add (p : ℝ) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') (n : ℕ) :
    tmg_mag d p h ≤ tbd_tail d p n +
      h * Real.exp (h' * n) * tmg_mag d p h' / (1 - Real.exp (-h')) := by
  set T := fun k : ℕ => tbd_tail d p (k + 1)
  set S := ∑ k ∈ Finset.range n, T k
  have hT0 : ∀ k, 0 ≤ T k := fun k => tbd_tail_nonneg d p _
  have hw' : 0 < 1 - Real.exp (-h') := sub_pos.mpr (tmg_exp_neg_lt_one hh')
  -- the head of `M(h)` is at most `h S`
  have hsplit := (tmg_summable d p hh).sum_add_tsum_nat_add n
  have hhead : ∑ k ∈ Finset.range n, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * T k ≤ h * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 1 - Real.exp (-h) ≤ h := by linarith [Real.add_one_le_exp (-h)]
    have h2 : Real.exp (-h) ^ k ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (tmg_exp_neg_lt_one hh).le
    have h3 : (1 - Real.exp (-h)) * Real.exp (-h) ^ k ≤ h :=
      (mul_le_of_le_one_right (sub_nonneg.mpr (tmg_exp_neg_lt_one hh).le) h2).trans h1
    exact mul_le_mul_of_nonneg_right h3 (hT0 k)
  have htail : ∑' k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ (k + n) * T (k + n) ≤
      tbd_tail d p n := by
    calc ∑' k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ (k + n) * T (k + n)
        ≤ ∑' k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d p n := by
          refine Summable.tsum_le_tsum (fun k => ?_) ?_ ((tmg_summable_weight hh).mul_right _)
          · refine mul_le_mul ?_ (tmg_tail_anti p (by omega)) (hT0 _) (tmg_weight_nonneg hh k)
            refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (tmg_exp_neg_lt_one hh).le)
            exact pow_le_pow_of_le_one (Real.exp_pos _).le (tmg_exp_neg_lt_one hh).le (by omega)
          · exact (summable_nat_add_iff n).mpr (tmg_summable d p hh)
      _ = tbd_tail d p n := by rw [tsum_mul_right, tmg_tsum_weight hh, one_mul]
  -- `M(h̃) ≥ (1 - e^{-h̃}) e^{-h̃ n} S`
  have hM' : (1 - Real.exp (-h')) * Real.exp (-(h' * n)) * S ≤ tmg_mag d p h' := by
    calc (1 - Real.exp (-h')) * Real.exp (-(h' * n)) * S
        ≤ ∑ k ∈ Finset.range n, (1 - Real.exp (-h')) * Real.exp (-h') ^ k * T k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          refine mul_le_mul_of_nonneg_right ?_ (hT0 k)
          refine mul_le_mul_of_nonneg_left ?_ hw'.le
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hk).le
          nlinarith
      _ ≤ tmg_mag d p h' :=
          (tmg_summable d p hh').sum_le_tsum _ fun k _ =>
            mul_nonneg (tmg_weight_nonneg hh' k) (hT0 k)
  have hS : S ≤ Real.exp (h' * n) * tmg_mag d p h' / (1 - Real.exp (-h')) := by
    rw [le_div_iff₀ hw']
    have he : Real.exp (h' * n) * Real.exp (-(h' * n)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 ≤ Real.exp (h' * n) := (Real.exp_pos _).le
    calc S * (1 - Real.exp (-h')) = Real.exp (h' * n) *
          ((1 - Real.exp (-h')) * Real.exp (-(h' * n)) * S) := by
          rw [show Real.exp (h' * n) * ((1 - Real.exp (-h')) * Real.exp (-(h' * n)) * S) =
            (Real.exp (h' * n) * Real.exp (-(h' * n))) * ((1 - Real.exp (-h')) * S) by ring, he]
          ring
      _ ≤ Real.exp (h' * n) * tmg_mag d p h' := mul_le_mul_of_nonneg_left hM' hpos
  have hmag : tmg_mag d p h = ∑ k ∈ Finset.range n, (1 - Real.exp (-h)) * Real.exp (-h) ^ k * T k +
      ∑' k : ℕ, (1 - Real.exp (-h)) * Real.exp (-h) ^ (k + n) * T (k + n) := hsplit.symm
  have hhS : h * S ≤ h * (Real.exp (h' * n) * tmg_mag d p h' / (1 - Real.exp (-h'))) :=
    mul_le_mul_of_nonneg_left hS hh.le
  rw [hmag]
  calc _ ≤ h * S + tbd_tail d p n := add_le_add hhead htail
    _ ≤ h * (Real.exp (h' * n) * tmg_mag d p h' / (1 - Real.exp (-h'))) + tbd_tail d p n := by
        linarith
    _ = _ := by ring

/-- `1 - e^{-x} ≥ (1 - e^{-1}) x` for `x ∈ [0, 1]` (concavity). -/
theorem tbu_one_sub_exp_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-1)) * x ≤ 1 - Real.exp (-x) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) (sub_nonneg.mpr hx1)
    hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at h
  linarith

/-- **The pointwise Aizenman–Barsky lower tail from the magnetization bound.** For `d ≥ 2`, under
the triangle condition, `M(p_c, h) ≤ C √h` gives `ℙ_{p_c}(|C| ≥ n) ≥ c' / √n` for every `n ≥ 1`
(Heydenreich–van der Hofstad, proof of Theorem 9.2, (9.2.7)–(9.2.11)). -/
theorem tbu_aizenmanBarskyTail_of_mag (hd : 2 ≤ d) (hM : tmg_BarskyAizenmanMag d)
    (hT : tri_TriangleCondition d) : tbd_AizenmanBarskyTail d := by
  obtain ⟨c, hc, hlo⟩ := tdm_mag_pc_ge_sqrt hd
  obtain ⟨C, hC, hhi⟩ := hM hT
  set e1 := 1 - Real.exp (-1) with he1
  have he1p : 0 < e1 := tmg_one_sub_exp_pos
  set K := Real.exp 1 * C / e1 with hK
  have hKp : 0 < K := by positivity
  set s := min 1 (c / (2 * K)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hKs : K * s ≤ c / 2 := by
    have : s ≤ c / (2 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨c * s / 2, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  set h := s ^ 2 / n with hhdef
  have hh : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [div_le_one hn0]; nlinarith
  set h' := 1 / (n : ℝ) with hh'def
  have hh' : 0 < h' := by positivity
  have hh'1 : h' ≤ 1 := by rw [div_le_one hn0]; exact hn1
  have key := tbu_mag_le_tail_add (d := d) (pc d) hh hh' n
  have he : Real.exp (h' * n) = Real.exp 1 := by
    congr 1; rw [hh'def]; field_simp
  have hden : e1 * h' ≤ 1 - Real.exp (-h') := tbu_one_sub_exp_ge hh'.le hh'1
  have hsq' : Real.sqrt h' = 1 / Real.sqrt n := by
    rw [hh'def, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsq : Real.sqrt h = s / Real.sqrt n := by
    rw [hhdef, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs0.le]
  have hMh' : tmg_mag d (pc d) h' ≤ C / Real.sqrt n := by
    have := hhi h' hh' hh'1
    rwa [hsq', mul_one_div] at this
  have hMh : c * s / Real.sqrt n ≤ tmg_mag d (pc d) h := by
    have := hlo h hh hh1
    rwa [hsq, ← mul_div_assoc] at this
  have hB : h * Real.exp (h' * n) * tmg_mag d (pc d) h' / (1 - Real.exp (-h')) ≤
      K * s ^ 2 / Real.sqrt n := by
    rw [he]
    have hnum : 0 ≤ h * Real.exp 1 * tmg_mag d (pc d) h' :=
      mul_nonneg (by positivity) (tmg_mag_nonneg d (pc d) hh')
    calc h * Real.exp 1 * tmg_mag d (pc d) h' / (1 - Real.exp (-h'))
        ≤ h * Real.exp 1 * tmg_mag d (pc d) h' / (e1 * h') :=
          div_le_div_of_nonneg_left hnum (by positivity) hden
      _ ≤ h * Real.exp 1 * (C / Real.sqrt n) / (e1 * h') := by
          gcongr
      _ = K * s ^ 2 / Real.sqrt n := by
          rw [hhdef, hh'def, hK]; field_simp
  have hfin : c * s / Real.sqrt n - K * s ^ 2 / Real.sqrt n ≤ tbd_tail d (pc d) n := by
    linarith
  have hgoal : c * s / 2 / Real.sqrt n ≤ c * s / Real.sqrt n - K * s ^ 2 / Real.sqrt n := by
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hsn.le
    nlinarith
  exact hgoal.trans hfin

/-- **`δ = 2` from the magnetization bound alone** (`d ≥ 2`, triangle condition): the lower tail is
no longer a hypothesis (`tbu_aizenmanBarskyTail_of_mag`). -/
theorem tbu_delta_eq_two_of_mag (hd : 2 ≤ d) (hM : tmg_BarskyAizenmanMag d)
    (hT : tri_TriangleCondition d) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tmg_delta_eq_two (tbu_aizenmanBarskyTail_of_mag hd hM hT) hM hT

/-- **`δ = 2` from Heydenreich–van der Hofstad Lemma 9.1** (`d ≥ 2`), when `∇_{p_c}^max < ∞` and
`κ(p_c) > 0`: `log ℙ_{p_c}(|C| ≥ n) / log n → -1/2`. -/
theorem tbu_delta_eq_two_of_HvdH (hd : 2 ≤ d) (hL : tbu_HvdHLemma91 d)
    (hfin : tbu_triMax d (pc d) < ⊤)
    (hκ : 0 < tbu_kappa d (pc d) (tbu_triMax d (pc d)).toReal) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbu_delta_eq_two_of_mag hd (tbu_barskyAizenmanMag_of_HvdH (by omega) hL hfin hκ)
    (tbu_triangle_lt_top_of_triMax hfin)

/-- **`δ = 2` from the ghost second-moment bound** (`d ≥ 2`), without the lower-tail hypothesis
of `tbu_delta_eq_two`. -/
theorem tbu_delta_eq_two_of_ghost (hd : 2 ≤ d) (hG : tbu_GhostSecondMoment d)
    (hT : tri_TriangleCondition d) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail d (pc d) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbu_delta_eq_two_of_mag hd (tbu_barskyAizenmanMag (by omega) hG) hT

end Percolation

end StatMech
