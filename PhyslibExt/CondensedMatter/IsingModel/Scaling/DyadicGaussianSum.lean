/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The Dyadic Gaussian Sum over `R` (piece 2d-6d of `sec:two`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`, the paragraph after eq. `(contraction)`: on the contours `Y = Y₀ - 2`,
`h⁻¹ ≤ C e^{μY}(1 + e^{Y - log R})`, and "any fixed power of `1 + e^{Y-log R}` is absorbed by the
Gaussian and the sum of a translated Gaussian over `(log 2)ℤ` is uniformly bounded". This file
proves both statements, with explicit constants, and their combination
`∑_{R ∈ 2^ℤ} h_R^{-N} e^{-c(log R - Y)²} ≤ C e^{NμY}` (with `N = 4` this is the `h^{-4}` factor
of the per-block cost, summed over the dyadic scales).

* `summable_exp_neg_mul_int_sq`: `m ↦ e^{-b m²}` is summable on `ℤ` for `b > 0`.
* `latticeGauss_summable`, `latticeGauss_tsum_le` (translated Gaussian over `Lℤ`):
  `∑_k e^{-a(kL - Y)²} ≤ e^{aL²} ∑_m e^{-(aL²/2) m²}`, uniformly in `Y`.
* `onePlusExp_pow_mul_gauss_le`: `(1+e^{-t})^N e^{-ct²} ≤ 2^N e^{N²/(2c)} e^{-(c/2)t²}`.
* `dyadicSum_le` (headline, first claim): for `c > 0`, `N : ℕ`, every `Y : ℝ`,
  `k ↦ (1 + e^{Y - log 2^k})^N e^{-c(log 2^k - Y)²}` is summable on `ℤ`, with sum
  `≤ dyadicConst N c`, which does not depend on `Y`.
* `hEven` (eq. `(heven)` at `Y₀ = Y + 2`): `h = c_* min{e^{-μ(Y+2)}, R e^{-2(Y+2)}}`.
  `hEven_inv_le` (second claim): for `μ ≥ 1`, `Y ≥ 0`, `R > 0`,
  `h⁻¹ ≤ c_*⁻¹ max(e^{2μ}, e^4) e^{μY}(1 + e^{Y - log R})`.
* `dyadic_hEven_sum_le` (combination): `∑_k h_{2^k}^{-N} e^{-c(log 2^k - Y)²}
  ≤ (c_*⁻¹ max(e^{2μ}, e^4))^N · dyadicConst N c · e^{NμY}`, with summability.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.DyadicGaussianSum

open Real

/-! ### The Gaussian on `ℤ` -/

/-- `m ↦ e^{-b m²}` is summable on `ℤ` for `b > 0` (compare with `e^{-b|m|}`). -/
theorem summable_exp_neg_mul_int_sq {b : ℝ} (hb : 0 < b) :
    Summable (fun m : ℤ => exp (-b * (m : ℝ) ^ 2)) := by
  have hg : Summable (fun n : ℕ => exp ((n : ℝ) * (-b))) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hb)
  apply Summable.of_nat_of_neg_add_one
  · refine hg.of_nonneg_of_le (fun _ => (exp_pos _).le) fun n => ?_
    apply exp_le_exp.mpr
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith
  · refine hg.of_nonneg_of_le (fun _ => (exp_pos _).le) fun n => ?_
    apply exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    push_cast
    rw [neg_sq]
    nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]

/-! ### A translated Gaussian over `Lℤ` -/

/-- Pointwise comparison: with `j = ⌊Y/L⌋`,
`e^{-a(kL - Y)²} ≤ e^{aL²} e^{-(aL²/2)(k - j)²}`. -/
theorem latticeGauss_le {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (Y : ℝ) (k : ℤ) :
    exp (-a * ((k : ℝ) * L - Y) ^ 2) ≤
      exp (a * L ^ 2) * exp (-(a * L ^ 2 / 2) * (((k - ⌊Y / L⌋ : ℤ) : ℝ)) ^ 2) := by
  rw [← exp_add]
  apply exp_le_exp.mpr
  set j : ℤ := ⌊Y / L⌋
  have hj1 : (j : ℝ) ≤ Y / L := Int.floor_le _
  have hj2 : Y / L < (j : ℝ) + 1 := Int.lt_floor_add_one _
  set y : ℝ := Y - j * L with hy
  have hy0 : 0 ≤ y := by
    have := (le_div_iff₀ hL).mp hj1
    linarith
  have hyL : y < L := by
    have := (div_lt_iff₀ hL).mp hj2
    linarith
  set m : ℝ := ((k - j : ℤ) : ℝ) with hm
  have hkm : (k : ℝ) * L - Y = m * L - y := by
    rw [hm, hy]; push_cast; ring
  rw [hkm]
  -- `(mL)² ≤ 2(mL - y)² + 2y²` and `y² ≤ L²`.
  have h1 : (m * L) ^ 2 ≤ 2 * (m * L - y) ^ 2 + 2 * y ^ 2 := by
    nlinarith [sq_nonneg (m * L - 2 * y)]
  have h2 : y ^ 2 ≤ L ^ 2 := by nlinarith
  have h3 : a * (m * L) ^ 2 ≤ 2 * a * (m * L - y) ^ 2 + 2 * a * L ^ 2 := by
    nlinarith
  nlinarith

theorem latticeGauss_summable {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (Y : ℝ) :
    Summable (fun k : ℤ => exp (-a * ((k : ℝ) * L - Y) ^ 2)) := by
  have hb : 0 < a * L ^ 2 / 2 := by positivity
  have hs : Summable (fun k : ℤ =>
      exp (a * L ^ 2) * exp (-(a * L ^ 2 / 2) * (((k - ⌊Y / L⌋ : ℤ) : ℝ)) ^ 2)) :=
    ((summable_exp_neg_mul_int_sq hb).comp_injective
      (sub_left_injective (b := ⌊Y / L⌋))).mul_left _
  exact hs.of_nonneg_of_le (fun _ => (exp_pos _).le) (latticeGauss_le ha hL Y)

/-- **The translated Gaussian over `Lℤ` is uniformly bounded**:
`∑_k e^{-a(kL - Y)²} ≤ e^{aL²} ∑_m e^{-(aL²/2) m²}` for every `Y`. -/
theorem latticeGauss_tsum_le {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (Y : ℝ) :
    ∑' k : ℤ, exp (-a * ((k : ℝ) * L - Y) ^ 2) ≤
      exp (a * L ^ 2) * ∑' m : ℤ, exp (-(a * L ^ 2 / 2) * (m : ℝ) ^ 2) := by
  have hb : 0 < a * L ^ 2 / 2 := by positivity
  have hs0 := summable_exp_neg_mul_int_sq hb
  have hs : Summable (fun k : ℤ =>
      exp (a * L ^ 2) * exp (-(a * L ^ 2 / 2) * (((k - ⌊Y / L⌋ : ℤ) : ℝ)) ^ 2)) :=
    (hs0.comp_injective (sub_left_injective (b := ⌊Y / L⌋))).mul_left _
  calc ∑' k : ℤ, exp (-a * ((k : ℝ) * L - Y) ^ 2)
      ≤ ∑' k : ℤ, exp (a * L ^ 2) *
          exp (-(a * L ^ 2 / 2) * (((k - ⌊Y / L⌋ : ℤ) : ℝ)) ^ 2) :=
        Summable.tsum_le_tsum (latticeGauss_le ha hL Y) (latticeGauss_summable ha hL Y) hs
    _ = exp (a * L ^ 2) * ∑' k : ℤ,
          exp (-(a * L ^ 2 / 2) * (((k - ⌊Y / L⌋ : ℤ) : ℝ)) ^ 2) := tsum_mul_left
    _ = exp (a * L ^ 2) * ∑' m : ℤ, exp (-(a * L ^ 2 / 2) * (m : ℝ) ^ 2) := by
        congr 1
        exact (Equiv.subRight ⌊Y / L⌋).tsum_eq
          (fun m : ℤ => exp (-(a * L ^ 2 / 2) * (m : ℝ) ^ 2))

/-! ### Absorbing a power of `1 + e^{-t}` -/

theorem onePlusExp_le (t : ℝ) : 1 + exp (-t) ≤ 2 * exp |t| := by
  have h1 : 1 ≤ exp |t| := one_le_exp (abs_nonneg t)
  have h2 : exp (-t) ≤ exp |t| := exp_le_exp.mpr (neg_le_abs t)
  linarith

/-- `(1+e^{-t})^N e^{-ct²} ≤ 2^N e^{N²/(2c)} e^{-(c/2)t²}`. -/
theorem onePlusExp_pow_mul_gauss_le (N : ℕ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (1 + exp (-t)) ^ N * exp (-c * t ^ 2) ≤
      2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c)) * exp (-(c / 2) * t ^ 2) := by
  have hpow : (1 + exp (-t)) ^ N ≤ 2 ^ N * exp (N * |t|) := by
    calc (1 + exp (-t)) ^ N ≤ (2 * exp |t|) ^ N :=
          pow_le_pow_left₀ (by positivity) (onePlusExp_le t) N
      _ = 2 ^ N * exp (N * |t|) := by rw [mul_pow, exp_nat_mul]
  have hq : (N : ℝ) * |t| - c * t ^ 2 ≤ (N : ℝ) ^ 2 / (2 * c) - c / 2 * t ^ 2 := by
    have hsq : 0 ≤ ((N : ℝ) - c * |t|) ^ 2 / (2 * c) := by positivity
    have hexp : ((N : ℝ) - c * |t|) ^ 2 / (2 * c) =
        (N : ℝ) ^ 2 / (2 * c) - N * |t| + c / 2 * |t| ^ 2 := by
      field_simp
      ring
    rw [hexp, sq_abs] at hsq
    linarith
  calc (1 + exp (-t)) ^ N * exp (-c * t ^ 2)
      ≤ 2 ^ N * exp (N * |t|) * exp (-c * t ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (exp_pos _).le
    _ = 2 ^ N * exp ((N : ℝ) * |t| - c * t ^ 2) := by
        rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ 2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c) - c / 2 * t ^ 2) := by
        gcongr
    _ = 2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c)) * exp (-(c / 2) * t ^ 2) := by
        rw [mul_assoc, ← exp_add]; ring_nf

/-! ### The dyadic sum -/

/-- The uniform constant of `dyadicSum_le`:
`2^N e^{N²/(2c)} e^{(c/2)(log 2)²} ∑_m e^{-((c/2)(log 2)²/2) m²}`. -/
noncomputable def dyadicConst (N : ℕ) (c : ℝ) : ℝ :=
  2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c)) *
    (exp (c / 2 * log 2 ^ 2) * ∑' m : ℤ, exp (-(c / 2 * log 2 ^ 2 / 2) * (m : ℝ) ^ 2))

theorem log_two_zpow (k : ℤ) : log ((2 : ℝ) ^ k) = k * log 2 := Real.log_zpow 2 k

theorem dyadicTerm_le (N : ℕ) {c : ℝ} (hc : 0 < c) (Y : ℝ) (k : ℤ) :
    (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N * exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2) ≤
      2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c)) *
        exp (-(c / 2) * ((k : ℝ) * log 2 - Y) ^ 2) := by
  have := onePlusExp_pow_mul_gauss_le N hc ((k : ℝ) * log 2 - Y)
  rw [log_two_zpow]
  rwa [show Y - (k : ℝ) * log 2 = -((k : ℝ) * log 2 - Y) by ring]

/-- **2d-6d, first claim (Qiu `sec:two`)**: for `c > 0` and `N : ℕ`, the dyadic sum
`∑_{R ∈ 2^ℤ} (1 + e^{Y - log R})^N e^{-c(log R - Y)²}` converges and is bounded by
`dyadicConst N c`, uniformly in `Y ∈ ℝ`. -/
theorem dyadicSum_le (N : ℕ) {c : ℝ} (hc : 0 < c) (Y : ℝ) :
    Summable (fun k : ℤ =>
        (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N * exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)) ∧
      ∑' k : ℤ, (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N *
          exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2) ≤ dyadicConst N c := by
  have hc2 : 0 < c / 2 := by positivity
  have hL : 0 < log 2 := log_pos one_lt_two
  have hg := latticeGauss_summable hc2 hL Y
  have hmaj : Summable (fun k : ℤ => 2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c)) *
      exp (-(c / 2) * ((k : ℝ) * log 2 - Y) ^ 2)) := hg.mul_left _
  have hsum : Summable (fun k : ℤ =>
      (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N * exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)) :=
    hmaj.of_nonneg_of_le (fun _ => by positivity) (dyadicTerm_le N hc Y)
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℤ, (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N *
          exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)
      ≤ ∑' k : ℤ, 2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c)) *
          exp (-(c / 2) * ((k : ℝ) * log 2 - Y) ^ 2) :=
        Summable.tsum_le_tsum (dyadicTerm_le N hc Y) hsum hmaj
    _ = 2 ^ N * exp ((N : ℝ) ^ 2 / (2 * c)) *
          ∑' k : ℤ, exp (-(c / 2) * ((k : ℝ) * log 2 - Y) ^ 2) := tsum_mul_left
    _ ≤ dyadicConst N c := by
        unfold dyadicConst
        gcongr
        exact latticeGauss_tsum_le hc2 hL Y

/-! ### `h⁻¹` from eq. `(heven)` -/

/-- Eq. `(heven)` at `Y₀ = Y + 2`: `h = c_* min{e^{-μ(Y+2)}, R e^{-2(Y+2)}}`. -/
noncomputable def hEven (cs μ Y R : ℝ) : ℝ :=
  cs * min (exp (-(μ * (Y + 2)))) (R * exp (-(2 * (Y + 2))))

theorem hEven_pos {cs μ Y R : ℝ} (hcs : 0 < cs) (hR : 0 < R) : 0 < hEven cs μ Y R := by
  unfold hEven
  exact mul_pos hcs (lt_min (exp_pos _) (mul_pos hR (exp_pos _)))

/-- The constant `c_*⁻¹ max(e^{2μ}, e^4)` of `hEven_inv_le`. -/
noncomputable def hEvenConst (cs μ : ℝ) : ℝ := cs⁻¹ * max (exp (2 * μ)) (exp 4)

/-- **2d-6d, second claim (Qiu `sec:two`)**: on the contour `Y = Y₀ - 2`, for `μ ≥ 1`,
`Y ≥ 0` and `R > 0`, `h⁻¹ ≤ c_*⁻¹ max(e^{2μ}, e^4) e^{μY}(1 + e^{Y - log R})`. -/
theorem hEven_inv_le {cs μ Y R : ℝ} (hcs : 0 < cs) (hμ : 1 ≤ μ) (hY : 0 ≤ Y) (hR : 0 < R) :
    (hEven cs μ Y R)⁻¹ ≤ hEvenConst cs μ * exp (μ * Y) * (1 + exp (Y - log R)) := by
  have hE : 0 < exp (Y - log R) := exp_pos _
  have hM1 : exp (2 * μ) ≤ max (exp (2 * μ)) (exp 4) := le_max_left _ _
  have hM2 : exp 4 ≤ max (exp (2 * μ)) (exp 4) := le_max_right _ _
  have hcs' : 0 < cs⁻¹ := inv_pos.mpr hcs
  unfold hEven hEvenConst
  rw [mul_inv]
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hcs'.le
  rcases min_cases (exp (-(μ * (Y + 2)))) (R * exp (-(2 * (Y + 2)))) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, ← exp_neg, neg_neg]
    have : exp (μ * (Y + 2)) = exp (2 * μ) * exp (μ * Y) := by
      rw [← exp_add]; ring_nf
    rw [this]
    have h1 : exp (μ * Y) ≤ exp (μ * Y) * (1 + exp (Y - log R)) := by
      have := exp_pos (μ * Y)
      nlinarith
    calc exp (2 * μ) * exp (μ * Y) ≤ max (exp (2 * μ)) (exp 4) * exp (μ * Y) :=
          mul_le_mul_of_nonneg_right hM1 (exp_pos _).le
      _ ≤ max (exp (2 * μ)) (exp 4) * (exp (μ * Y) * (1 + exp (Y - log R))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [h, mul_inv, ← exp_neg, neg_neg]
    have hval : R⁻¹ * exp (2 * (Y + 2)) = exp 4 * exp Y * exp (Y - log R) := by
      rw [exp_sub, exp_log hR, ← exp_add, show 2 * (Y + 2) = (4 + Y) + Y by ring, exp_add]
      field_simp
    rw [hval]
    have hYμ : exp Y ≤ exp (μ * Y) := exp_le_exp.mpr (by nlinarith)
    have h1 : exp (μ * Y) * exp (Y - log R) ≤ exp (μ * Y) * (1 + exp (Y - log R)) := by
      have := exp_pos (μ * Y)
      nlinarith
    calc exp 4 * exp Y * exp (Y - log R)
        ≤ max (exp (2 * μ)) (exp 4) * exp (μ * Y) * exp (Y - log R) := by
          gcongr
      _ = max (exp (2 * μ)) (exp 4) * (exp (μ * Y) * exp (Y - log R)) := by ring
      _ ≤ max (exp (2 * μ)) (exp 4) * (exp (μ * Y) * (1 + exp (Y - log R))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### The combination: `∑_R h^{-N} e^{-c(log R - Y)²} ≤ C e^{NμY}` -/

theorem dyadic_hEven_term_le (N : ℕ) {c cs μ Y : ℝ} (hcs : 0 < cs) (hμ : 1 ≤ μ) (hY : 0 ≤ Y)
    (k : ℤ) :
    (hEven cs μ Y ((2 : ℝ) ^ k))⁻¹ ^ N * exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2) ≤
      hEvenConst cs μ ^ N * exp (N * (μ * Y)) *
        ((1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N * exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)) := by
  have hR : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have h := hEven_inv_le hcs hμ hY hR
  have hpos := hEven_pos (μ := μ) (Y := Y) hcs hR
  have hp : (hEven cs μ Y ((2 : ℝ) ^ k))⁻¹ ^ N ≤
      (hEvenConst cs μ * exp (μ * Y) * (1 + exp (Y - log ((2 : ℝ) ^ k)))) ^ N :=
    pow_le_pow_left₀ (inv_pos.mpr hpos).le h N
  calc (hEven cs μ Y ((2 : ℝ) ^ k))⁻¹ ^ N * exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)
      ≤ (hEvenConst cs μ * exp (μ * Y) * (1 + exp (Y - log ((2 : ℝ) ^ k)))) ^ N *
          exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2) :=
        mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = hEvenConst cs μ ^ N * exp (N * (μ * Y)) *
          ((1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N *
            exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)) := by
        rw [mul_pow, mul_pow, ← exp_nat_mul]; ring

/-- **2d-6d, combined (Qiu `sec:two`)**: with `h_R` from eq. `(heven)` at `Y₀ = Y + 2`,
`μ ≥ 1`, `Y ≥ 0`, `c, c_* > 0`, the dyadic sum `∑_{R ∈ 2^ℤ} h_R^{-N} e^{-c(log R - Y)²}`
converges and is at most `(c_*⁻¹ max(e^{2μ}, e^4))^N · dyadicConst N c · e^{NμY}`. With `N = 4`
this is the `h^{-4}` part of the per-block cost of `sec:two`, summed over `R`: the source of the
`e^{4μY}` of eq. `(two)`. -/
theorem dyadic_hEven_sum_le (N : ℕ) {c cs μ Y : ℝ} (hc : 0 < c) (hcs : 0 < cs) (hμ : 1 ≤ μ)
    (hY : 0 ≤ Y) :
    Summable (fun k : ℤ =>
        (hEven cs μ Y ((2 : ℝ) ^ k))⁻¹ ^ N * exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)) ∧
      ∑' k : ℤ, (hEven cs μ Y ((2 : ℝ) ^ k))⁻¹ ^ N *
          exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2) ≤
        hEvenConst cs μ ^ N * dyadicConst N c * exp (N * μ * Y) := by
  obtain ⟨hs, hle⟩ := dyadicSum_le N hc Y
  have hmaj := hs.mul_left (hEvenConst cs μ ^ N * exp (N * (μ * Y)))
  have hnn : ∀ k : ℤ, 0 ≤ (hEven cs μ Y ((2 : ℝ) ^ k))⁻¹ ^ N *
      exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2) := fun k =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (hEven_pos hcs (zpow_pos two_pos k)).le) _)
      (exp_pos _).le
  have hsum := hmaj.of_nonneg_of_le hnn (dyadic_hEven_term_le N hcs hμ hY)
  refine ⟨hsum, ?_⟩
  have hK : 0 ≤ hEvenConst cs μ ^ N * exp (N * (μ * Y)) := by
    unfold hEvenConst; positivity
  calc ∑' k : ℤ, (hEven cs μ Y ((2 : ℝ) ^ k))⁻¹ ^ N *
          exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)
      ≤ ∑' k : ℤ, hEvenConst cs μ ^ N * exp (N * (μ * Y)) *
          ((1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N *
            exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2)) :=
        Summable.tsum_le_tsum (dyadic_hEven_term_le N hcs hμ hY) hsum hmaj
    _ = hEvenConst cs μ ^ N * exp (N * (μ * Y)) *
          ∑' k : ℤ, (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ N *
            exp (-c * (log ((2 : ℝ) ^ k) - Y) ^ 2) := tsum_mul_left
    _ ≤ hEvenConst cs μ ^ N * exp (N * (μ * Y)) * dyadicConst N c :=
        mul_le_mul_of_nonneg_left hle hK
    _ = hEvenConst cs μ ^ N * dyadicConst N c * exp (N * μ * Y) := by
        rw [mul_assoc (N : ℝ)]; ring

end StatMech.Ising.Scaling.DyadicGaussianSum
