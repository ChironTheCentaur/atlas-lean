/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.DiscreteCantorFUP

/-!
# The depth-two `4/5` certificate for the middle-thirds Cantor set

For the middle-thirds alphabet (`M = 3`, `A = {0, 2}`) the depth-two Cantor set is
`C₂ = {0, 2, 6, 8} ⊆ ℤ/9`, and `B₂ = 1_{C₂} F₉ 1_{C₂}` has `‖B₂‖² ≈ 0.78614`. The row-sum
test of `DiscreteCantorFUP` only reaches `14/15`. Here we prove `‖B₂‖² ≤ 4/5`.

## Method

The `4 × 4` matrix `A = (e^{-2π i x y / 9})_{y, x ∈ C₂}` uses only the five phases
`ω^k`, `k ∈ {0, 1, 3, 4, 7}`, `ω = e^{-2π i/9}`. We replace each phase by a rational point `q_k`
of `ℚ(i)` with `|ω^k - q_k| ≤ 1/1000`, and split `A = A₀ + Δ`.

* `rational_rows`: an exact rational certificate `‖A₀ u‖² ≤ (177/25) ‖u‖²` (`177/25 = 7.08`),
  as a sum of eight squares of real linear forms (an `LDLᵀ` factorisation of `(177/25) I - A₀*A₀`,
  written out over `ℝ⁸ = ℂ⁴`).
* `cos_two_pi_div_nine_mem` and its companions: the cosines `cos (2π k / 9)`, `k = 1, 2, 4`, are
  the three roots of `4c³ - 3c = -1/2`; each is isolated in an interval of width `2·10⁻⁴` by the
  sign of that cubic, and the sines follow from `sin² + cos² = 1`.
* `row_split`: `‖r + d‖² ≤ (101/100) ‖r‖² + 101 ‖d‖²`, with `‖d‖ ≤ (1/1000) ∑_x ‖u_x‖`.

Then `‖A u‖² ≤ (101/100 · 177/25 + 1616 · 10⁻⁶) ‖u‖² ≤ (36/5) ‖u‖² = (4/5) · 9 · ‖u‖²`.

## Main results

* `middleThirds_depth_two_cert`: `FUPBound 9 C₂ C₂ (4/5)`, i.e. `‖B₂‖² ≤ 4/5`.
* `middleThirds_fup_pow_cert`: `‖B_k‖² ≤ (4/5)^{⌊k/2⌋}` for every `k`.
* `middleThirds_fup_cert`, `middleThirds_fup_cert_matrix`: `‖B_k‖² ≤ (5/4) N^{-2β}` for every
  `N = 3^k`, with `β = log (5/4) / (4 log 3) ≈ 0.0508`, up from `log (15/14) / (4 log 3) ≈ 0.0157`.
-/

@[expose] public section

open Finset Complex
open scoped ComplexConjugate Matrix

namespace MathlibExt.Analysis.Fourier.MiddleThirdsCert

open MathlibExt.Analysis.Fourier.DiscreteCantorFUP

/-! ### The cosines of `2π k / 9` -/

private theorem cubic_of_cos {θ : ℝ} (h : Real.cos (3 * θ) = -(1 / 2)) :
    4 * Real.cos θ ^ 3 - 3 * Real.cos θ = -(1 / 2) := by
  rw [← Real.cos_three_mul, h]

/-- **`cos (2π/9)`.** `0.7659 < cos (2π/9) < 0.7661`. -/
theorem cos_two_pi_div_nine_mem :
    7659 / 10000 < Real.cos (2 * Real.pi / 9) ∧ Real.cos (2 * Real.pi / 9) < 7661 / 10000 := by
  have hp := Real.pi_pos
  have h3 : Real.cos (3 * (2 * Real.pi / 9)) = -(1 / 2) := by
    rw [show 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hc := cubic_of_cos h3
  have hlo : 1 / 2 < Real.cos (2 * Real.pi / 9) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  set c := Real.cos (2 * Real.pi / 9)
  constructor
  · nlinarith [sq_nonneg (c - 7659 / 10000), mul_pos (by linarith : (0 : ℝ) < c - 1 / 2)
      (by linarith : (0 : ℝ) < c - 1 / 2)]
  · nlinarith [sq_nonneg (c - 7661 / 10000), mul_pos (by linarith : (0 : ℝ) < c - 1 / 2)
      (by linarith : (0 : ℝ) < c - 1 / 2)]

/-- **`cos (4π/9)`.** `0.1735 < cos (4π/9) < 0.1737`. -/
theorem cos_four_pi_div_nine_mem :
    1735 / 10000 < Real.cos (2 * Real.pi * 2 / 9) ∧
      Real.cos (2 * Real.pi * 2 / 9) < 1737 / 10000 := by
  have hp := Real.pi_pos
  have h3 : Real.cos (3 * (2 * Real.pi * 2 / 9)) = -(1 / 2) := by
    rw [show 3 * (2 * Real.pi * 2 / 9) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hc := cubic_of_cos h3
  have hhi : Real.cos (2 * Real.pi * 2 / 9) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hlo : 0 < Real.cos (2 * Real.pi * 2 / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set c := Real.cos (2 * Real.pi * 2 / 9)
  constructor
  · nlinarith [sq_nonneg (c - 1735 / 10000), mul_pos hlo hlo,
      mul_pos (by linarith : (0 : ℝ) < 1 / 2 - c) (by linarith : (0 : ℝ) < 1 / 2 - c)]
  · nlinarith [sq_nonneg (c - 1737 / 10000), mul_pos hlo hlo,
      mul_pos (by linarith : (0 : ℝ) < 1 / 2 - c) (by linarith : (0 : ℝ) < 1 / 2 - c)]

/-- **`cos (8π/9)`.** `-0.9398 < cos (8π/9) < -0.9396`. -/
theorem cos_eight_pi_div_nine_mem :
    -(9398 / 10000) < Real.cos (2 * Real.pi * 4 / 9) ∧
      Real.cos (2 * Real.pi * 4 / 9) < -(9396 / 10000) := by
  have hp := Real.pi_pos
  have h3 : Real.cos (3 * (2 * Real.pi * 4 / 9)) = -(1 / 2) := by
    rw [show 3 * (2 * Real.pi * 4 / 9) = (Real.pi - Real.pi / 3) + ((1 : ℕ) : ℝ) * (2 * Real.pi)
      by push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc := cubic_of_cos h3
  have hhi : Real.cos (2 * Real.pi * 4 / 9) < -(1 / 2) := by
    rw [show -(1 / 2 : ℝ) = Real.cos (Real.pi - Real.pi / 3) by
      rw [Real.cos_pi_sub, Real.cos_pi_div_three]]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hlo := Real.neg_one_le_cos (2 * Real.pi * 4 / 9)
  set c := Real.cos (2 * Real.pi * 4 / 9)
  constructor
  · nlinarith [sq_nonneg (c + 9398 / 10000),
      mul_pos (by linarith : (0 : ℝ) < -(1 / 2) - c) (by linarith : (0 : ℝ) < -(1 / 2) - c)]
  · nlinarith [sq_nonneg (c + 9396 / 10000),
      mul_pos (by linarith : (0 : ℝ) < -(1 / 2) - c) (by linarith : (0 : ℝ) < -(1 / 2) - c)]

/-- From `0 < s`, `s² = 1 - c²` and `lo < c² < hi`-type bounds, bracket `s`. -/
private theorem sin_bracket {s c a b l h : ℝ} (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1)
    (hc2lo : a ≤ c ^ 2) (hc2hi : c ^ 2 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hl2 : l ^ 2 < 1 - b) (hh2 : 1 - a < h ^ 2) : l < s ∧ s < h := by
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_le_mul hcon hcon hs.le hl]
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_le_mul hcon hcon hh hs.le]

theorem sin_two_pi_div_nine_mem :
    6427 / 10000 < Real.sin (2 * Real.pi / 9) ∧ Real.sin (2 * Real.pi / 9) < 643 / 1000 := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := cos_two_pi_div_nine_mem
  have hs : 0 < Real.sin (2 * Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  refine sin_bracket hs (Real.sin_sq_add_cos_sq _) (a := (7659 / 10000) ^ 2)
    (b := (7661 / 10000) ^ 2) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · nlinarith
  · nlinarith

theorem sin_four_pi_div_nine_mem :
    9847 / 10000 < Real.sin (2 * Real.pi * 2 / 9) ∧
      Real.sin (2 * Real.pi * 2 / 9) < 9849 / 10000 := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := cos_four_pi_div_nine_mem
  have hs : 0 < Real.sin (2 * Real.pi * 2 / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  refine sin_bracket hs (Real.sin_sq_add_cos_sq _) (a := (1735 / 10000) ^ 2)
    (b := (1737 / 10000) ^ 2) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · nlinarith
  · nlinarith

theorem sin_eight_pi_div_nine_mem :
    3417 / 10000 < Real.sin (2 * Real.pi * 4 / 9) ∧
      Real.sin (2 * Real.pi * 4 / 9) < 3423 / 10000 := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := cos_eight_pi_div_nine_mem
  have hs : 0 < Real.sin (2 * Real.pi * 4 / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  refine sin_bracket hs (Real.sin_sq_add_cos_sq _) (a := (9396 / 10000) ^ 2)
    (b := (9398 / 10000) ^ 2) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · nlinarith
  · nlinarith

theorem sin_two_pi_div_three_mem :
    866 / 1000 < Real.sin (2 * Real.pi * 3 / 9) ∧
      Real.sin (2 * Real.pi * 3 / 9) < 8661 / 10000 := by
  have hp := Real.pi_pos
  have hc : Real.cos (2 * Real.pi * 3 / 9) = -(1 / 2) := by
    rw [show 2 * Real.pi * 3 / 9 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : 0 < Real.sin (2 * Real.pi * 3 / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  refine sin_bracket hs (Real.sin_sq_add_cos_sq _) (a := 1 / 4) (b := 1 / 4) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hc]; norm_num
  · rw [hc]; norm_num

/-! ### The five phases and their rational approximations -/

/-- **The ninth-root phases.** `zz k = e^{-2π i k/9}`. -/
noncomputable def zz (k : ℕ) : ℂ := expI (-(2 * Real.pi * k / 9))

/-- **Rational approximations of the phases.** `qc k ∈ ℚ(i)` with `|zz k - qc k| ≤ 1/1000` for
`k ∈ {0, 1, 3, 4, 7}`. -/
noncomputable def qc : ℕ → ℂ
  | 1 => ⟨383 / 500, -(643 / 1000)⟩
  | 3 => ⟨-(1 / 2), -(433 / 500)⟩
  | 4 => ⟨-(47 / 50), -(171 / 500)⟩
  | 7 => ⟨87 / 500, 197 / 200⟩
  | _ => 1

theorem zz_re (k : ℕ) : (zz k).re = Real.cos (2 * Real.pi * k / 9) := by
  rw [zz, expI, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem zz_im (k : ℕ) : (zz k).im = -Real.sin (2 * Real.pi * k / 9) := by
  rw [zz, expI, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

theorem zz_zero : zz 0 = 1 := by simp [zz, expI_zero]

private theorem norm_le_of_parts {w : ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : w.re ^ 2 + w.im ^ 2 ≤ e ^ 2) : ‖w‖ ≤ e := by
  rw [← sq_le_sq₀ (norm_nonneg _) he, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- **Phase errors.** `|e^{-2π i k/9} - q_k| ≤ 1/1000` for `k ∈ {0, 1, 3, 4, 7}`. -/
theorem norm_zz_sub_qc_le {k : ℕ} (hk : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 7) :
    ‖zz k - qc k‖ ≤ 1 / 1000 := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [zz_zero, show qc 0 = 1 from rfl, sub_self, norm_zero]; norm_num
  all_goals
    apply norm_le_of_parts (by norm_num)
    simp only [sub_re, sub_im, zz_re, zz_im, qc, Nat.cast_ofNat, Nat.cast_one]
  · rw [mul_one]
    obtain ⟨h1, h2⟩ := cos_two_pi_div_nine_mem
    obtain ⟨h3, h4⟩ := sin_two_pi_div_nine_mem
    nlinarith
  · have hc : Real.cos (2 * Real.pi * 3 / 9) = -(1 / 2) := by
      rw [show 2 * Real.pi * 3 / 9 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [hc]
    obtain ⟨h3, h4⟩ := sin_two_pi_div_three_mem
    nlinarith
  · obtain ⟨h1, h2⟩ := cos_eight_pi_div_nine_mem
    obtain ⟨h3, h4⟩ := sin_eight_pi_div_nine_mem
    nlinarith
  · have hc : Real.cos (2 * Real.pi * 7 / 9) = Real.cos (2 * Real.pi * 2 / 9) := by
      rw [show 2 * Real.pi * 7 / 9 = -(2 * Real.pi * 2 / 9) + ((1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    have hs : Real.sin (2 * Real.pi * 7 / 9) = -Real.sin (2 * Real.pi * 2 / 9) := by
      rw [show 2 * Real.pi * 7 / 9 = -(2 * Real.pi * 2 / 9) + ((1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    rw [hc, hs]
    obtain ⟨h1, h2⟩ := cos_four_pi_div_nine_mem
    obtain ⟨h3, h4⟩ := sin_four_pi_div_nine_mem
    nlinarith

/-- **Phase reduction.** If `x y = k + 9 n` then `e^{-2π i x y/9} = e^{-2π i k/9}`. -/
theorem phase_nine {x y : ℕ} (k n : ℕ) (h : x * y = k + 9 * n) : phase (3 ^ 2) x y = zz k := by
  have hc : (x : ℝ) * y = k + 9 * n := by exact_mod_cast h
  have key : -(2 * Real.pi * x * y / ((3 ^ 2 : ℕ) : ℝ)) =
      -(2 * Real.pi * k / 9) + -(n * (2 * Real.pi)) := by
    rw [mul_assoc (2 * Real.pi), hc]
    push_cast
    ring
  rw [phase, key, expI_add, expI_neg_nat_mul_two_pi, mul_one, zz]

/-! ### The rational certificate -/

/-- **Exact rational certificate.** With the rational phases `q_k`, every `u ∈ ℂ⁴` satisfies
`‖A₀ u‖² ≤ (177/25) ‖u‖²`. The proof is an `LDLᵀ` factorisation of `(177/25) I - A₀*A₀` over
`ℝ⁸`, given as eight weighted squares. -/
theorem rational_rows (u0 u2 u6 u8 : ℂ) :
    ‖u0 + u2 + u6 + u8‖ ^ 2 + ‖u0 + qc 4 * u2 + qc 3 * u6 + qc 7 * u8‖ ^ 2 +
        ‖u0 + qc 3 * u2 + u6 + qc 3 * u8‖ ^ 2 + ‖u0 + qc 7 * u2 + qc 3 * u6 + qc 1 * u8‖ ^ 2 ≤
      177 / 25 * (‖u0‖ ^ 2 + ‖u2‖ ^ 2 + ‖u6‖ ^ 2 + ‖u8‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im, qc]
  nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 77/25) (sq_nonneg ((u0).re + 19/220 *
        (u2).re - 25/77 * (u6).re - 36/77 * (u8).re - 223/3080 * (u2).im - 433/770 *
        (u6).im - 131/770 * (u8).im)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 33616069/11000000) (sq_nonneg ((u2).re -
        2637782/33616069 * (u6).re - 9626005/33616069 * (u8).re + 2453000/33616069 *
        (u0).im + 211850/33616069 * (u2).im + 22004816/33616069 * (u6).im -
        18562824/33616069 * (u8).im)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 160988811917429/58828120750000) (sq_nonneg
        ((u6).re - 31770366662297/321977623834858 * (u8).re +
        102919699564500/160988811917429 * (u0).im - 113052786755637/160988811917429 *
        (u2).im - 23847009881664/160988811917429 * (u6).im -
        30914574280024/160988811917429 * (u8).im)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 85680798613119702751/40247202979357250000)
        (sq_nonneg ((u8).re + 30607348883780380500/85680798613119702751 * (u0).im +
        58133677006536740130/85680798613119702751 * (u2).im -
        2172420542775663208/85680798613119702751 * (u6).im -
        31395489761635142338/85680798613119702751 * (u8).im)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤
        3584914504416873240252/2142019965327992568775) (sq_nonneg ((u0).im +
        13954270423297327811359/23899430029445821601680 * (u2).im -
        3097153088047000604113/5974857507361455400420 * (u6).im -
        5014074263361847282591/11949715014722910800840 * (u8).im)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤
        48578484643207114460336481/298742875368072770021000000) (sq_nonneg ((u2).im -
        20481506914581511337020526/16192828214402371486778827 * (u6).im -
        45458688171886186192821207/16192828214402371486778827 * (u8).im)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤
        102743041492225266740019721347/4048207053600592871694706750000) (sq_nonneg
        ((u6).im + 18487431284569/12644716461274 * (u8).im)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 16250746595526831/395147389414812500)
        (sq_nonneg ((u8).im))]

/-! ### Assembly at depth two -/

/-- **Splitting a row.** `‖r + d‖² ≤ (101/100) ‖r‖² + 101 ‖d‖²`. -/
theorem row_split (r d : ℂ) : ‖r + d‖ ^ 2 ≤ 101 / 100 * ‖r‖ ^ 2 + 101 * ‖d‖ ^ 2 := by
  have h := norm_add_le r d
  have h0 := norm_nonneg (r + d)
  nlinarith [norm_nonneg r, norm_nonneg d, sq_nonneg (‖r‖ / 10 - 10 * ‖d‖)]

/-- **An error row.** If `|e_x| ≤ 1/1000` then `‖∑ e_x u_x‖² ≤ 4 · 10⁻⁶ ∑ ‖u_x‖²`. -/
theorem err_row {e0 e2 e6 e8 : ℂ} (h0 : ‖e0‖ ≤ 1 / 1000) (h2 : ‖e2‖ ≤ 1 / 1000)
    (h6 : ‖e6‖ ≤ 1 / 1000) (h8 : ‖e8‖ ≤ 1 / 1000) (u0 u2 u6 u8 : ℂ) :
    ‖e0 * u0 + e2 * u2 + e6 * u6 + e8 * u8‖ ^ 2 ≤
      4 / 1000000 * (‖u0‖ ^ 2 + ‖u2‖ ^ 2 + ‖u6‖ ^ 2 + ‖u8‖ ^ 2) := by
  have hn : ‖e0 * u0 + e2 * u2 + e6 * u6 + e8 * u8‖ ≤
      1 / 1000 * (‖u0‖ + ‖u2‖ + ‖u6‖ + ‖u8‖) := by
    refine norm_add₄_le.trans ?_
    simp only [norm_mul]
    have := norm_nonneg u0; have := norm_nonneg u2
    have := norm_nonneg u6; have := norm_nonneg u8
    nlinarith [mul_le_mul_of_nonneg_right h0 (norm_nonneg u0),
      mul_le_mul_of_nonneg_right h2 (norm_nonneg u2),
      mul_le_mul_of_nonneg_right h6 (norm_nonneg u6),
      mul_le_mul_of_nonneg_right h8 (norm_nonneg u8)]
  have h0' := norm_nonneg (e0 * u0 + e2 * u2 + e6 * u6 + e8 * u8)
  have hs : 0 ≤ ‖u0‖ + ‖u2‖ + ‖u6‖ + ‖u8‖ := by positivity
  nlinarith [sq_nonneg (‖u0‖ - ‖u2‖), sq_nonneg (‖u0‖ - ‖u6‖), sq_nonneg (‖u0‖ - ‖u8‖),
    sq_nonneg (‖u2‖ - ‖u6‖), sq_nonneg (‖u2‖ - ‖u8‖), sq_nonneg (‖u6‖ - ‖u8‖)]

private theorem err_bounds :
    ‖zz 1 - qc 1‖ ≤ 1 / 1000 ∧ ‖zz 3 - qc 3‖ ≤ 1 / 1000 ∧ ‖zz 4 - qc 4‖ ≤ 1 / 1000 ∧
      ‖zz 7 - qc 7‖ ≤ 1 / 1000 ∧ ‖(0 : ℂ)‖ ≤ 1 / 1000 := by
  refine ⟨norm_zz_sub_qc_le (by norm_num), norm_zz_sub_qc_le (by norm_num),
    norm_zz_sub_qc_le (by norm_num), norm_zz_sub_qc_le (by norm_num), by norm_num⟩

/-- **The four rows of `B₂`.** For every `u ∈ ℂ⁴`, `‖A u‖² ≤ (36/5) ‖u‖²`, where
`A = (e^{-2π i x y/9})_{y, x ∈ {0,2,6,8}}`. -/
theorem cert_rows (u0 u2 u6 u8 : ℂ) :
    ‖u0 + u2 + u6 + u8‖ ^ 2 + ‖u0 + zz 4 * u2 + zz 3 * u6 + zz 7 * u8‖ ^ 2 +
        ‖u0 + zz 3 * u2 + u6 + zz 3 * u8‖ ^ 2 + ‖u0 + zz 7 * u2 + zz 3 * u6 + zz 1 * u8‖ ^ 2 ≤
      36 / 5 * (‖u0‖ ^ 2 + ‖u2‖ ^ 2 + ‖u6‖ ^ 2 + ‖u8‖ ^ 2) := by
  obtain ⟨e1, e3, e4, e7, e0⟩ := err_bounds
  have r2 := row_split (u0 + qc 4 * u2 + qc 3 * u6 + qc 7 * u8)
    (0 * u0 + (zz 4 - qc 4) * u2 + (zz 3 - qc 3) * u6 + (zz 7 - qc 7) * u8)
  have r6 := row_split (u0 + qc 3 * u2 + u6 + qc 3 * u8)
    (0 * u0 + (zz 3 - qc 3) * u2 + 0 * u6 + (zz 3 - qc 3) * u8)
  have r8 := row_split (u0 + qc 7 * u2 + qc 3 * u6 + qc 1 * u8)
    (0 * u0 + (zz 7 - qc 7) * u2 + (zz 3 - qc 3) * u6 + (zz 1 - qc 1) * u8)
  have d2 := err_row e0 e4 e3 e7 u0 u2 u6 u8
  have d6 := err_row e0 e3 e0 e3 u0 u2 u6 u8
  have d8 := err_row e0 e7 e3 e1 u0 u2 u6 u8
  have hr := rational_rows u0 u2 u6 u8
  have s2 : u0 + qc 4 * u2 + qc 3 * u6 + qc 7 * u8 +
      (0 * u0 + (zz 4 - qc 4) * u2 + (zz 3 - qc 3) * u6 + (zz 7 - qc 7) * u8) =
      u0 + zz 4 * u2 + zz 3 * u6 + zz 7 * u8 := by ring
  have s6 : u0 + qc 3 * u2 + u6 + qc 3 * u8 +
      (0 * u0 + (zz 3 - qc 3) * u2 + 0 * u6 + (zz 3 - qc 3) * u8) =
      u0 + zz 3 * u2 + u6 + zz 3 * u8 := by ring
  have s8 : u0 + qc 7 * u2 + qc 3 * u6 + qc 1 * u8 +
      (0 * u0 + (zz 7 - qc 7) * u2 + (zz 3 - qc 3) * u6 + (zz 1 - qc 1) * u8) =
      u0 + zz 7 * u2 + zz 3 * u6 + zz 1 * u8 := by ring
  rw [s2] at r2
  rw [s6] at r6
  rw [s8] at r8
  have h0 := norm_nonneg (u0 + u2 + u6 + u8)
  nlinarith [sq_nonneg ‖u0‖, sq_nonneg ‖u2‖, sq_nonneg ‖u6‖, sq_nonneg ‖u8‖,
    sq_nonneg ‖u0 + u2 + u6 + u8‖]

private theorem sum_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ x ∈ ({0, 2, 6, 8} : Finset ℕ), f x = f 0 + f 2 + f 6 + f 8 := by
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp only [add_assoc]

/-- **Depth-two certificate, `4/5`.** For the middle-thirds set, `‖B₂‖² ≤ 4/5`, where
`B₂ = 1_{C₂} F₉ 1_{C₂}` and `C₂ = {0, 2, 6, 8}`. (Numerically `‖B₂‖² ≈ 0.78614`.) -/
theorem middleThirds_depth_two_cert :
    FUPBound (3 ^ 2) (cantor 3 {0, 2} 2) (cantor 3 {0, 2} 2) (4 / 5) := by
  rw [cantor_three_two]
  intro u
  simp only [sum_four]
  rw [phase_nine 0 0 (by norm_num), phase_nine (x := 2) (y := 0) 0 0 (by norm_num),
    phase_nine (x := 6) (y := 0) 0 0 (by norm_num), phase_nine (x := 8) (y := 0) 0 0 (by norm_num),
    phase_nine (x := 0) (y := 2) 0 0 (by norm_num), phase_nine (x := 2) (y := 2) 4 0 (by norm_num),
    phase_nine (x := 6) (y := 2) 3 1 (by norm_num), phase_nine (x := 8) (y := 2) 7 1 (by norm_num),
    phase_nine (x := 0) (y := 6) 0 0 (by norm_num), phase_nine (x := 2) (y := 6) 3 1 (by norm_num),
    phase_nine (x := 6) (y := 6) 0 4 (by norm_num), phase_nine (x := 8) (y := 6) 3 5 (by norm_num),
    phase_nine (x := 0) (y := 8) 0 0 (by norm_num), phase_nine (x := 2) (y := 8) 7 1 (by norm_num),
    phase_nine (x := 6) (y := 8) 3 5 (by norm_num), phase_nine (x := 8) (y := 8) 1 7 (by norm_num)]
  simp only [zz_zero, one_mul]
  have h := cert_rows (u 0) (u 2) (u 6) (u 8)
  push_cast
  linarith

/-! ### All depths -/

/-- **All depths, `4/5`.** `‖B_k‖² ≤ (4/5)^{⌊k/2⌋}` for every `k`. -/
theorem middleThirds_fup_pow_cert (k : ℕ) :
    FUPBound (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k) ((4 / 5) ^ (k / 2)) := by
  have hpow := cantorFUP_pow (by norm_num) (by decide) (by norm_num) middleThirds_depth_two_cert
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show 2 * n / 2 = n by omega]
    exact hpow n
  · have h := cantorFUP_add (by norm_num) (by decide) (by positivity) (hpow n)
      middleThirds_depth_one
    rw [show (2 * n + 1) / 2 = n by omega]
    simpa only [mul_one] using h

/-- **Improved FUP exponent for the middle-thirds set.** `β = log (5/4) / (4 log 3)`,
numerically `0.0508…`. -/
noncomputable def betaThreeCert : ℝ := Real.log (5 / 4) / (4 * Real.log 3)

theorem betaThreeCert_pos : 0 < betaThreeCert := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  unfold betaThreeCert
  positivity

/-- **The new exponent beats the row-sum exponent.**
`log (15/14)/(4 log 3) < log (5/4)/(4 log 3)`. -/
theorem betaThree_lt_betaThreeCert : betaThree < betaThreeCert := by
  have h3 : 0 < 4 * Real.log 3 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); linarith
  unfold betaThree betaThreeCert
  exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) h3

/-- **Fractal uncertainty for the middle-thirds Cantor set, `β ≈ 0.0508`.** For every `k`, with
`N = 3^k`, `‖1_{C_k} F_N 1_{C_k}‖² ≤ (5/4) N^{-2β}` with `β = log (5/4)/(4 log 3)`. -/
theorem middleThirds_fup_cert (k : ℕ) :
    FUPBound (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k)
      (5 / 4 * ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThreeCert))) := by
  have hr : (0 : ℝ) < 4 / 5 := by norm_num
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e : ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThreeCert)) = (4 / 5 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hr]
    congr 1
    rw [Nat.cast_pow, Real.log_pow, betaThreeCert, show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num,
      Real.log_inv]
    field_simp
    ring_nf
  refine (middleThirds_fup_pow_cert k).mono ?_
  rw [e]
  have hk : (k : ℝ) / 2 ≤ ((k / 2 : ℕ) : ℝ) + 1 := by
    have : k ≤ 2 * (k / 2) + 1 := by omega
    have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hmono : (4 / 5 : ℝ) ^ (((k / 2 : ℕ) : ℝ) + 1) ≤ (4 / 5 : ℝ) ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hr (by norm_num) hk
  rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_one] at hmono
  nlinarith [pow_nonneg hr.le (k / 2)]

/-- **Matrix form.** For every `k`, with `N = 3^k`, `‖(1_{C_k} F_N 1_{C_k}) v‖² ≤
(5/4) N^{-2β} ‖v‖²` for every `v : Fin N → ℂ`, where `F_N = Matrix.dftMatrix N (-1)` and
`β = log (5/4)/(4 log 3)`. -/
theorem middleThirds_fup_cert_matrix (k : ℕ) (v : Fin (3 ^ k) → ℂ) :
    ∑ l, ‖(restrictedDFT (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k) *ᵥ v) l‖ ^ 2 ≤
      5 / 4 * ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThreeCert)) * ∑ l, ‖v l‖ ^ 2 :=
  (middleThirds_fup_cert k).restrictedDFT_mulVec (by positivity) v

end MathlibExt.Analysis.Fourier.MiddleThirdsCert
