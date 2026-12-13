/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceBootstrapClosure

/-!
# Lace expansion, part E1: the `f₃` improvement

Packet P37-E1. P37-E (`LaceBootstrapClosure`) closed the high-dimensional bootstrap from three
named `Prop`s. This file proves the third, `lbc_F3Improvement d K`, from the other two: under
the `Λ_n → ℤ^d` limit (`lbc_BoxLimit d`) and the `ℤ^d` diagram bounds
(`lbc_DiagramBounds d K A`) with `A β_d ≤ 1/64`, every `0 ≤ p < p_c` in the bootstrap region
has `f₃(p) ≤ 500`; so `f₃ ≤ K/2` whenever `K ≥ 1000`.

## The argument

On the bootstrap region `τ̂_p(l) = A(l)/b(l)` with `A = 1 + Π̂_p`, `b = 1 - 2dp D̂ A`. The
discrete second difference of a quotient splits exactly (Slade, *The lace expansion and its
applications*, Lemma 5.7; `lbf_core`) as

`Δ_k(A/b)(l) = Δ_k A / b + ∑_± δA_± (1/b_± - 1/b) + A Δ_k(1/b)`,
`Δ_k(1/b) = -Δ_k b / (b₊ b₋) - 2 δb₊ δb₋ / (b b₊ b₋)`,

with `δf_± = f(l ± k) - f(l)`. Each first difference is written through the second difference
and the odd part `f(l + k) - f(l - k)`; for a cosine transform of `g` the odd part is
`-2 ∑_x g(x) sin(l·x) sin(k·x)`, bounded by AM-GM (`lbf_sq_le_of_forall`) by
`16 w² (1 - D̂(k))(1 - D̂(l))`. The denominators satisfy `b(l) ≥ (1 - μ_p D̂(l))/4` from the
identity at `k = 0`, which ties `2dp` to `μ_p = 1 - 1/χ(p)`, and cosine splitting
`1 - D̂(k) ≤ 2(1 - D̂(l ± k)) + 2(1 - D̂(l))` absorbs the leftover `1/b(l)`. The result is
`|Δ_k τ̂_p(l)| ≤ 500 U_{μ_p}(k, l)` with an absolute constant (`lbf_abs_lap_tauHat_le`).

The `Π`-side inputs come from `lbc_DiagramBounds` alone: the second difference
(`lbf_abs_lap_PiHat_le`, from P37-E's `lbc_abs_lap_PiHatN_le`) and the odd part
(`lbf_sq_odd_PiHat_le`, new). The hypothesis `f₃ ≤ K` enters only through the diagram bounds;
the improvement is that the bound `500` does not depend on `K`.

## Main results

* `lbf_core`: the real-variable quotient bound.
* `lbf_abs_lap_tauHat_le`: `|Δ_k τ̂_p(l)| ≤ 500 U_{μ_p}(k, l)`.
* `lbf_f3_le`: `f₃(p) ≤ 500`.
* `lbf_F3Improvement`: `lbc_F3Improvement d K` for `K ≥ 1000`, `A ≥ 0`, `A β_d ≤ 1/64`.
* `lbf_triangleCondition`: the P37 target from `lbc_BoxLimit` and `lbc_DiagramBounds` alone
  (one `K ≥ 1000`, one `A ≥ 0`, all `d ≥ d₀`).

## Scope

No new named `Prop`. The constants (`1/64`, `500`, `1000`) are crude and absolute; no numerics
are used.

## References

* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 5 (Lemma 5.7).
* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* M. Heydenreich, R. van der Hofstad, *Progress in High-Dimensional Percolation and Random
  Graphs*, CRM Short Courses (2017), Ch. 10.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. Real algebra -/

/-- `y² ≤ c²` with `c ≥ 0` gives `|y| ≤ c`. -/
theorem lbf_abs_le_of_sq_le {y c : ℝ} (hc : 0 ≤ c) (h : y ^ 2 ≤ c ^ 2) : |y| ≤ c :=
  (sq_le_sq₀ (abs_nonneg y) hc).mp (by rwa [sq_abs])

/-- `|ab| ≤ 2 W s` from `a² ≤ 2s`, `b² ≤ 2 W² s`. -/
theorem lbf_abs_mul_le {a b W s : ℝ} (hW : 0 ≤ W) (hs : 0 ≤ s) (ha : a ^ 2 ≤ 2 * s)
    (hb : b ^ 2 ≤ 2 * W ^ 2 * s) : |a * b| ≤ 2 * W * s := by
  refine lbf_abs_le_of_sq_le (by positivity) ?_
  rw [mul_pow]
  calc a ^ 2 * b ^ 2 ≤ (2 * s) * (2 * W ^ 2 * s) :=
        mul_le_mul ha hb (sq_nonneg _) (by positivity)
    _ = (2 * W * s) ^ 2 := by ring

/-- First and product differences from the second difference `Δ` and the odd part `q`:
with `δ± = f(l ± k) - f(l)`: `δ±² ≤ 2 w² s` and `|δ₊ δ₋| ≤ w² s`, where
`s = u² + 4uv`. -/
theorem lbf_diff_bounds {f0 fp fm w u v : ℝ}
    (hl : |fp + fm - 2 * f0| ≤ 2 * w * u) (hq : (fp - fm) ^ 2 ≤ 16 * w ^ 2 * u * v) :
    (fp - f0) ^ 2 ≤ 2 * w ^ 2 * (u ^ 2 + 4 * u * v) ∧
      (fm - f0) ^ 2 ≤ 2 * w ^ 2 * (u ^ 2 + 4 * u * v) ∧
      |(fp - f0) * (fm - f0)| ≤ w ^ 2 * (u ^ 2 + 4 * u * v) := by
  have hl2 : (fp + fm - 2 * f0) ^ 2 ≤ (2 * w * u) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  refine ⟨by nlinarith [sq_nonneg (fp + fm - 2 * f0 - (fp - fm))],
    by nlinarith [sq_nonneg (fp + fm - 2 * f0 + (fp - fm))], ?_⟩
  have : (fp - f0) * (fm - f0) = (fp + fm - 2 * f0) ^ 2 / 4 - (fp - fm) ^ 2 / 4 := by ring
  rw [this, abs_le]
  constructor <;> nlinarith [sq_nonneg (fp + fm - 2 * f0), sq_nonneg (fp - fm)]

/-- **Denominator lower bounds.** With `b = 1 - m D (1 + P)` and the identity at `0`,
`1 - m (1 + P₀₀) = (1 + P₀₀)(1 - μ)`: `b ≥ (1 - μ D)/4` and
`b ≥ (11/16) m (1 - D)`. -/
theorem lbf_den {x m μ D P00 P : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 64) (hm0 : 0 ≤ m)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hD : |D| ≤ 1) (hP00 : |P00| ≤ 4 * x)
    (hd : |P00 - P| ≤ 16 * x * (1 - D)) (hid : 1 - m * (1 + P00) = (1 + P00) * (1 - μ)) :
    (1 - μ * D) / 4 ≤ 1 - m * D * (1 + P) ∧
      11 / 16 * (m * (1 - D)) ≤ 1 - m * D * (1 + P) := by
  obtain ⟨hD1, hD2⟩ := abs_le.mp hD
  obtain ⟨hP1, hP2⟩ := abs_le.mp hP00
  have hv : 0 ≤ 1 - D := by linarith
  have key : 1 - m * D * (1 + P) =
      (1 + P00) * (1 - μ) + m * ((1 + P00) * (1 - D) + D * (P00 - P)) := by linear_combination hid
  have hDP : -(16 * x * (1 - D)) ≤ D * (P00 - P) := by
    have : |D * (P00 - P)| ≤ 16 * x * (1 - D) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hD).trans hd
    exact (abs_le.mp this).1
  have hlow : 15 / 16 * (1 - μ) + 11 / 16 * (m * (1 - D)) ≤ 1 - m * D * (1 + P) := by
    rw [key]
    have h1 : 15 / 16 * (1 - μ) ≤ (1 + P00) * (1 - μ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 11 / 16 * (1 - D) ≤ (1 + P00) * (1 - D) + D * (P00 - P) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hm0]
  refine ⟨?_, by nlinarith⟩
  -- `m` is within `1/15` of `μ`
  have hmμ : (m - μ) * (1 + P00) = -P00 := by linear_combination -hid
  have hmμ' : μ - 1 / 15 ≤ m := by
    by_contra h
    push Not at h
    have : (μ - m) * (1 + P00) ≤ 4 * x := by nlinarith
    nlinarith
  rcases le_or_gt (1 / 2) μ with hμ | hμ
  · have : 13 / 15 * μ ≤ m := by linarith
    have h3 : 13 / 15 * μ * (1 - D) ≤ m * (1 - D) := mul_le_mul_of_nonneg_right this hv
    nlinarith [mul_nonneg hμ0 hv]
  · nlinarith [mul_le_mul_of_nonneg_left hD1 hμ0, mul_le_mul_of_nonneg_left hD2 hμ0]

/-- Bounds on a weight `1 - μ D` with `0 ≤ μ < 1`, `|D| ≤ 1`. -/
theorem lbf_e_bounds {μ D : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hD : |D| ≤ 1) :
    0 < 1 - μ * D ∧ 1 - μ * D ≤ 2 ∧ 1 / 2 ≤ 1 / (1 - μ * D) ∧
      1 - D ≤ 2 * (1 - μ * D) := by
  obtain ⟨hD1, hD2⟩ := abs_le.mp hD
  have h1 := mul_le_mul_of_nonneg_left hD1 hμ0
  have h2 := mul_le_mul_of_nonneg_left hD2 hμ0
  have hpos : 0 < 1 - μ * D := by nlinarith
  refine ⟨hpos, by nlinarith, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hpos]; nlinarith
  · rcases le_or_gt 0 D with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hμ1.le h]
    · nlinarith

/-- `1/b ≤ 4/e` and `m v / b ≤ 2` from the denominator bounds. -/
theorem lbf_inv_bounds {b e m v : ℝ} (he : 0 < e) (hbe : e / 4 ≤ b)
    (hbm : 11 / 16 * (m * v) ≤ b) :
    0 < b ∧ 0 ≤ 1 / b ∧ 1 / b ≤ 4 * (1 / e) ∧ m * v * (1 / b) ≤ 2 := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hbe
  refine ⟨hb, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hb]
    calc (1 : ℝ) = 4 * (1 / e) * (e / 4) := by field_simp
      _ ≤ 4 * (1 / e) * b := by gcongr
  · rw [← div_eq_mul_one_div, div_le_iff₀ hb]; linarith

theorem lbf_W_facts {W s u : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4) (hs0 : 0 ≤ s)
    (hu0 : 0 ≤ u) :
    W * s ≤ 1 / 4 * s ∧ W ^ 2 * s ≤ 1 / 16 * s ∧ W * u ≤ 1 / 4 * u := by
  have h2 : W ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hW0 hW1 2
  exact ⟨mul_le_mul_of_nonneg_right hW1 hs0,
    mul_le_mul_of_nonneg_right (h2.trans_eq (by norm_num)) hs0,
    mul_le_mul_of_nonneg_right hW1 hu0⟩

/-- `|(P_j - P_0) X_j| ≤ s` with `X_j = (1 + P_j)(D_j - D_0) + D_0 (P_j - P_0)`. -/
theorem lbf_PX {Pj P0 Dj D0 W s : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4) (hs0 : 0 ≤ s)
    (hD0 : |D0| ≤ 1) (hAj : |1 + Pj| ≤ 17 / 16) (hDP : |(Dj - D0) * (Pj - P0)| ≤ 2 * W * s)
    (hP2 : (Pj - P0) ^ 2 ≤ 2 * W ^ 2 * s) :
    |(Pj - P0) * ((1 + Pj) * (Dj - D0) + D0 * (Pj - P0))| ≤ s := by
  have e : (Pj - P0) * ((1 + Pj) * (Dj - D0) + D0 * (Pj - P0)) =
      (1 + Pj) * ((Dj - D0) * (Pj - P0)) + D0 * (Pj - P0) ^ 2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (1 + Pj), abs_mul D0, abs_of_nonneg (sq_nonneg (Pj - P0))]
  have h1 : |1 + Pj| * |(Dj - D0) * (Pj - P0)| ≤ 17 / 16 * (2 * W * s) :=
    mul_le_mul hAj hDP (abs_nonneg _) (by norm_num)
  have h2 : |D0| * (Pj - P0) ^ 2 ≤ 1 * (2 * W ^ 2 * s) :=
    mul_le_mul hD0 hP2 (sq_nonneg _) zero_le_one
  obtain ⟨h3, h4, -⟩ := lbf_W_facts hW0 hW1 hs0 hs0
  linarith

/-- `|X₊ X₋| ≤ 3 s`. -/
theorem lbf_XX {Pp Pm P0 Dp Dm D0 W s : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4) (hs0 : 0 ≤ s)
    (hD0 : |D0| ≤ 1) (hAp : |1 + Pp| ≤ 17 / 16) (hAm : |1 + Pm| ≤ 17 / 16)
    (hDpm : |(Dp - D0) * (Dm - D0)| ≤ s) (hDPpm : |(Dp - D0) * (Pm - P0)| ≤ 2 * W * s)
    (hDPmp : |(Dm - D0) * (Pp - P0)| ≤ 2 * W * s) (hPpm : |(Pp - P0) * (Pm - P0)| ≤ W ^ 2 * s) :
    |((1 + Pp) * (Dp - D0) + D0 * (Pp - P0)) * ((1 + Pm) * (Dm - D0) + D0 * (Pm - P0))|
      ≤ 3 * s := by
  have e : ((1 + Pp) * (Dp - D0) + D0 * (Pp - P0)) * ((1 + Pm) * (Dm - D0) + D0 * (Pm - P0)) =
      ((1 + Pp) * (1 + Pm)) * ((Dp - D0) * (Dm - D0)) +
      ((1 + Pp) * D0) * ((Dp - D0) * (Pm - P0)) + (D0 * (1 + Pm)) * ((Dm - D0) * (Pp - P0)) +
      D0 ^ 2 * ((Pp - P0) * (Pm - P0)) := by ring
  rw [e]
  have hAA : |(1 + Pp) * (1 + Pm)| ≤ 17 / 16 * (17 / 16) := by
    rw [abs_mul]; exact mul_le_mul hAp hAm (abs_nonneg _) (by norm_num)
  have hAD : |(1 + Pp) * D0| ≤ 17 / 16 * 1 := by
    rw [abs_mul]; exact mul_le_mul hAp hD0 (abs_nonneg _) (by norm_num)
  have hDA : |D0 * (1 + Pm)| ≤ 1 * (17 / 16) := by
    rw [abs_mul]; exact mul_le_mul hD0 hAm (abs_nonneg _) zero_le_one
  have hDD : |D0 ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hD0
  have t1 := mul_le_mul hAA hDpm (abs_nonneg _) (by norm_num)
  have t2 := mul_le_mul hAD hDPpm (abs_nonneg _) (by norm_num)
  have t3 := mul_le_mul hDA hDPmp (abs_nonneg _) (by norm_num)
  have t4 := mul_le_mul hDD hPpm (abs_nonneg _) zero_le_one
  rw [← abs_mul] at t1 t2 t3 t4
  have a1 := abs_add_le (((1 + Pp) * (1 + Pm)) * ((Dp - D0) * (Dm - D0)) +
      ((1 + Pp) * D0) * ((Dp - D0) * (Pm - P0)) + (D0 * (1 + Pm)) * ((Dm - D0) * (Pp - P0)))
    (D0 ^ 2 * ((Pp - P0) * (Pm - P0)))
  have a2 := abs_add_le (((1 + Pp) * (1 + Pm)) * ((Dp - D0) * (Dm - D0)) +
      ((1 + Pp) * D0) * ((Dp - D0) * (Pm - P0))) ((D0 * (1 + Pm)) * ((Dm - D0) * (Pp - P0)))
  have a3 := abs_add_le (((1 + Pp) * (1 + Pm)) * ((Dp - D0) * (Dm - D0)))
    (((1 + Pp) * D0) * ((Dp - D0) * (Pm - P0)))
  obtain ⟨h3, h4, -⟩ := lbf_W_facts hW0 hW1 hs0 hs0
  linarith

/-- `|Δ G| ≤ 13 u` for `G = D (1 + P)`. -/
theorem lbf_Z {Pp Pm P0 Dp Dm D0 W s u : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4) (hs0 : 0 ≤ s)
    (hu0 : 0 ≤ u) (hs10 : s ≤ 10 * u) (hD0 : |D0| ≤ 1) (hA0 : |1 + P0| ≤ 17 / 16)
    (hPl : |Pp + Pm - 2 * P0| ≤ 2 * W * u) (hDl : |Dp + Dm - 2 * D0| ≤ 2 * 1 * u)
    (hDPp : |(Dp - D0) * (Pp - P0)| ≤ 2 * W * s) (hDPm : |(Dm - D0) * (Pm - P0)| ≤ 2 * W * s) :
    |D0 * (Pp + Pm - 2 * P0) + (1 + P0) * (Dp + Dm - 2 * D0) +
      (Dp - D0) * (Pp - P0) + (Dm - D0) * (Pm - P0)| ≤ 13 * u := by
  have t1 : |D0 * (Pp + Pm - 2 * P0)| ≤ 1 * (2 * W * u) := by
    rw [abs_mul]; exact mul_le_mul hD0 hPl (abs_nonneg _) zero_le_one
  have t2 : |(1 + P0) * (Dp + Dm - 2 * D0)| ≤ 17 / 16 * (2 * 1 * u) := by
    rw [abs_mul]; exact mul_le_mul hA0 hDl (abs_nonneg _) (by norm_num)
  have a1 := abs_add_le (D0 * (Pp + Pm - 2 * P0) + (1 + P0) * (Dp + Dm - 2 * D0) +
    (Dp - D0) * (Pp - P0)) ((Dm - D0) * (Pm - P0))
  have a2 := abs_add_le (D0 * (Pp + Pm - 2 * P0) + (1 + P0) * (Dp + Dm - 2 * D0))
    ((Dp - D0) * (Pp - P0))
  have a3 := abs_add_le (D0 * (Pp + Pm - 2 * P0)) ((1 + P0) * (Dp + Dm - 2 * D0))
  obtain ⟨h3, -, h5⟩ := lbf_W_facts hW0 hW1 hs0 hu0
  linarith

/-! ### The five terms of the quotient decomposition -/

section Terms

variable {u ib0 ibp ibm ie0 iep iem : ℝ}

theorem lbf_T1 {dP W : ℝ} (hW1 : W ≤ 1 / 4) (hu0 : 0 ≤ u) (hib00 : 0 ≤ ib0)
    (hib0 : ib0 ≤ 4 * ie0) (hiep : 1 / 2 ≤ iep) (hdP : |dP| ≤ 2 * W * u) :
    |dP * ib0| ≤ 4 * u * (ie0 * iep) := by
  have hie0 : 0 ≤ ie0 := by linarith
  rw [abs_mul, abs_of_nonneg hib00]
  have h1 : |dP| ≤ u / 2 := hdP.trans (by nlinarith)
  have h2 := mul_le_mul h1 hib0 hib00 (by positivity)
  have h3 : ie0 * (1 / 2) ≤ ie0 * iep := mul_le_mul_of_nonneg_left hiep hie0
  have h4 := mul_le_mul_of_nonneg_left h3 hu0
  nlinarith

/-- The mixed term `δA₊ (1/b₊ - 1/b₀)`. -/
theorem lbf_T2 {Y m s v vj ibj iej : ℝ} (hu0 : 0 ≤ u)
    (hY : |Y| ≤ m * s) (hms : m * s ≤ u * (2 * (m * vj) + 6 * (m * v)))
    (hmvj : m * vj * ibj ≤ 2) (hmv0 : m * v * ib0 ≤ 2)
    (hib00 : 0 ≤ ib0) (hibj0 : 0 ≤ ibj) (hib0 : ib0 ≤ 4 * ie0) (hibj : ibj ≤ 4 * iej)
    (hie0 : 1 / 2 ≤ ie0) (hiej : 1 / 2 ≤ iej) :
    |Y * ib0 * ibj| ≤ 128 * u * (ie0 * iej) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hib00, abs_of_nonneg hibj0]
  have hb := mul_nonneg hib00 hibj0
  have h1 : |Y| * ib0 * ibj ≤ u * (2 * (m * vj) + 6 * (m * v)) * ib0 * ibj := by
    rw [mul_assoc, mul_assoc _ ib0]
    exact mul_le_mul_of_nonneg_right (hY.trans hms) hb
  have e : u * (2 * (m * vj) + 6 * (m * v)) * ib0 * ibj =
      2 * u * ib0 * (m * vj * ibj) + 6 * u * ibj * (m * v * ib0) := by ring
  have h2 : 2 * u * ib0 * (m * vj * ibj) ≤ 2 * u * ib0 * 2 :=
    mul_le_mul_of_nonneg_left hmvj (by positivity)
  have h3 : 6 * u * ibj * (m * v * ib0) ≤ 6 * u * ibj * 2 :=
    mul_le_mul_of_nonneg_left hmv0 (by positivity)
  have h4 := mul_le_mul_of_nonneg_left hib0 hu0
  have h5 := mul_le_mul_of_nonneg_left hibj hu0
  have hie00 : 0 ≤ ie0 := by linarith
  have hiej0 : 0 ≤ iej := by linarith
  have h6 : ie0 * (1 / 2) ≤ ie0 * iej := mul_le_mul_of_nonneg_left hiej hie00
  have h7 : (1 / 2) * iej ≤ ie0 * iej := mul_le_mul_of_nonneg_right hie0 hiej0
  have h8 := mul_le_mul_of_nonneg_left h6 hu0
  have h9 := mul_le_mul_of_nonneg_left h7 hu0
  nlinarith

/-- The term `A₀ Δb / (b₊ b₋)`. -/
theorem lbf_T4 {A B m : ℝ} (hm : m ≤ 2) (hu0 : 0 ≤ u) (hA : |A| ≤ 17 / 16)
    (hB : |B| ≤ m * (13 * u)) (hibp0 : 0 ≤ ibp) (hibm0 : 0 ≤ ibm)
    (hibp : ibp ≤ 4 * iep) (hibm : ibm ≤ 4 * iem) :
    |A * B * ibp * ibm| ≤ 448 * u * (iep * iem) := by
  have hiep0 : 0 ≤ iep := by linarith
  have hiem0 : 0 ≤ iem := by linarith
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hibp0, abs_of_nonneg hibm0]
  have hB' : |B| ≤ 26 * u := hB.trans (by nlinarith)
  have h1 : |A| * |B| ≤ 17 / 16 * (26 * u) := mul_le_mul hA hB' (abs_nonneg _) (by norm_num)
  have h2 : ibp * ibm ≤ 4 * iep * (4 * iem) := mul_le_mul hibp hibm hibm0 (by linarith)
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : 0 ≤ u * (iep * iem) := by positivity
  calc |A| * |B| * ibp * ibm = |A| * |B| * (ibp * ibm) := by ring
    _ ≤ 17 / 16 * (26 * u) * (4 * iep * (4 * iem)) := h3
    _ ≤ 448 * u * (iep * iem) := by nlinarith

/-- The term `2 A₀ (b₊ - b₀)(b₋ - b₀) / (b₀ b₊ b₋)`. -/
theorem lbf_T5 {A XX m s v vp : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 2) (hu0 : 0 ≤ u) (hs0 : 0 ≤ s)
    (hA : |A| ≤ 17 / 16) (hXX : |XX| ≤ 3 * s) (hms : m * s ≤ u * (2 * (m * vp) + 6 * (m * v)))
    (hmvp : m * vp * ibp ≤ 2) (hmv0 : m * v * ib0 ≤ 2)
    (hib00 : 0 ≤ ib0) (hibp0 : 0 ≤ ibp) (hibm0 : 0 ≤ ibm) (hib0 : ib0 ≤ 4 * ie0)
    (hibp : ibp ≤ 4 * iep) (hibm : ibm ≤ 4 * iem) (hie0 : 0 ≤ ie0) (hiep : 0 ≤ iep)
    (hiem : 0 ≤ iem) :
    |2 * A * (m ^ 2 * XX) * ib0 * ibp * ibm| ≤
      3264 * u * (iem * ie0 + ie0 * iep + iem * iep) := by
  set Q := ib0 * ibp * ibm with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have e : |2 * A * (m ^ 2 * XX) * ib0 * ibp * ibm| = 2 * (|A| * (m ^ 2 * |XX|)) * Q := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hib00,
      abs_of_nonneg hibp0, abs_of_nonneg hibm0, abs_of_nonneg (sq_nonneg m),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hQ]
    ring
  rw [e]
  have hR0 : 0 ≤ u * (2 * (m * vp) + 6 * (m * v)) := le_trans (by positivity) hms
  have h1 : |A| * (m ^ 2 * |XX|) ≤ 17 / 16 * (3 * (m * (u * (2 * (m * vp) + 6 * (m * v))))) := by
    have a : m ^ 2 * |XX| ≤ m ^ 2 * (3 * s) := mul_le_mul_of_nonneg_left hXX (sq_nonneg m)
    have b : m ^ 2 * (3 * s) ≤ 3 * (m * (u * (2 * (m * vp) + 6 * (m * v)))) := by
      have := mul_le_mul_of_nonneg_left hms hm0
      calc m ^ 2 * (3 * s) = 3 * (m * (m * s)) := by ring
        _ ≤ _ := by linarith
    exact mul_le_mul hA (a.trans b) (by positivity) (by norm_num)
  have e2 : m * (u * (2 * (m * vp) + 6 * (m * v))) * Q =
      m * u * (2 * (m * vp * ibp) * (ib0 * ibm) + 6 * (m * v * ib0) * (ibp * ibm)) := by
    rw [hQ]; ring
  have hq1 : 0 ≤ ib0 * ibm := mul_nonneg hib00 hibm0
  have hq2 : 0 ≤ ibp * ibm := mul_nonneg hibp0 hibm0
  have h3 : 2 * (m * vp * ibp) * (ib0 * ibm) + 6 * (m * v * ib0) * (ibp * ibm) ≤
      4 * (ib0 * ibm) + 12 * (ibp * ibm) := by
    have a := mul_le_mul_of_nonneg_right hmvp hq1
    have b := mul_le_mul_of_nonneg_right hmv0 hq2
    linarith
  have h4 : ib0 * ibm ≤ 4 * ie0 * (4 * iem) := mul_le_mul hib0 hibm hibm0 (by linarith)
  have h5 : ibp * ibm ≤ 4 * iep * (4 * iem) := mul_le_mul hibp hibm hibm0 (by linarith)
  have hmu : 0 ≤ m * u := mul_nonneg hm0 hu0
  have h6 : m * u * (2 * (m * vp * ibp) * (ib0 * ibm) + 6 * (m * v * ib0) * (ibp * ibm)) ≤
      2 * u * (4 * (4 * ie0 * (4 * iem)) + 12 * (4 * iep * (4 * iem))) := by
    calc _ ≤ m * u * (4 * (ib0 * ibm) + 12 * (ibp * ibm)) := mul_le_mul_of_nonneg_left h3 hmu
      _ ≤ m * u * (4 * (4 * ie0 * (4 * iem)) + 12 * (4 * iep * (4 * iem))) := by
        apply mul_le_mul_of_nonneg_left _ hmu; linarith
      _ ≤ 2 * u * (4 * (4 * ie0 * (4 * iem)) + 12 * (4 * iep * (4 * iem))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hm hu0
  have h7 : 2 * (|A| * (m ^ 2 * |XX|)) * Q ≤
      2 * (17 / 16 * (3 * (m * (u * (2 * (m * vp) + 6 * (m * v)))))) * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ0; linarith
  have h8 : 2 * (17 / 16 * (3 * (m * (u * (2 * (m * vp) + 6 * (m * v)))))) * Q =
      51 / 8 * (m * (u * (2 * (m * vp) + 6 * (m * v))) * Q) := by ring
  rw [h8, e2] at h7
  have hn1 : 0 ≤ u * (iem * ie0) := by positivity
  have hn2 : 0 ≤ u * (ie0 * iep) := by positivity
  have hn3 : 0 ≤ u * (iem * iep) := by positivity
  nlinarith

end Terms
/-- Assembly of the five term bounds. -/
theorem lbf_assemble {x m s u ek v vp vm P0 Pp Pm b0 bp bm Xp Xm Z ib0 ibp ibm ie0 iep
    iem : ℝ} (hx : x ≤ 1 / 64) (hm0 : 0 ≤ m) (hm : m ≤ 2) (hu0 : 0 ≤ u) (hs0 : 0 ≤ s)
    (huk : u ≤ 2 * ek) (hP0 : |1 + P0| ≤ 17 / 16)
    (hPl : |Pp + Pm - 2 * P0| ≤ 2 * (16 * x) * u)
    (hGp : bp - b0 = -m * Xp) (hGm : bm - b0 = -m * Xm) (hGl : bp + bm - 2 * b0 = -m * Z)
    (hXp : |(Pp - P0) * Xp| ≤ s) (hXm : |(Pm - P0) * Xm| ≤ s) (hXX : |Xp * Xm| ≤ 3 * s)
    (hZ : |Z| ≤ 13 * u)
    (hmsp : m * s ≤ u * (2 * (m * vp) + 6 * (m * v)))
    (hmsm : m * s ≤ u * (2 * (m * vm) + 6 * (m * v)))
    (hmv0 : m * v * ib0 ≤ 2) (hmvp : m * vp * ibp ≤ 2) (hmvm : m * vm * ibm ≤ 2)
    (hib00 : 0 ≤ ib0) (hibp0 : 0 ≤ ibp) (hibm0 : 0 ≤ ibm) (hib0 : ib0 ≤ 4 * ie0)
    (hibp : ibp ≤ 4 * iep) (hibm : ibm ≤ 4 * iem) (hie0 : 1 / 2 ≤ ie0) (hiep : 1 / 2 ≤ iep)
    (hiem : 1 / 2 ≤ iem) :
    |(Pp + Pm - 2 * P0) * ib0 + (Pp - P0) * (b0 - bp) * ib0 * ibp +
      (Pm - P0) * (b0 - bm) * ib0 * ibm - (1 + P0) * (bp + bm - 2 * b0) * ibp * ibm -
      2 * (1 + P0) * (bp - b0) * (bm - b0) * ib0 * ibp * ibm| ≤
      500 * (16 * ek * (iem * ie0 + ie0 * iep + iem * iep)) := by
  have hW1 : 16 * x ≤ 1 / 4 := by linarith
  have hYp : |(Pp - P0) * (b0 - bp)| ≤ m * s := by
    rw [show (Pp - P0) * (b0 - bp) = m * ((Pp - P0) * Xp) by linear_combination (P0 - Pp) * hGp,
      abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul_of_nonneg_left hXp hm0
  have hYm : |(Pm - P0) * (b0 - bm)| ≤ m * s := by
    rw [show (Pm - P0) * (b0 - bm) = m * ((Pm - P0) * Xm) by linear_combination (P0 - Pm) * hGm,
      abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul_of_nonneg_left hXm hm0
  have hB : |bp + bm - 2 * b0| ≤ m * (13 * u) := by
    rw [hGl, abs_mul, abs_neg, abs_of_nonneg hm0]
    exact mul_le_mul_of_nonneg_left hZ hm0
  have hBB : 2 * (1 + P0) * (bp - b0) * (bm - b0) * ib0 * ibp * ibm =
      2 * (1 + P0) * (m ^ 2 * (Xp * Xm)) * ib0 * ibp * ibm := by rw [hGp, hGm]; ring
  have hie00 : 0 ≤ ie0 := by linarith
  have hiep0 : 0 ≤ iep := by linarith
  have hiem0 : 0 ≤ iem := by linarith
  have t1 := lbf_T1 hW1 hu0 hib00 hib0 hiep hPl
  have t2 := lbf_T2 hu0 hYp hmsp hmvp hmv0 hib00 hibp0 hib0 hibp hie0 hiep
  have t3 := lbf_T2 hu0 hYm hmsm hmvm hmv0 hib00 hibm0 hib0 hibm hie0 hiem
  have t4 := lbf_T4 hm hu0 hP0 hB hibp0 hibm0 hibp hibm
  have t5 := lbf_T5 hm0 hm hu0 hs0 hP0 hXX hmsp hmvp hmv0 hib00 hibp0 hibm0 hib0 hibp hibm
    hie00 hiep0 hiem0
  rw [hBB]
  have hV0 : 0 ≤ iem * ie0 + ie0 * iep + iem * iep := by positivity
  have hn1 : 0 ≤ u * (iem * ie0) := by positivity
  have hn2 : 0 ≤ u * (ie0 * iep) := by positivity
  have hn3 : 0 ≤ u * (iem * iep) := by positivity
  have hk := mul_le_mul_of_nonneg_right huk hV0
  rw [abs_le] at t1 t2 t3 t4 t5 ⊢
  constructor <;> linarith

/-- **The quotient bound** (Slade, *The lace expansion and its applications*, Lemma 5.7, in the
form needed here). For `τ_j = A_j / b_j` with `A_j = 1 + P_j`, `b_j = 1 - m D_j A_j`
(`j = l, l ± k`), under the stated smallness of `P`, the identity at `0`, the second-difference
and odd-part bounds on `D` and `P`, and the cosine splitting `1 - D_k ≤ 2(1 - D_{l±k}) +
2(1 - D_l)`: `|Δ_k τ(l)| ≤ 500 U_μ(k, l)`. -/
theorem lbf_core {x m μ Dk D0 Dp Dm P00 P0 Pp Pm t0 tp tm : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 64) (hm0 : 0 ≤ m) (hm : m ≤ 2) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hDk : |Dk| ≤ 1) (hD0 : |D0| ≤ 1) (hDp : |Dp| ≤ 1) (hDm : |Dm| ≤ 1)
    (hP00 : |P00| ≤ 4 * x) (hP0 : |P0| ≤ 4 * x) (hPp : |Pp| ≤ 4 * x) (hPm : |Pm| ≤ 4 * x)
    (hd0 : |P00 - P0| ≤ 16 * x * (1 - D0)) (hdp : |P00 - Pp| ≤ 16 * x * (1 - Dp))
    (hdm : |P00 - Pm| ≤ 16 * x * (1 - Dm))
    (hid : 1 - m * (1 + P00) = (1 + P00) * (1 - μ))
    (ht0 : t0 * (1 - m * D0 * (1 + P0)) = 1 + P0)
    (htp : tp * (1 - m * Dp * (1 + Pp)) = 1 + Pp)
    (htm : tm * (1 - m * Dm * (1 + Pm)) = 1 + Pm)
    (hDl : |Dp + Dm - 2 * D0| ≤ 2 * 1 * (1 - Dk))
    (hDq : (Dp - Dm) ^ 2 ≤ 16 * 1 ^ 2 * (1 - Dk) * (1 - D0))
    (hPl : |Pp + Pm - 2 * P0| ≤ 2 * (16 * x) * (1 - Dk))
    (hPq : (Pp - Pm) ^ 2 ≤ 16 * (16 * x) ^ 2 * (1 - Dk) * (1 - D0))
    (hup : 1 - Dk ≤ 2 * (1 - Dp) + 2 * (1 - D0)) (hum : 1 - Dk ≤ 2 * (1 - Dm) + 2 * (1 - D0)) :
    |tp + tm - 2 * t0| ≤ 500 * (16 * (1 - μ * Dk) * (1 / (1 - μ * Dm) * (1 / (1 - μ * D0)) +
      1 / (1 - μ * D0) * (1 / (1 - μ * Dp)) + 1 / (1 - μ * Dm) * (1 / (1 - μ * Dp)))) := by
  -- denominators
  obtain ⟨hb0e, hb0m⟩ := lbf_den hx0 hx hm0 hμ0 hμ1 hD0 hP00 hd0 hid
  obtain ⟨hbpe, hbpm⟩ := lbf_den hx0 hx hm0 hμ0 hμ1 hDp hP00 hdp hid
  obtain ⟨hbme, hbmm⟩ := lbf_den hx0 hx hm0 hμ0 hμ1 hDm hP00 hdm hid
  obtain ⟨he0, -, hie0, -⟩ := lbf_e_bounds hμ0 hμ1 hD0
  obtain ⟨hep, -, hiep, -⟩ := lbf_e_bounds hμ0 hμ1 hDp
  obtain ⟨hem, -, hiem, -⟩ := lbf_e_bounds hμ0 hμ1 hDm
  obtain ⟨-, -, -, huk⟩ := lbf_e_bounds hμ0 hμ1 hDk
  obtain ⟨hb0, hib00, hib0, hmv0⟩ := lbf_inv_bounds he0 hb0e hb0m
  obtain ⟨hbp, hibp0, hibp, hmvp⟩ := lbf_inv_bounds hep hbpe hbpm
  obtain ⟨hbm, hibm0, hibm, hmvm⟩ := lbf_inv_bounds hem hbme hbmm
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
  -- scales
  set u := 1 - Dk with hu
  set v := 1 - D0 with hv
  set W := 16 * x with hW
  have hu0 : 0 ≤ u := by have := (abs_le.mp hDk).2; linarith
  have hu2 : u ≤ 2 := by have := (abs_le.mp hDk).1; linarith
  have hv0 : 0 ≤ v := by have := (abs_le.mp hD0).2; linarith
  have hv2 : v ≤ 2 := by have := (abs_le.mp hD0).1; linarith
  have hvp0 : 0 ≤ 1 - Dp := by have := (abs_le.mp hDp).2; linarith
  have hvm0 : 0 ≤ 1 - Dm := by have := (abs_le.mp hDm).2; linarith
  have hW0 : 0 ≤ W := by positivity
  have hW1 : W ≤ 1 / 4 := by rw [hW]; linarith
  set s := u ^ 2 + 4 * u * v with hs
  have hs0 : 0 ≤ s := by positivity
  have hs10 : s ≤ 10 * u := by
    have h1 := mul_le_mul_of_nonneg_left hu2 hu0
    have h2 := mul_le_mul_of_nonneg_left hv2 hu0
    rw [hs, sq]; linarith
  have hsp : s ≤ u * (2 * (1 - Dp) + 6 * v) := by
    have h1 := mul_le_mul_of_nonneg_left hup hu0
    rw [hs, sq]; linarith
  have hsm : s ≤ u * (2 * (1 - Dm) + 6 * v) := by
    have h1 := mul_le_mul_of_nonneg_left hum hu0
    rw [hs, sq]; linarith
  have hmsp : m * s ≤ u * (2 * (m * (1 - Dp)) + 6 * (m * v)) := by
    have := mul_le_mul_of_nonneg_left hsp hm0; linarith
  have hmsm : m * s ≤ u * (2 * (m * (1 - Dm)) + 6 * (m * v)) := by
    have := mul_le_mul_of_nonneg_left hsm hm0; linarith
  -- difference bounds
  obtain ⟨hDp2, hDm2, hDpm⟩ := lbf_diff_bounds (w := 1) hDl hDq
  obtain ⟨hPp2, hPm2, hPpm⟩ := lbf_diff_bounds (w := W) hPl hPq
  simp only [one_pow, mul_one, one_mul] at hDp2 hDm2 hDpm
  have hDPp : |(Dp - D0) * (Pp - P0)| ≤ 2 * W * s := lbf_abs_mul_le hW0 hs0 hDp2 hPp2
  have hDPm : |(Dm - D0) * (Pm - P0)| ≤ 2 * W * s := lbf_abs_mul_le hW0 hs0 hDm2 hPm2
  have hDPpm : |(Dp - D0) * (Pm - P0)| ≤ 2 * W * s := lbf_abs_mul_le hW0 hs0 hDp2 hPm2
  have hDPmp : |(Dm - D0) * (Pp - P0)| ≤ 2 * W * s := lbf_abs_mul_le hW0 hs0 hDm2 hPp2
  have hA : ∀ P : ℝ, |P| ≤ 4 * x → |1 + P| ≤ 17 / 16 := fun P hP => by
    rw [abs_le] at hP ⊢; constructor <;> linarith
  have hA0 := hA P0 hP0
  have hAp := hA Pp hPp
  have hAm := hA Pm hPm
  have hXp := lbf_PX hW0 hW1 hs0 hD0 hAp hDPp hPp2
  have hXm := lbf_PX hW0 hW1 hs0 hD0 hAm hDPm hPm2
  have hXX := lbf_XX hW0 hW1 hs0 hD0 hAp hAm hDpm hDPpm hDPmp hPpm
  have hZ := lbf_Z hW0 hW1 hs0 hu0 hs10 hD0 hA0 hPl hDl hDPp hDPm
  have hXp := lbf_PX hW0 hW1 hs0 hD0 hAp hDPp hPp2
  have hXm := lbf_PX hW0 hW1 hs0 hD0 hAm hDPm hPm2
  have hXX := lbf_XX hW0 hW1 hs0 hD0 hAp hAm hDpm hDPpm hDPmp hPpm
  have hZ := lbf_Z hW0 hW1 hs0 hu0 hs10 hD0 hA0 hPl hDl hDPp hDPm
  rw [hdec]
  exact lbf_assemble hx hm0 hm hu0 hs0 huk hA0 hPl (by rw [hGp]) (by rw [hGm])
    (by rw [hGl]) hXp hXm hXX hZ hmsp hmsm hmv0 hmvp hmvm hib00 hibp0 hibm0 hib0 hibp hibm
    hie0 hiep hiem


/-! ## B. Pointwise trigonometry and the odd-part extraction -/

/-- `Q² ≤ 4 α β` once `|Q| ≤ t α + β / t` for every `t > 0` (the AM-GM form of
Cauchy–Schwarz used for the odd part). -/
theorem lbf_sq_le_of_forall {Q α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ t : ℝ, 0 < t → |Q| ≤ t * α + β / t) : Q ^ 2 ≤ 4 * α * β := by
  by_contra hc
  push Not at hc
  have hQ : 0 < |Q| := by
    rcases (abs_nonneg Q).lt_or_eq with h' | h'
    · exact h'
    · rw [← sq_abs, ← h'] at hc; nlinarith [mul_nonneg hα hβ]
  rcases hα.lt_or_eq with hα' | hα'
  · have ht : 0 < |Q| / (2 * α) := by positivity
    have h1 := h _ ht
    have e1 : |Q| / (2 * α) * α = |Q| / 2 := by field_simp
    have e2 : β / (|Q| / (2 * α)) = 2 * α * β / |Q| := by field_simp
    rw [e1, e2] at h1
    have h2 : |Q| / 2 ≤ 2 * α * β / |Q| := by linarith
    rw [le_div_iff₀ hQ] at h2
    rw [← sq_abs] at hc
    nlinarith
  · subst hα'
    have ht : 0 < 2 * (β + 1) / |Q| := by positivity
    have h1 := h _ ht
    have e : β / (2 * (β + 1) / |Q|) = β * |Q| / (2 * (β + 1)) := by field_simp
    rw [mul_zero, zero_add, e, le_div_iff₀ (by positivity)] at h1
    nlinarith

/-- `2 |sin a sin b| ≤ 2t(1 - cos a) + 2(1 - cos b)/t`, i.e.
`|cos(a + b) - cos(a - b)| ≤ 2t(1 - cos a) + 2(1 - cos b)/t` for `t > 0`. -/
theorem lbf_abs_cos_add_sub_cos_sub_le (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    |Real.cos (a + b) - Real.cos (a - b)| ≤
      2 * t * (1 - Real.cos a) + 2 * (1 - Real.cos b) / t := by
  rw [Real.cos_add, Real.cos_sub,
    show Real.cos a * Real.cos b - Real.sin a * Real.sin b -
      (Real.cos a * Real.cos b + Real.sin a * Real.sin b) = -2 * (Real.sin a * Real.sin b) by ring,
    abs_mul, abs_neg, abs_two, abs_mul]
  have hsa : Real.sin a ^ 2 ≤ 2 * (1 - Real.cos a) := by
    nlinarith [Real.sin_sq_add_cos_sq a, Real.cos_le_one a, Real.neg_one_le_cos a]
  have hsb : Real.sin b ^ 2 ≤ 2 * (1 - Real.cos b) := by
    nlinarith [Real.sin_sq_add_cos_sq b, Real.cos_le_one b, Real.neg_one_le_cos b]
  -- `2|x||y| ≤ t x² + y²/t`
  have key : 2 * (|Real.sin a| * |Real.sin b|) ≤ t * Real.sin a ^ 2 + Real.sin b ^ 2 / t := by
    rw [← sq_abs (Real.sin a), ← sq_abs (Real.sin b), div_eq_mul_inv]
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    nlinarith [sq_nonneg (t * |Real.sin a| - |Real.sin b|), inv_pos.mpr ht,
      mul_nonneg (inv_pos.mpr ht).le (sq_nonneg (t * |Real.sin a| - |Real.sin b|))]
  have h2 : Real.sin b ^ 2 / t ≤ 2 * (1 - Real.cos b) / t :=
    div_le_div_of_nonneg_right hsb ht.le
  nlinarith [mul_le_mul_of_nonneg_left hsa ht.le]

/-- **Cosine splitting** in the form `1 - cos(a + b) ≤ 2(1 - cos a) + 2(1 - cos b)`. -/
theorem lbf_one_sub_cos_add_le (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  rw [lsb_one_sub_cos_eq, lsb_one_sub_cos_eq a, lsb_one_sub_cos_eq b,
    show (a + b) / 2 = a / 2 + b / 2 by ring]
  have h := lsb_abs_sin_add_le (a / 2) (b / 2)
  have h2 : Real.sin (a / 2 + b / 2) ^ 2 ≤ (|Real.sin (a / 2)| + |Real.sin (b / 2)|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_abs (Real.sin (a / 2)), sq_abs (Real.sin (b / 2)),
    sq_nonneg (|Real.sin (a / 2)| - |Real.sin (b / 2)|)]

/-! ## C. The SRW inputs -/

section SRW

variable {d : ℕ}

theorem lbf_Dhat_eq_avg (k : Fin d → ℝ) :
    htc_Dhat k = (1 / (d : ℝ)) * ∑ i, Real.cos (k i) := rfl

theorem lbf_one_sub_Dhat (hd : 0 < d) (k : Fin d → ℝ) :
    1 - htc_Dhat k = (1 / (d : ℝ)) * ∑ i, (1 - Real.cos (k i)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [lbf_Dhat_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

/-- `|Δ_k D̂(l)| ≤ 2 (1 - D̂(k))`. -/
theorem lbf_abs_lap_Dhat_le (hd : 0 < d) (k l : Fin d → ℝ) :
    |lsb_lap htc_Dhat k l| ≤ 2 * 1 * (1 - htc_Dhat k) := by
  have e : lsb_lap htc_Dhat k l =
      (1 / (d : ℝ)) *
        ∑ i, (Real.cos (l i + k i) + Real.cos (l i - k i) - 2 * Real.cos (l i)) := by
    unfold lsb_lap
    simp only [lbf_Dhat_eq_avg, Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [e, lbf_one_sub_Dhat hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
  have hpt : ∀ i, |Real.cos (l i + k i) + Real.cos (l i - k i) - 2 * Real.cos (l i)| ≤
      2 * (1 - Real.cos (k i)) := fun i => by
    rw [Real.cos_add, Real.cos_sub,
      show Real.cos (l i) * Real.cos (k i) - Real.sin (l i) * Real.sin (k i) +
        (Real.cos (l i) * Real.cos (k i) + Real.sin (l i) * Real.sin (k i)) - 2 * Real.cos (l i) =
        -2 * (Real.cos (l i) * (1 - Real.cos (k i))) by ring, abs_mul, abs_mul]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    norm_num
    exact mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _)) (Real.abs_cos_le_one _)
  have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i _ => hpt i)
  rw [← Finset.mul_sum] at hs
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / d)
  linarith

/-- The odd part of `D̂`: `(D̂(l + k) - D̂(l - k))² ≤ 16 (1 - D̂(k))(1 - D̂(l))`. -/
theorem lbf_sq_odd_Dhat_le (hd : 0 < d) (k l : Fin d → ℝ) :
    (htc_Dhat (l + k) - htc_Dhat (l - k)) ^ 2 ≤
      16 * 1 ^ 2 * (1 - htc_Dhat k) * (1 - htc_Dhat l) := by
  have hu : 0 ≤ 1 - htc_Dhat k := sub_nonneg.mpr (htc_Dhat_le_one hd k)
  have hv : 0 ≤ 1 - htc_Dhat l := sub_nonneg.mpr (htc_Dhat_le_one hd l)
  have hf : ∀ t : ℝ, 0 < t → |htc_Dhat (l + k) - htc_Dhat (l - k)| ≤
      t * (2 * (1 - htc_Dhat l)) + 2 * (1 - htc_Dhat k) / t := by
    intro t ht
    have e : htc_Dhat (l + k) - htc_Dhat (l - k) =
        (1 / (d : ℝ)) * ∑ i, (Real.cos (l i + k i) - Real.cos (l i - k i)) := by
      simp only [lbf_Dhat_eq_avg, Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib]; ring
    rw [e, lbf_one_sub_Dhat hd, lbf_one_sub_Dhat hd, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
    have hpt : ∀ i, |Real.cos (l i + k i) - Real.cos (l i - k i)| ≤
        t * 2 * (1 - Real.cos (l i)) + 2 / t * (1 - Real.cos (k i)) := fun i => by
      have := lbf_abs_cos_add_sub_cos_sub_le (l i) (k i) ht
      have e : 2 * (1 - Real.cos (k i)) / t = 2 / t * (1 - Real.cos (k i)) := by ring
      linarith
    have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / d)
    have e2 : 1 / (d : ℝ) * (t * 2 * ∑ i, (1 - Real.cos (l i)) +
        2 / t * ∑ i, (1 - Real.cos (k i))) =
        t * (2 * (1 / d * ∑ i, (1 - Real.cos (l i)))) +
          2 * (1 / d * ∑ i, (1 - Real.cos (k i))) / t := by ring
    linarith
  have := lbf_sq_le_of_forall (by positivity) (by positivity) hf
  nlinarith

/-- Cosine splitting for `D̂`: `1 - D̂(k) ≤ 2(1 - D̂(l + k)) + 2(1 - D̂(l))` and the same with
`l - k`. -/
theorem lbf_one_sub_Dhat_split (hd : 0 < d) (k l : Fin d → ℝ) :
    1 - htc_Dhat k ≤ 2 * (1 - htc_Dhat (l + k)) + 2 * (1 - htc_Dhat l) ∧
      1 - htc_Dhat k ≤ 2 * (1 - htc_Dhat (l - k)) + 2 * (1 - htc_Dhat l) := by
  simp only [lbf_one_sub_Dhat hd]
  have hd0 : (0 : ℝ) ≤ 1 / d := by positivity
  constructor
  · have h : ∀ i, 1 - Real.cos (k i) ≤
        2 * (1 - Real.cos ((l + k) i)) + 2 * (1 - Real.cos (l i)) :=
      fun i => by
        have := lbf_one_sub_cos_add_le (l i + k i) (-l i)
        rw [Real.cos_neg, show l i + k i + -l i = k i by ring] at this
        simpa [Pi.add_apply] using this
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs hd0]
  · have h : ∀ i, 1 - Real.cos (k i) ≤
        2 * (1 - Real.cos ((l - k) i)) + 2 * (1 - Real.cos (l i)) :=
      fun i => by
        have := lbf_one_sub_cos_add_le (-(l i - k i)) (l i)
        rw [Real.cos_neg, show -(l i - k i) + l i = k i by ring] at this
        simp only [Pi.sub_apply]; linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs hd0]

end SRW

/-! ## D. The `Π̂` inputs -/

section Pi

variable {d : ℕ} {p K A : ℝ}

theorem lbf_dot_add (a b : Fin d → ℝ) (x : Site d) :
    htc_dot (a + b) x = htc_dot a x + htc_dot b x := by
  simp [htc_dot, add_mul, Finset.sum_add_distrib]

theorem lbf_dot_sub (a b : Fin d → ℝ) (x : Site d) :
    htc_dot (a - b) x = htc_dot a x - htc_dot b x := by
  simp [htc_dot, sub_mul, Finset.sum_sub_distrib]

theorem lbf_norm_neg_one_pow_mul (N : ℕ) (y : ℝ) : ‖(-1 : ℝ) ^ N * y‖ = |y| := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]

/-- `|Π̂^{(N)}_p(k)| ≤ 2 A β (1/2)^N`. -/
theorem lbf_abs_PiHatN_geom (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (N : ℕ) (k : Fin d → ℝ) :
    ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤ 2 * (A * lbc_beta d) * (1 / 2) ^ N := by
  rw [lbf_norm_neg_one_pow_mul]
  exact ((lbc_PiHatN_bounds hD hp0 hp h1 h2 h3 N).2.2.1 k).trans (lbc_pow_max_le hx0 hx N)

theorem lbf_summable_PiHatN (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
  Summable.of_norm_bounded (lbc_summable_geom _)
    (lbf_abs_PiHatN_geom hD hp0 hp h1 h2 h3 hx0 hx · k)

/-- **The second difference of `Π̂`**: `|Δ_k Π̂_p(l)| ≤ 32 A β (1 - D̂(k))`. -/
theorem lbf_abs_lap_PiHat_le (hd : 0 < d) (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k l : Fin d → ℝ) :
    |lsb_lap (lbc_PiHat d p) k l| ≤ 2 * (16 * (A * lbc_beta d)) * (1 - htc_Dhat k) := by
  set x := A * lbc_beta d
  have hs := lbf_summable_PiHatN hD hp0 hp h1 h2 h3 hx0 hx
  have e : lsb_lap (lbc_PiHat d p) k l =
      ∑' N : ℕ, (-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l := by
    unfold lsb_lap lbc_PiHat
    rw [← (hs (l + k)).tsum_add (hs (l - k)), ← (hs l).tsum_mul_left,
      ← ((hs (l + k)).add (hs (l - k))).tsum_sub ((hs l).mul_left 2)]
    exact tsum_congr fun N => by ring
  have hD0 : 0 ≤ 1 - htc_Dhat k := sub_nonneg.mpr (htc_Dhat_le_one hd k)
  have hb : ∀ N : ℕ, ‖(-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l‖ ≤
      16 * x * (1 - htc_Dhat k) * (1 / 2) ^ N := fun N => by
    rw [lbf_norm_neg_one_pow_mul]
    have h := lbc_abs_lap_PiHatN_le hD hp0 hp h1 h2 h3 N k l
    have h8 := mul_le_mul_of_nonneg_right (lbc_pow_max_pred_le hx0 hx N) hD0
    nlinarith
  have hsb : Summable fun N : ℕ => (-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l :=
    Summable.of_norm_bounded (lbc_summable_geom _) hb
  rw [e, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsb.norm).trans ?_
  refine (hsb.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- **The odd part of `Π̂^{(N)}`**, `x`-space bound: for every `t > 0`,
`|Π̂^{(N)}(l + k) - Π̂^{(N)}(l - k)| ≤ 2t w (1 - D̂(l)) + 2 w (1 - D̂(k))/t`,
`w = (A β)^{max(N-1,1)}`. -/
theorem lbf_abs_odd_PiHatN_le (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K) (N : ℕ)
    (k l : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    |lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k)| ≤
      2 * t * ((A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat l)) +
        2 * ((A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k)) / t := by
  obtain ⟨hS, hW⟩ := hD p hp0 hp h1 h2 h3 N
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
      ∑' x, (1 - Real.cos (htc_dot c x)) * |f x| ≤ w * (1 - htc_Dhat c) :=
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
  have e3 : 2 / t * (w * (1 - htc_Dhat k)) = 2 * (w * (1 - htc_Dhat k)) / t := by ring
  linarith

/-- **The odd part of `Π̂`**:
`(Π̂(l + k) - Π̂(l - k))² ≤ 16 (16 A β)² (1 - D̂(k))(1 - D̂(l))`. -/
theorem lbf_sq_odd_PiHat_le (hd : 0 < d) (hD : lbc_DiagramBounds d K A) (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k l : Fin d → ℝ) :
    (lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k)) ^ 2 ≤
      16 * (16 * (A * lbc_beta d)) ^ 2 * (1 - htc_Dhat k) * (1 - htc_Dhat l) := by
  set x := A * lbc_beta d
  have hu : 0 ≤ 1 - htc_Dhat k := sub_nonneg.mpr (htc_Dhat_le_one hd k)
  have hv : 0 ≤ 1 - htc_Dhat l := sub_nonneg.mpr (htc_Dhat_le_one hd l)
  have hs := lbf_summable_PiHatN hD hp0 hp h1 h2 h3 hx0 hx
  have e : lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k) =
      ∑' N : ℕ, (-1 : ℝ) ^ N * (lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k)) := by
    unfold lbc_PiHat
    rw [← (hs (l + k)).tsum_sub (hs (l - k))]
    exact tsum_congr fun N => by ring
  have hf : ∀ t : ℝ, 0 < t → |lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k)| ≤
      t * (32 * x * (1 - htc_Dhat l)) + 32 * x * (1 - htc_Dhat k) / t := by
    intro t ht
    set c := 2 * t * (1 - htc_Dhat l) + 2 * (1 - htc_Dhat k) / t with hc
    have hc0 : 0 ≤ c := by positivity
    have hb : ∀ N : ℕ,
        ‖(-1 : ℝ) ^ N * (lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k))‖ ≤
        8 * x * c * (1 / 2) ^ N := fun N => by
      rw [lbf_norm_neg_one_pow_mul]
      have h := lbf_abs_odd_PiHatN_le hD hp0 hp h1 h2 h3 N k l ht
      have h8 := lbc_pow_max_pred_le hx0 hx N
      have e2 : 2 * t * (x ^ max (N - 1) 1 * (1 - htc_Dhat l)) +
          2 * (x ^ max (N - 1) 1 * (1 - htc_Dhat k)) / t = x ^ max (N - 1) 1 * c := by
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

end Pi

/-! ## E. The `f₃` improvement -/

section Improvement

variable {d : ℕ} {K A : ℝ}

/-- **`|Δ_k τ̂_p(l)| ≤ 500 U_{μ_p}(k, l)`** under the box limit and the diagram bounds, once
`A β_d ≤ 1/64`. No use is made of `f₃ ≤ K` beyond what the diagram bounds consume. -/
theorem lbf_abs_lap_tauHat_le (hd : 0 < d) (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) (hD : lbc_DiagramBounds d K A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (k l : Fin d → ℝ) :
    |lsb_lap (fun l => (htc_tauHat d p l).re) k l| ≤ 500 * lsb_U (lsb_mu d p) k l := by
  have hx0 : 0 ≤ A * lbc_beta d := mul_nonneg hA (lbc_beta_nonneg hd)
  have hx2 : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  have hid := (hL p hp0 hp).2 (fun N => (lbc_PiHatN_bounds hD hp0 hp h1 h2 h3 N).1)
    (lbc_summable_PiN hD hp0 hp h1 h2 h3 hx0 hx2)
  obtain ⟨hμ0, hμ1⟩ := lsb_mu_facts hd hp0 hp
  have hχ := tri_chi_pos hd hp0 hp
  have hμlt : lsb_mu d p < 1 := by
    have : 0 < 1 / tri_chi d p := by positivity
    linarith
  have hm0 : 0 ≤ 2 * (d : ℝ) * p := by positivity
  have hm : 2 * (d : ℝ) * p ≤ 2 := h1
  have hP := lbc_abs_PiHat_le hD hp0 hp h1 h2 h3 hx0 hx2
  have hPd := lbc_abs_PiHat_sub_le hd hD hp0 hp h1 h2 h3 hx0 hx2
  have h0 : 1 - 2 * (d : ℝ) * p * (1 + lbc_PiHat d p 0) =
      (1 + lbc_PiHat d p 0) * (1 - lsb_mu d p) := by
    have := hid 0
    rw [htc_tauHat_zero_re, htc_Dhat_zero hd, mul_one] at this
    rw [hμ1]
    field_simp
    linear_combination this
  obtain ⟨hup, hum⟩ := lbf_one_sub_Dhat_split hd k l
  have hDl := lbf_abs_lap_Dhat_le hd k l
  have hPl := lbf_abs_lap_PiHat_le hd hD hp0 hp h1 h2 h3 hx0 hx2 k l
  unfold lsb_lap at hDl hPl ⊢
  unfold lsb_U lsb_Chat
  exact lbf_core hx0 hsmall hm0 hm hμ0 hμlt (lsb_abs_Dhat_le hd k) (lsb_abs_Dhat_le hd l)
    (lsb_abs_Dhat_le hd (l + k)) (lsb_abs_Dhat_le hd (l - k)) (hP 0) (hP l) (hP (l + k))
    (hP (l - k)) (hPd l) (hPd (l + k)) (hPd (l - k)) h0 (hid l) (hid (l + k)) (hid (l - k))
    hDl (lbf_sq_odd_Dhat_le hd k l) hPl (lbf_sq_odd_PiHat_le hd hD hp0 hp h1 h2 h3 hx0 hx2 k l)
    hup hum

/-- **`f₃(p) ≤ 500`** under the box limit and the diagram bounds, once `A β_d ≤ 1/64`. -/
theorem lbf_f3_le (hd : 0 < d) (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) (hD : lbc_DiagramBounds d K A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8) (h3 : lsb_f3 d p ≤ K) :
    lsb_f3 d p ≤ 500 := by
  have hχ := tri_chi_pos hd hp0 hp
  refine ciSup_le fun kl => ?_
  have hU := lsb_U_ge hd hp0 hp (c := 1 / tri_chi d p) (by positivity) le_rfl kl.1 kl.2
  have hU0 : 0 < lsb_U (lsb_mu d p) kl.1 kl.2 := lt_of_lt_of_le (by positivity) hU
  unfold lsb_g3
  rw [div_le_iff₀ hU0]
  exact lbf_abs_lap_tauHat_le hd hA hsmall hL hD hp0 hp h1 h2 h3 kl.1 kl.2

/-- **P37-E1: `lbc_F3Improvement` discharged.** For `K ≥ 1000`, `A ≥ 0` and
`A β_d ≤ 1/64`, the box limit and the diagram bounds give the `f₃` improvement
`f₃ ≤ K/2`. -/
theorem lbf_F3Improvement (hd : 0 < d) (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hK : 1000 ≤ K) (hL : lbc_BoxLimit d) (hD : lbc_DiagramBounds d K A) :
    lbc_F3Improvement d K := fun _ hp0 hp h1 h2 h3 =>
  (lbf_f3_le hd hA hsmall hL hD hp0 hp h1 h2 h3).trans (by linarith)

/-- **The P37 target from two named `Prop`s.** If, for one `K ≥ 1000` and one `A ≥ 0`,
`lbc_BoxLimit d` and `lbc_DiagramBounds d K A` hold for all `d ≥ d₀`, then
`∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d`. -/
theorem lbf_triangleCondition (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lbc_DiagramBounds d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  set C := lsb_C 1 2 + lsb_C 1 3
  refine lbc_triangleCondition (lt_of_lt_of_le (by norm_num) hK) hA
    (d₀ := max d₀ (max 24 ⌈64 * A * C⌉₊)) fun d hd => ?_
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have h24 : 24 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hceil : ⌈64 * A * C⌉₊ ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAC : 64 * A * C ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  obtain ⟨hL, hD⟩ := h d hd₀
  refine ⟨hL, hD, lbf_F3Improvement (by omega) hA ?_ hK hL hD⟩
  have hb := lbc_beta_le h24
  calc A * lbc_beta d ≤ A * (C / d) := mul_le_mul_of_nonneg_left hb hA
    _ = A * C / d := by ring
    _ ≤ 1 / 64 := by rw [div_le_iff₀ hdpos]; linarith

end Improvement

end StatMech.Percolation
