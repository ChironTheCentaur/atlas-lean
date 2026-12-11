/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

@[expose] public section

/-!
# Smyth's coefficient argument

This file proves the analytic - free core of Smyth's 1971 theorem on nonreciprocal polynomials.
Let `f`, `g` be analytic on the closed unit disc with `|f| = |g| = 1` on the unit circle,
with `f(0) = g(0) = t > 0`, and with `f / g = 1 + a_1 z + a_2 z ^ 2 + ⋯` a nonconstant power
series with integer coefficients. Writing `c n`, `d n` for the Taylor coefficients of `f`, `g`,
the only analytic input used is Bessel's inequality for `f p ± g q` with polynomial `p`, `q`
(`SmythCore.Data.bessel`). From these data `SmythCore.Data.main` derives `t ^ 2 + t ^ 3 ≤ 1`,
that is `t ≤ θ₀⁻¹` where `θ₀ = 1.3247…` is the real root of `X ^ 3 - X - 1`.

The argument follows Smyth (1971), in the form written out by Bazylewicz (Acta Arith. 30
(1976), 43–61, Lemma 1 and the proof of Theorem 1 for `K = ℚ`): with `k` the first index with
`a_k ≠ 0`, either `|a_k| ≥ 2`, or the next nonzero coefficient `a_l` has `l < 2k` (handled by a
two - multiplier Parseval inequality and two discriminant eliminations), or `l ≥ 2k` (handled by
Schur's second - coefficient inequality applied to both `f` and `g`).
-/

namespace MathlibExt.NumberTheory.LehmerConstant

namespace SmythCore

open Finset


-- t > 0.75485 from t ^ 2+t ^ 3>1
lemma t_gt (t : ℝ) (ht : 0 < t) (h : 1 < t ^ 2 + t ^ 3) : 15097 / 20000 < t := by
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul hc hc ht.le (by norm_num), pow_le_pow_left₀ ht.le hc 3]

lemma caseB_left (t X : ℝ) (ht : 0 < t) (ht1 : t < 1) (h : 1 < t ^ 2 + t ^ 3)
    (hX : t - (1 - t ^ 2) ≤ X) (hXu : X ≤ 1 - t ^ 2) (_hs : 2 * X ≤ t)
    (hineq : X * (1 - t ^ 2) ≤ 2 * (1 - t ^ 2) ^ 2 - X ^ 2 - (t - X) ^ 2 + t ^ 2 * (t - 2 * X)) :
    False := by
  nlinarith [mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 hXu), t_gt t ht h, mul_pos ht ht]

lemma caseB_right (t X : ℝ) (ht : 0 < t) (ht1 : t < 1) (h : 1 < t ^ 2 + t ^ 3)
    (hX : t - (1 - t ^ 2) ≤ X) (hXu : X ≤ 1 - t ^ 2) (_hs : t ≤ 2 * X)
    (hineq : X * (1 - t ^ 2) ≤ 2 * (1 - t ^ 2) ^ 2 - X ^ 2 - (t - X) ^ 2 + t ^ 2 * (2 * X - t)) :
    False := by
  nlinarith [mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 hXu), t_gt t ht h, mul_pos ht ht]

lemma caseA_final (t Y A : ℝ) (ht : 0 < t) (ht1 : t < 1) (h : 1 < t ^ 2 + t ^ 3)
    (hA : 1 ≤ A ^ 2) (hpole : 2 * t ^ 2 + t - 2 ≤ 0)
    (H : ∀ β Γ : ℝ, t ^ 2 + (Y + Γ * t) ^ 2 + t ^ 2 / 4 + (A * t / 2 - Y / 2 + Γ * t / 2 + β
        * t) ^ 2
      ≤ 2 + β ^ 2 + Γ ^ 2) :
    False := by
  have tg := t_gt t ht h
  set u := 1 - t ^ 2 with hu
  have hu0 : 0 < u := by nlinarith
  -- eliminate β
  have h1 : ∀ Γ : ℝ,
      (A * t / 2 - Y / 2 + Γ * t / 2) ^ 2 + u * (5 * t ^ 2 / 4 + (Y + Γ * t) ^ 2 - Γ ^ 2
          - 2) ≤ 0 := by
    intro Γ
    have hd := discrim_le_zero_of_nonpos (a := t ^ 2 - 1) (b := 2 * t * (A * t / 2 - Y / 2 + Γ
        * t / 2))
      (c := (A * t / 2 - Y / 2 + Γ * t / 2) ^ 2 + 5 * t ^ 2 / 4 + (Y + Γ * t) ^ 2 - Γ ^ 2 - 2)
      (fun β => by nlinarith [H β Γ])
    unfold discrim at hd
    nlinarith
  -- quadratic in Γ
  set a := -(2 * t ^ 2 - t - 2) * (2 * t ^ 2 + t - 2) / 4 with ha
  set bb := -t * (-A * t + 4 * Y * t ^ 2 - 3 * Y) / 2 with hbb
  set c := -(-A ^ 2 * t ^ 2 + 2 * A * Y * t + 4 * Y ^ 2 * t ^ 2 - 5 * Y ^ 2 + 5 * t ^ 4 - 13
      * t ^ 2 + 8) / 4 with hc
  have h2 : ∀ Γ : ℝ, a * (Γ * Γ) + bb * Γ + c ≤ 0 := by
    intro Γ
    have := h1 Γ
    have e : (A * t / 2 - Y / 2 + Γ * t / 2) ^ 2 + u * (5 * t ^ 2 / 4 + (Y + Γ * t) ^ 2 - Γ ^ 2 - 2)
        = a * (Γ * Γ) + bb * Γ + c := by
      simp only [hu, ha, hbb, hc]; ring
    linarith
  have h93 : 40 * t ^ 4 - 93 * t ^ 2 + 40 < 0 := by nlinarith
  rcases hpole.lt_or_eq with hlt | heq
  · have hd := discrim_le_zero_of_nonpos h2
    unfold discrim at hd
    set W := -4 * A ^ 2 * t ^ 4 + 4 * A ^ 2 * t ^ 2 + 16 * A * Y * t ^ 3 - 8 * A * Y * t - 32
        * Y ^ 2 * t ^ 2 + 20 * Y ^ 2
      + 20 * t ^ 6 - 77 * t ^ 4 + 92 * t ^ 2 - 32 with hW
    have eD : bb ^ 2 - 4 * a * c = u * W / 4 := by simp only [hu, ha, hbb, hc, hW]; ring
    have hWn : W ≤ 0 := by
      by_contra hw; push Not at hw
      have : 0 < u * W / 4 := by positivity
      linarith
    have hneg : 40 * t ^ 4 - 89 * t ^ 2 - 4 * A ^ 2 * t ^ 2 + 40 < 0 := by nlinarith
    have hR :
        0 < -16 * (2 * t ^ 2 - t - 2) * (2 * t ^ 2 + t - 2) * (40 * t ^ 4 - 89 * t ^ 2 - 4
            * A ^ 2 * t ^ 2 + 40) := by
      have p1 : 0 < -(2 * t ^ 2 - t - 2) := by nlinarith
      have p2 : 0 < -(2 * t ^ 2 + t - 2) := by linarith
      have p3 : 0 < -(40 * t ^ 4 - 89 * t ^ 2 - 4 * A ^ 2 * t ^ 2 + 40) := by linarith
      have := mul_pos (mul_pos p1 p2) p3
      nlinarith
    have aW : 0 < 20 - 32 * t ^ 2 := by nlinarith
    have key : 4 * (20 - 32 * t ^ 2) * W = (2 * (20 - 32 * t ^ 2) * Y + (16 * A * t ^ 3 - 8 * A
        * t)) ^ 2
        + (-16 * (2 * t ^ 2 - t - 2) * (2 * t ^ 2 + t - 2) * (40 * t ^ 4 - 89 * t ^ 2 - 4
            * A ^ 2 * t ^ 2 + 40)) := by
      simp only [hW]; ring
    nlinarith [sq_nonneg (2 * (20 - 32 * t ^ 2) * Y + (16 * A * t ^ 3 - 8 * A * t))]
  · have ha0 : a = 0 := by simp only [ha]; rw [heq]; ring
    have hbb0 : bb = 0 := by
      by_contra hb
      have h3 := h2 ((1 - c) / bb)
      rw [ha0, mul_div_cancel₀ _ hb] at h3
      linarith
    have hc0 : c ≤ 0 := by simpa [ha0, hbb0] using h2 0
    simp only [hbb, hc] at hbb0 hc0
    have h4 : -A * t + 4 * Y * t ^ 2 - 3 * Y = 0 := by
      have h5 : t * (-A * t + 4 * Y * t ^ 2 - 3 * Y) = 0 := by linarith
      exact (mul_eq_zero.mp h5).resolve_left ht.ne'
    have hY : Y * (1 - 2 * t) = A * t := by linear_combination h4 - 2 * Y * heq
    have key :
        (-A ^ 2 * t ^ 2 + 2 * A * Y * t + 4 * Y ^ 2 * t ^ 2 - 5 * Y ^ 2 + 5 * t ^ 4 - 13
            * t ^ 2 + 8) * (1 - 2 * t) ^ 2
        = (4 * A ^ 2 - 1) * (t - 2) / 2 := by
      linear_combination (2 * A * t * (1 - 2 * t) + (4 * t ^ 2 - 5) * (Y * (1 - 2 * t) + A
          * t)) * hY
        + (-2 * A ^ 2 + 10 * t ^ 4 - 15 * t ^ 3 - 6 * t ^ 2 + 14 * t - 7 / 2) * heq
    have hP : 0 ≤ -A ^ 2 * t ^ 2 + 2 * A * Y * t + 4 * Y ^ 2 * t ^ 2 - 5 * Y ^ 2 + 5 * t ^ 4
        - 13 * t ^ 2 + 8 := by
      linarith
    nlinarith [mul_nonneg hP (sq_nonneg (1 - 2 * t))]


/-- Cauchy product of a coefficient sequence `c` with a multiplier `p`. -/
noncomputable def conv (c p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), p m * c (n - m)

/-- The multiplier with weights `w` on the finite set `T` and zero elsewhere. -/
noncomputable def mult (T : Finset ℕ) (w : ℕ → ℝ) : ℕ → ℝ := fun m => if m ∈ T then w m else 0

lemma conv_mult (c : ℕ → ℝ) (T : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    conv c (mult T w) n = ∑ m ∈ T, if m ≤ n then w m * c (n - m) else 0 := by
  unfold conv mult
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp [Nat.lt_succ_iff, and_comm]

lemma conv_empty (c : ℕ → ℝ) (w : ℕ → ℝ) (n : ℕ) : conv c (mult ∅ w) n = 0 := by
  simp [conv_mult]

/-- The data extracted from a nonreciprocal polynomial: Taylor coefficients `c`, `d` of the two
inner functions `f`, `g`, the integer coefficients `a` of `f / g`, the common value
`t = f(0) = g(0)`,
and Bessel's inequality for `f p ± g q`. -/
structure Data (c d : ℕ → ℝ) (a : ℕ → ℤ) (t : ℝ) : Prop where
  t_pos : 0 < t
  c_zero : c 0 = t
  d_zero : d 0 = t
  rel : ∀ n, c n = ∑ m ∈ range (n + 1), (a m : ℝ) * d (n - m)
  bessel : ∀ (T₁ T₂ : Finset ℕ) (w₁ w₂ : ℕ → ℝ) (S S' : Finset ℕ),
    ∑ n ∈ S, (conv c (mult T₁ w₁) n + conv d (mult T₂ w₂) n) ^ 2
      + ∑ n ∈ S', (conv c (mult T₁ w₁) n - conv d (mult T₂ w₂) n) ^ 2
      ≤ 2 * (∑ m ∈ T₁, w₁ m ^ 2 + ∑ m ∈ T₂, w₂ m ^ 2)
  nonconst : ∃ n, 0 < n ∧ a n ≠ 0

namespace Data

variable {c d : ℕ → ℝ} {a : ℕ → ℤ} {t : ℝ}

lemma single_c (D : Data c d a t) (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :
    ∑ n ∈ S, conv c (mult T w) n ^ 2 ≤ ∑ m ∈ T, w m ^ 2 := by
  have := D.bessel T ∅ w w S S
  simp only [conv_empty, add_zero, sub_zero, Finset.sum_empty] at this
  linarith

lemma single_d (D : Data c d a t) (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :
    ∑ n ∈ S, conv d (mult T w) n ^ 2 ≤ ∑ m ∈ T, w m ^ 2 := by
  have := D.bessel ∅ T w w S S
  simp only [conv_empty, zero_add, zero_sub, neg_sq, Finset.sum_empty] at this
  linarith

lemma rel_sum (D : Data c d a t) (n : ℕ) (T : Finset ℕ) (hT : T ⊆ range (n + 1))
    (hz : ∀ m ∈ range (n + 1), m ∉ T → a m = 0) :
    c n = ∑ m ∈ T, (a m : ℝ) * d (n - m) := by
  rw [D.rel n]
  symm
  apply Finset.sum_subset hT
  intro m hm hmT
  simp [hz m hm hmT]

end Data

/-- First coefficient bound (Smyth's Lemma 1 (4)). -/
lemma first_coeff (e : ℕ → ℝ) (t : ℝ) (he0 : e 0 = t)
    (hS : ∀ (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ),
      ∑ n ∈ S, conv e (mult T w) n ^ 2 ≤ ∑ m ∈ T, w m ^ 2)
    (i : ℕ) (hi : 0 < i) : t ^ 2 ≤ 1 ∧ |e i| ≤ 1 - t ^ 2 := by
  have hi0 : i ≠ 0 := hi.ne'
  have H : ∀ β : ℝ, (β * t) ^ 2 + (β * e i + t) ^ 2 ≤ β ^ 2 + 1 := by
    intro β
    have := hS {0, i} (fun m => if m = 0 then β else 1) {0, i}
    have hni : ¬ i ≤ 0 := by omega
    simp only [conv_mult, Finset.sum_pair (Ne.symm hi0), ite_eq_left le_rfl, ite_eq_right hni,
      ite_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.sub_self, ite_eq_right hi0, ite_true, he0,
      add_zero] at this
    nlinarith [this]
  have ht1 : t ^ 2 ≤ 1 := by nlinarith [H 0]
  refine ⟨ht1, ?_⟩
  have hd := discrim_le_zero_of_nonpos (a := t ^ 2 + e i ^ 2 - 1) (b := 2 * t * e i)
    (c := t ^ 2 - 1) (fun β => by nlinarith [H β])
  unfold discrim at hd
  apply abs_le_of_sq_le_sq _ (by linarith)
  nlinarith [hd]

/-- Second coefficient bound (Smyth's Lemma 1 (5)), squared form. -/
lemma second_coeff (e : ℕ → ℝ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (he0 : e 0 = t)
    (hS : ∀ (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ),
      ∑ n ∈ S, conv e (mult T w) n ^ 2 ≤ ∑ m ∈ T, w m ^ 2)
    (i : ℕ) (hi : 0 < i) :
    (e (2 * i) * (1 - t ^ 2) + t * e i ^ 2) ^ 2 ≤ ((1 - t ^ 2) ^ 2 - e i ^ 2) ^ 2 := by
  have hx := (first_coeff e t he0 hS i hi).2
  set x := e i with hxdef
  set z := e (2 * i) with hzdef
  set u := 1 - t ^ 2 with hu
  have hu0 : 0 < u := by nlinarith
  have hu1 : u < 1 := by nlinarith
  have hx2 : x ^ 2 ≤ u ^ 2 := by
    have := abs_le.mp hx
    nlinarith [this.1, this.2]
  have H : ∀ b0 b1 : ℝ, (b0 * t) ^ 2 + (b1 * t + b0 * x) ^ 2 + (t + b1 * x + b0 * z) ^ 2
      ≤ 1 + b0 ^ 2 + b1 ^ 2 := by
    intro b0 b1
    have := hS {0, i, 2 * i} (fun m => if m = 0 then b0 else if m = i then b1 else 1)
      {0, i, 2 * i}
    have h1 : (0 : ℕ) ∉ ({i, 2 * i} : Finset ℕ) := by simp; omega
    have h2 : i ∉ ({2 * i} : Finset ℕ) := by simp; omega
    have a1 : ¬ i ≤ 0 := by omega
    have a2 : ¬ 2 * i ≤ 0 := by omega
    have a3 : ¬ 2 * i ≤ i := by omega
    have a4 : i ≤ 2 * i := by omega
    have a5 : 2 * i - i = i := by omega
    have a6 : 2 * i ≠ 0 := by omega
    have a7 : 2 * i ≠ i := by omega
    have a8 : i ≠ 0 := by omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at this
    simp only [conv_mult, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      ite_eq_left le_rfl, ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_left a4,
      ite_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.sub_self, a5, ite_eq_right a6,
      ite_eq_right a7, ite_eq_right a8, ite_true, he0,
      add_zero] at this
    nlinarith [this]
  set K := t ^ 4 + t ^ 2 * x ^ 2 + t ^ 2 * z ^ 2 - 2 * t ^ 2 - 2 * t * x ^ 2 * z + x ^ 4 - 2
      * x ^ 2 - z ^ 2 + 1
    with hK
  have step1 : ∀ b0 : ℝ, 0 ≤ (4 * K) * (b0 * b0) + (-8 * t * (z * u + t * x ^ 2)) * b0
      + 4 * (u ^ 2 - x ^ 2) := by
    intro b0
    have hd := discrim_le_zero_of_nonpos (a := t ^ 2 + x ^ 2 - 1)
      (b := 2 * b0 * t * x + 2 * x * (t + b0 * z))
      (c := b0 ^ 2 * t ^ 2 + b0 ^ 2 * x ^ 2 + (t + b0 * z) ^ 2 - 1 - b0 ^ 2)
      (fun b1 => by nlinarith [H b0 b1])
    unfold discrim at hd
    have e : (4 * K) * (b0 * b0) + (-8 * t * (z * u + t * x ^ 2)) * b0 + 4 * (u ^ 2 - x ^ 2)
        = 4 * (t ^ 2 + x ^ 2 - 1)
          * (b0 ^ 2 * t ^ 2 + b0 ^ 2 * x ^ 2 + (t + b0 * z) ^ 2 - 1 - b0 ^ 2)
          - (2 * b0 * t * x + 2 * x * (t + b0 * z)) ^ 2 := by
      simp only [hK, hu]; ring
    linarith
  have hd2 := discrim_le_zero step1
  unfold discrim at hd2
  have key : u * (K * (u ^ 2 - x ^ 2) - t ^ 2 * (z * u + t * x ^ 2) ^ 2)
      = ((u ^ 2 - x ^ 2) ^ 2 - (z * u + t * x ^ 2) ^ 2) * (u - x ^ 2) := by
    simp only [hK, hu]; ring
  have hpos : 0 < u - x ^ 2 := by nlinarith
  have h3 : 0 ≤ K * (u ^ 2 - x ^ 2) - t ^ 2 * (z * u + t * x ^ 2) ^ 2 := by nlinarith
  have h4 : 0 ≤ ((u ^ 2 - x ^ 2) ^ 2 - (z * u + t * x ^ 2) ^ 2) * (u - x ^ 2) := by
    rw [← key]; positivity
  have h5 := nonneg_of_mul_nonneg_left h4 hpos
  nlinarith [h5]

lemma caseB_final (t X : ℝ) (ht : 0 < t) (ht1 : t < 1) (h : 1 < t ^ 2 + t ^ 3)
    (hX : t - (1 - t ^ 2) ≤ X) (hXu : X ≤ 1 - t ^ 2)
    (hineq : X * (1 - t ^ 2) ≤ 2 * (1 - t ^ 2) ^ 2 - X ^ 2 - (t - X) ^ 2 + t ^ 2 * |2 * X - t|) :
    False := by
  rcases le_total (2 * X) t with hs | hs
  · rw [abs_of_nonpos (by linarith)] at hineq
    exact caseB_left t X ht ht1 h hX hXu hs (by linarith)
  · rw [abs_of_nonneg (by linarith)] at hineq
    exact caseB_right t X ht ht1 h hX hXu hs hineq

lemma caseB_all (t x w zc zd ε A₂ : ℝ) (ht : 0 < t) (ht1 : t < 1) (h : 1 < t ^ 2 + t ^ 3)
    (hε : ε = 1 ∨ ε = -1) (hA : A₂ = 0 ∨ 1 ≤ |A₂|)
    (hx : |x| ≤ 1 - t ^ 2) (hw : |w| ≤ 1 - t ^ 2) (hxw : x = w + ε * t)
    (hz : zc = zd + ε * w + A₂ * t)
    (Lc : (zc * (1 - t ^ 2) + t * x ^ 2) ^ 2 ≤ ((1 - t ^ 2) ^ 2 - x ^ 2) ^ 2)
    (Ld : (zd * (1 - t ^ 2) + t * w ^ 2) ^ 2 ≤ ((1 - t ^ 2) ^ 2 - w ^ 2) ^ 2) : False := by
  set u := 1 - t ^ 2 with hu
  have hu0 : 0 < u := by nlinarith
  have htt : t ^ 3 < t := by nlinarith
  -- the two first coefficients have opposite signs
  have hprod : x * w ≤ 0 := by
    by_contra hp
    push Not at hp
    have htu : t < u := by
      rcases hε with rfl | rfl <;> rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hp)
        with hx0 | hx0
      · have hw0 : w < 0 := by nlinarith
        have := abs_le.mp hw; linarith
      · have hw0 : 0 < w := by nlinarith
        have := abs_le.mp hx; linarith
      · have hw0 : w < 0 := by nlinarith
        have := abs_le.mp hx; linarith
      · have hw0 : 0 < w := by nlinarith
        have := abs_le.mp hw; linarith
    nlinarith
  have hsum : |x| + |w| = t := by
    rcases hε with rfl | rfl
    · have hw0 : w ≤ 0 := by nlinarith
      have hx0 : 0 ≤ x := by nlinarith
      rw [abs_of_nonneg hx0, abs_of_nonpos hw0]; linarith
    · have hw0 : 0 ≤ w := by nlinarith
      have hx0 : x ≤ 0 := by nlinarith
      rw [abs_of_nonpos hx0, abs_of_nonneg hw0]; linarith
  have hx2 : x ^ 2 ≤ u ^ 2 := by have := abs_le.mp hx; nlinarith
  have hw2 : w ^ 2 ≤ u ^ 2 := by have := abs_le.mp hw; nlinarith
  have hLc := abs_le_of_sq_le_sq Lc (by linarith)
  have hLd := abs_le_of_sq_le_sq Ld (by linarith)
  have hZ : |(ε * w + A₂ * t) * u + t * (x ^ 2 - w ^ 2)| ≤ 2 * u ^ 2 - x ^ 2 - w ^ 2 := by
    have e : (ε * w + A₂ * t) * u + t * (x ^ 2 - w ^ 2)
        = (zc * u + t * x ^ 2) - (zd * u + t * w ^ 2) := by rw [hz]; ring
    rw [e]
    calc |(zc * u + t * x ^ 2) - (zd * u + t * w ^ 2)|
        ≤ |zc * u + t * x ^ 2| + |zd * u + t * w ^ 2| := abs_sub _ _
      _ ≤ (u ^ 2 - x ^ 2) + (u ^ 2 - w ^ 2) := add_le_add hLc hLd
      _ = 2 * u ^ 2 - x ^ 2 - w ^ 2 := by ring
  have hZ' : |ε * w + A₂ * t| * u ≤ 2 * u ^ 2 - x ^ 2 - w ^ 2 + t * |x ^ 2 - w ^ 2| := by
    have h1 : |ε * w + A₂ * t| * u = |(ε * w + A₂ * t) * u| := by
      rw [abs_mul, abs_of_pos hu0]
    have h2 : |t * (x ^ 2 - w ^ 2)| = t * |x ^ 2 - w ^ 2| := by rw [abs_mul, abs_of_pos ht]
    have h3 := abs_sub_abs_le_abs_sub ((ε * w + A₂ * t) * u) (-(t * (x ^ 2 - w ^ 2)))
    rw [abs_neg, sub_neg_eq_add] at h3
    linarith
  have hεw : |ε * w| = |w| := by
    rcases hε with rfl | rfl <;> simp
  have hxa : x ^ 2 = |x|^2 := (sq_abs x).symm
  have hwa : w ^ 2 = |w|^2 := (sq_abs w).symm
  have hdiff : |x ^ 2 - w ^ 2| = t * |2 * |x| - t| := by
    rw [hxa, hwa]
    have : |x|^2 - |w|^2 = t * (2 * |x| - t) := by
      have : |w| = t - |x| := by linarith
      rw [this]; ring
    rw [this, abs_mul, abs_of_pos ht]
  rcases hA with hA0 | hA1
  · -- X = |w|
    rw [hA0, zero_mul, add_zero, hεw] at hZ'
    have hX := caseB_final t |w| ht ht1 h (by linarith [abs_nonneg x]) hw
    apply hX
    have hxw' : |x| = t - |w| := by linarith
    have e1 : |2 * |x| - t| = |2 * |w| - t| := by
      rw [hxw', show 2 * (t - |w|) - t = -(2 * |w| - t) by ring, abs_neg]
    rw [hdiff, e1, hxa, hwa, hxw'] at hZ'
    linarith [hZ']
  · -- X = |x|
    have hlow : |x| ≤ |ε * w + A₂ * t| := by
      have h1 : t ≤ |A₂ * t| := by
        rw [abs_mul, abs_of_pos ht]
        have := mul_le_mul_of_nonneg_right hA1 ht.le
        linarith
      have h2 := abs_sub_abs_le_abs_sub (A₂ * t) (-(ε * w))
      rw [abs_neg, sub_neg_eq_add, add_comm, hεw] at h2
      linarith
    have hX := caseB_final t |x| ht ht1 h (by linarith [abs_nonneg x]) hx
    apply hX
    have hwx : |w| = t - |x| := by linarith
    rw [hdiff, hxa, hwa, hwx] at hZ'
    have := mul_le_mul_of_nonneg_right hlow hu0.le
    linarith [hZ', this]

namespace Data

variable {c d : ℕ → ℝ} {a : ℕ → ℤ} {t : ℝ}

/-- **Smyth's coefficient argument.** The data of a nonreciprocal polynomial forces
`t² + t³ ≤ 1`, i.e. `t ≤ θ₀⁻¹`. -/
theorem main (D : Data c d a t) : t ^ 2 + t ^ 3 ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have ht := D.t_pos
  obtain ⟨hk0, hak⟩ := Nat.find_spec D.nonconst
  set k := Nat.find D.nonconst with hkdef
  have hbelow : ∀ m, 0 < m → m < k → a m = 0 := by
    intro m hm hmk
    by_contra hne
    exact absurd (Nat.find_min' D.nonconst ⟨hm, hne⟩) (not_le.mpr hmk)
  have ha0 : a 0 = 1 := by
    have h := D.rel 0
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, D.c_zero, D.d_zero] at h
    have : ((a 0 : ℤ) : ℝ) = 1 := by
      have h' : (1 - (a 0 : ℝ)) * t = 0 := by linarith
      rcases mul_eq_zero.mp h' with h1 | h1
      · linarith
      · exact absurd h1 ht.ne'
    exact_mod_cast this
  have eq_below : ∀ n, n < k → c n = d n := by
    intro n hn
    rw [D.rel_sum n {0} (by simp) (by
      intro m hm hm0
      simp only [Finset.mem_singleton] at hm0
      simp only [Finset.mem_range] at hm
      exact hbelow m (Nat.pos_of_ne_zero hm0) (by omega))]
    simp [ha0]
  have hck : c k = d k + (a k : ℝ) * t := by
    rw [D.rel_sum k {0, k} (by intro m; simp; omega) (by
      intro m hm hmT
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmT
      simp only [Finset.mem_range] at hm
      exact hbelow m (Nat.pos_of_ne_zero hmT.1) (by omega))]
    rw [Finset.sum_pair hk0.ne]
    simp [ha0, D.d_zero]
  obtain ⟨ht1sq, hx⟩ := first_coeff c t D.c_zero D.single_c k hk0
  obtain ⟨-, hw⟩ := first_coeff d t D.d_zero D.single_d k hk0
  set x := c k with hxdef
  set w := d k with hwdef
  set ak : ℝ := (a k : ℝ) with hakdef
  have hak1 : (1 : ℝ) ≤ ak ^ 2 := by
    have : (1 : ℤ) ≤ a k ^ 2 := by
      rcases lt_or_gt_of_ne hak with h | h <;> nlinarith
    rw [hakdef]; exact_mod_cast this
  have hxw4 : (x - w) ^ 2 ≤ 4 * (1 - t ^ 2) ^ 2 := by
    have h1 := abs_le.mp hx
    have h2 := abs_le.mp hw
    nlinarith
  have hxw : (x - w) ^ 2 = ak ^ 2 * t ^ 2 := by rw [hck]; ring
  have ht1 : t < 1 := by
    have hu : 0 < 1 - t ^ 2 := by
      have := abs_nonneg x
      have hpos : 0 < (x - w) ^ 2 := by rw [hxw]; positivity
      by_contra hu
      push Not at hu
      have h1 := abs_le.mp hx
      have h2 := abs_le.mp hw
      nlinarith
    nlinarith
  have htt : t ^ 3 < t := by nlinarith
  -- |a k| ≥ 2 is impossible
  have hak_unit : a k = 1 ∨ a k = -1 := by
    by_contra hnot
    push Not at hnot
    have h4 : (4 : ℝ) ≤ ak ^ 2 := by
      have : (4 : ℤ) ≤ a k ^ 2 := by
        rcases lt_trichotomy (a k) 0 with h | h | h
        · have : a k ≤ -2 := by omega
          nlinarith
        · exact absurd h hak
        · have : 2 ≤ a k := by omega
          nlinarith
      rw [hakdef]; exact_mod_cast this
    have : t ≤ 1 - t ^ 2 := by
      have hu : 0 ≤ 1 - t ^ 2 := by linarith
      nlinarith
    nlinarith
  have hε : ak = 1 ∨ ak = -1 := by
    rcases hak_unit with h | h
    · left; simp [hakdef, h]
    · right; simp [hakdef, h]
  have hε2 : ak ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hpole : 2 * t ^ 2 + t - 2 ≤ 0 := by
    have : t ^ 2 ≤ 4 * (1 - t ^ 2) ^ 2 := by nlinarith
    have hu : 0 ≤ 1 - t ^ 2 := by nlinarith
    nlinarith
  by_cases hA : ∃ m, k < m ∧ m < 2 * k ∧ a m ≠ 0
  · -- Case A: a second nonzero coefficient before `2k`
    obtain ⟨l, ⟨hkl, hl2k, hal⟩, lmin⟩ : ∃ l, (k < l ∧ l < 2 * k ∧ a l ≠ 0) ∧
        ∀ m, k < m → m < l → a m = 0 := by
      refine ⟨Nat.find hA, Nat.find_spec hA, fun m hkm hml => ?_⟩
      by_contra hne
      have := (Nat.find_spec hA).2.1
      exact absurd (Nat.find_min' hA ⟨hkm, by omega, hne⟩) (not_le.mpr hml)
    obtain ⟨j, rfl⟩ : ∃ j, l = k + j := ⟨l - k, by omega⟩
    have hj0 : 0 < j := by omega
    have hjk : j < k := by omega
    have hy : c j = d j := eq_below j hjk
    have hkj : c (k - j) = d (k - j) := eq_below (k - j) (by omega)
    set A : ℝ := (a (k + j) : ℝ) with hAdef
    have hA1 : (1 : ℝ) ≤ A ^ 2 := by
      have : (1 : ℤ) ≤ a (k + j) ^ 2 := by
        rcases lt_or_gt_of_ne hal with h | h <;> nlinarith
      rw [hAdef]; exact_mod_cast this
    have hcl : c (k + j) = d (k + j) + ak * d j + A * t := by
      rw [D.rel_sum (k + j) {0, k, k + j} (by intro m; simp; omega) (by
        intro m hm hmT
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmT
        simp only [Finset.mem_range] at hm
        rcases lt_or_gt_of_ne hmT.2.1 with h | h
        · exact hbelow m (Nat.pos_of_ne_zero hmT.1) h
        · exact lmin m h (by omega))]
      have n1 : (0 : ℕ) ∉ ({k, k + j} : Finset ℕ) := by simp; omega
      have n2 : k ∉ ({k + j} : Finset ℕ) := by simp; omega
      rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
      simp [ha0, D.d_zero, hakdef, hAdef, show k + j - k = j by omega]
      ring
    set y := c j with hydef
    have H : ∀ β Γ : ℝ, t ^ 2 + (ak * y + Γ * t) ^ 2 + t ^ 2 / 4
        + (A * t / 2 - ak * y / 2 + Γ * t / 2 + β * t) ^ 2 ≤ 2 + β ^ 2 + Γ ^ 2 := by
      intro β Γ
      have hB := D.bessel {0, j, k, k + j} {0, j, k, k + j}
        (fun m => if m = 0 then 1 / 2 else if m = j then ak * Γ / 2 else if m = k then -ak / 2
          else β / 2)
        (fun m => if m = 0 then 1 / 2 else if m = j then ak * Γ / 2 else if m = k then ak / 2
          else -β / 2)
        {0, j} {k, k + j}
      have n1 : (0 : ℕ) ∉ ({j, k, k + j} : Finset ℕ) := by simp; omega
      have n2 : j ∉ ({k, k + j} : Finset ℕ) := by simp; omega
      have n3 : k ∉ ({k + j} : Finset ℕ) := by simp; omega
      have n4 : (0 : ℕ) ∉ ({j} : Finset ℕ) := by simp; omega
      have m1 : ¬ j ≤ 0 := by omega
      have m2 : ¬ k ≤ 0 := by omega
      have m3 : ¬ k + j ≤ 0 := by omega
      have m4 : ¬ k ≤ j := by omega
      have m5 : ¬ k + j ≤ j := by omega
      have m6 : ¬ k + j ≤ k := by omega
      have m7 : j ≤ k := by omega
      have m8 : j ≤ k + j := by omega
      have m9 : k ≤ k + j := by omega
      have s1 : k + j - j = k := by omega
      have s2 : k + j - k = j := by omega
      have q1 : j ≠ 0 := by omega
      have q2 : k ≠ 0 := by omega
      have q3 : k + j ≠ 0 := by omega
      have q4 : k ≠ j := by omega
      have q5 : k + j ≠ j := by omega
      have q6 : k + j ≠ k := by omega
      rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
        Finset.sum_singleton, Finset.sum_insert n1, Finset.sum_insert n2,
        Finset.sum_insert n3, Finset.sum_singleton, Finset.sum_insert n4,
        Finset.sum_singleton, Finset.sum_insert n3, Finset.sum_singleton] at hB
      simp only [conv_mult, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
        Finset.sum_singleton, le_refl, m1, m2, m3, m4, m5, m6, m7, m8, m9, s1, s2,
        q1, q2, q3, q4, q5, q6, Nat.zero_le, Nat.sub_zero, Nat.sub_self, ite_true, ite_false,
        D.c_zero, D.d_zero, add_zero] at hB
      have hck' : c k = d k + ak * t := hck
      have hdj : d j = y := hy.symm
      rw [hkj, hck', hcl, hdj] at hB
      rcases hε with h | h <;> rw [h] at hB ⊢ <;> linarith [hB]
    exact caseA_final t (ak * y) A ht ht1 hcon hA1 hpole H
  · -- Case B: no nonzero coefficient strictly between `k` and `2k`
    push Not at hA
    have hc2k : c (2 * k) = d (2 * k) + ak * w + (a (2 * k) : ℝ) * t := by
      rw [D.rel_sum (2 * k) {0, k, 2 * k} (by intro m; simp; omega) (by
        intro m hm hmT
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmT
        simp only [Finset.mem_range] at hm
        rcases lt_or_gt_of_ne hmT.2.1 with h | h
        · exact hbelow m (Nat.pos_of_ne_zero hmT.1) h
        · exact hA m h (by omega))]
      have n1 : (0 : ℕ) ∉ ({k, 2 * k} : Finset ℕ) := by simp; omega
      have n2 : k ∉ ({2 * k} : Finset ℕ) := by simp; omega
      rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
      simp [ha0, D.d_zero, hakdef, show 2 * k - k = k by omega]
      ring
    have Lc := second_coeff c t ht ht1 D.c_zero D.single_c k hk0
    have Ld := second_coeff d t ht ht1 D.d_zero D.single_d k hk0
    have hA2 : ((a (2 * k) : ℝ)) = 0 ∨ 1 ≤ |((a (2 * k) : ℤ) : ℝ)| := by
      by_cases h0 : a (2 * k) = 0
      · left; simp [h0]
      · right
        have : (1 : ℤ) ≤ |a (2 * k)| := Int.one_le_abs h0
        exact_mod_cast this
    exact caseB_all t x w (c (2 * k)) (d (2 * k)) ak _ ht ht1 hcon hε hA2 hx hw
      (by rw [hck]) hc2k Lc Ld

end Data

end SmythCore

end MathlibExt.NumberTheory.LehmerConstant
