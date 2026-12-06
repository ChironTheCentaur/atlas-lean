/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Analysis.SpecialFunctions.Gamma.IterateRpow
public import MathlibExt.Analysis.SpecialFunctions.Gamma.MulLogUpperBound
public import MathlibExt.Analysis.SpecialFunctions.Gamma.RpowLowerBound
public import MathlibExt.Data.Nat.Factorial.Iterate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential towers versus iterated factorials and Gamma values

Proves the seven remaining theorems from Karol Gryszka, *Exponential versus Factorial Revisited*,
Journal of Integer Sequences 28 (2025), Article 25.2.8:
* `iterate_logb_tetration_strictMono_and_converges` (Lemma 2)
* `exists_tetration_eq_iterate_rpow_eventually` (Theorem 1)
* `exists_tetration_eq_iterate_rpow` (Lemma 3)
* `exists_iterate_factorial_eq_iterate_rpow_ten` (Theorem 5)
* `exists_iterate_factorial_eq_tetration` (Theorem 8)
* `exists_iterate_Gamma_eq_iterate_rpow` (Theorem 10)
* `exists_tetration_eq_iterate_Gamma` (Theorem 12)
-/

namespace MetaMathlibExt

open Real Filter Topology Set

/-! ### Section 1: Power towers and iterated logarithms -/

section PowerTowers

private lemma one_lt_of_exp_inv_e_lt {b : ℝ} (hb : exp (1 / exp 1) < b) : 1 < b := by
  have h0 : (0 : ℝ) < 1 / exp 1 := by positivity
  calc (1 : ℝ) = exp 0 := exp_zero.symm
    _ < exp (1 / exp 1) := exp_lt_exp.2 h0
    _ < b := hb

private lemma inv_e_lt_log_of_exp_inv_e_lt {b : ℝ} (hb : exp (1 / exp 1) < b) :
    1 / exp 1 < log b := by
  calc 1 / exp 1 = log (exp (1 / exp 1)) := (log_exp _).symm
    _ < log b := log_lt_log (exp_pos _) hb

private lemma one_lt_exp_one_mul_log {b : ℝ} (hb : exp (1 / exp 1) < b) :
    1 < exp 1 * log b := by
  have h := inv_e_lt_log_of_exp_inv_e_lt hb
  rw [div_lt_iff₀ (exp_pos 1), mul_comm] at h
  linarith

private lemma exp_one_mul_log_mul_le_rpow {b : ℝ} (hb : 1 < b) (x : ℝ) :
    exp 1 * log b * x ≤ b ^ x := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have h1 : x * log b ≤ exp (x * log b - 1) := by
    linarith [add_one_le_exp (x * log b - 1)]
  rw [exp_sub] at h1
  have h2 : exp 1 * (x * log b) ≤ exp (x * log b) := by
    rwa [le_div_iff₀ (exp_pos 1), mul_comm] at h1
  rw [rpow_def_of_pos hb0, mul_comm (log b) x]
  linarith

private lemma exists_gap_le_rpow_sub_self_nonneg {b : ℝ} (hb : exp (1 / exp 1) < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 ≤ x → x + δ ≤ b ^ x := by
  have hb1 : 1 < b := one_lt_of_exp_inv_e_lt hb
  have hq : 1 < exp 1 * log b := one_lt_exp_one_mul_log hb
  refine ⟨min (1 / 2) ((exp 1 * log b - 1) / 2), by positivity, fun x hx0 => ?_⟩
  by_cases hx : x ≤ 1 / 2
  · have h1 : (1 : ℝ) ≤ b ^ x := one_le_rpow hb1.le hx0
    have hmin : min (1 / 2 : ℝ) ((exp 1 * log b - 1) / 2) ≤ 1 / 2 := min_le_left _ _
    linarith
  · have hlin := exp_one_mul_log_mul_le_rpow hb1 x
    have hmin : min (1 / 2 : ℝ) ((exp 1 * log b - 1) / 2) ≤ (exp 1 * log b - 1) / 2 :=
      min_le_right _ _
    nlinarith

private lemma iter_rpow_strictMono_right {b : ℝ} (hb : 1 < b) (n : ℕ) :
    StrictMono (fun c : ℝ => (fun x : ℝ => b ^ x)^[n] c) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro x y hxy
    simp only [Function.iterate_succ_apply']
    exact rpow_lt_rpow_of_exponent_lt hb (ih hxy)

private lemma iter_rpow_continuous_right {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Continuous (fun c : ℝ => (fun x : ℝ => b ^ x)^[n] c) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      continuous_const.rpow ih (fun _ => Or.inl hb.ne')

private lemma iter_rpow_nonneg {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ (fun x : ℝ => b ^ x)^[n] c := by
  induction n with
  | zero => exact hc
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    exact (rpow_pos_of_pos hb _).le

private lemma iter_rpow_pos_of_pos {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < (fun x : ℝ => b ^ x)^[n] c := by
  induction n with
  | zero => exact hc
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    exact rpow_pos_of_pos hb _

private lemma iter_rpow_zero_lt_one {b : ℝ} (hb : 1 < b) (n : ℕ) :
    (fun x : ℝ => b ^ x)^[n] 0 < (fun x : ℝ => b ^ x)^[n] 1 :=
  iter_rpow_strictMono_right hb n zero_lt_one

private lemma iter_rpow_step_gt {b : ℝ} (hb : exp (1 / exp 1) < b) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (fun x : ℝ => b ^ x)^[n] c < (fun x : ℝ => b ^ x)^[n + 1] c := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_le_rpow_sub_self_nonneg hb
  have hb0 : 0 < b := lt_trans zero_lt_one (one_lt_of_exp_inv_e_lt hb)
  rw [Function.iterate_succ_apply']
  have hn := iter_rpow_nonneg hb0 hc n
  linarith [hgap _ hn]

private lemma iter_rpow_strictMono_left {b : ℝ} (hb : exp (1 / exp 1) < b) {c : ℝ} (hc : 0 ≤ c) :
    StrictMono (fun n : ℕ => (fun x : ℝ => b ^ x)^[n] c) :=
  strictMono_nat_of_lt_succ (iter_rpow_step_gt hb hc)

private lemma iter_rpow_ge_add_mul {b : ℝ} (hb : exp (1 / exp 1) < b) {c : ℝ} (hc : 0 ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, c + n * δ ≤ (fun x : ℝ => b ^ x)^[n] c := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_le_rpow_sub_self_nonneg hb
  have hb0 : 0 < b := lt_trans zero_lt_one (one_lt_of_exp_inv_e_lt hb)
  refine ⟨δ, hδ, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := hgap _ (iter_rpow_nonneg hb0 hc n)
    push_cast
    linarith

private lemma tendsto_iter_rpow_atTop {b : ℝ} (hb : exp (1 / exp 1) < b) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (fun x : ℝ => b ^ x)^[n] c) atTop atTop := by
  obtain ⟨δ, hδ, hbound⟩ := iter_rpow_ge_add_mul hb hc
  refine tendsto_atTop_mono hbound ?_
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * δ) atTop atTop :=
    Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop
  simpa only [add_comm] using h1.atTop_add tendsto_const_nhds

private lemma iter_rpow_succ_one {b : ℝ} (n : ℕ) :
    (fun x : ℝ => b ^ x)^[n + 1] 1 = (fun x : ℝ => b ^ x)^[n] b := by
  rw [Function.iterate_succ_apply, rpow_one]

private lemma iter_logb_iter_rpow {b : ℝ} (hb : 1 < b) (n : ℕ) (c : ℝ) :
    (logb b)^[n] ((fun x : ℝ => b ^ x)^[n] c) = c := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', logb_rpow hb0 hb.ne']
    exact ih

private lemma iter_rpow_iter_logb {b : ℝ} (hb : 1 < b) (n : ℕ) {x : ℝ}
    (hx : (fun t : ℝ => b ^ t)^[n] 0 < x) :
    (fun t : ℝ => b ^ t)^[n] ((logb b)^[n] x) = x := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hx
    have hxpos : 0 < x := lt_trans (rpow_pos_of_pos hb0 _) hx
    have hlog : (fun t : ℝ => b ^ t)^[n] 0 < logb b x :=
      (lt_logb_iff_rpow_lt hb hxpos).2 hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply (logb b), ih hlog,
      rpow_logb hb0 hb.ne' hxpos]

private lemma iter_logb_strictMonoOn {b : ℝ} (hb : 1 < b) (n : ℕ) :
    StrictMonoOn ((logb b)^[n]) (Ioi ((fun t : ℝ => b ^ t)^[n] 0)) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  by_contra hle
  push Not at hle
  have h1 : (fun t : ℝ => b ^ t)^[n] ((logb b)^[n] y) ≤
      (fun t : ℝ => b ^ t)^[n] ((logb b)^[n] x) :=
    (iter_rpow_strictMono_right hb n).monotone hle
  rw [iter_rpow_iter_logb hb n hx, iter_rpow_iter_logb hb n hy] at h1
  linarith

private lemma iter_logb_continuousOn {b : ℝ} (hb : 1 < b) (n : ℕ) :
    ContinuousOn ((logb b)^[n]) (Ioi ((fun t : ℝ => b ^ t)^[n] 0)) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    have hlog_cont : ContinuousOn (logb b) (Ioi ((fun t : ℝ => b ^ t)^[n + 1] 0)) := by
      intro x hx
      have hx0 : x ≠ 0 := by
        rw [mem_Ioi, Function.iterate_succ_apply'] at hx
        exact (lt_trans (rpow_pos_of_pos hb0 _) hx).ne'
      exact ((continuousAt_log hx0).div_const (log b)).continuousWithinAt
    have hmaps : MapsTo (logb b) (Ioi ((fun t : ℝ => b ^ t)^[n + 1] 0))
        (Ioi ((fun t : ℝ => b ^ t)^[n] 0)) := by
      intro x hx
      rw [mem_Ioi, Function.iterate_succ_apply'] at hx
      have hxpos : 0 < x := lt_trans (rpow_pos_of_pos hb0 _) hx
      exact (lt_logb_iff_rpow_lt hb hxpos).2 hx
    simpa only [Function.iterate_succ] using ih.comp hlog_cont hmaps

private lemma exists_tower_bracket {b : ℝ} (hb : exp (1 / exp 1) < b) {y : ℝ} (hy : 1 < y) :
    ∃ p : ℕ, (fun x : ℝ => b ^ x)^[p] 1 < y ∧ y ≤ (fun x : ℝ => b ^ x)^[p + 1] 1 := by
  have hT := tendsto_iter_rpow_atTop hb (c := 1) zero_le_one
  have hex : ∃ n : ℕ, y ≤ (fun x : ℝ => b ^ x)^[n] 1 := by
    obtain ⟨n, hn⟩ := (hT.eventually_ge_atTop y).exists
    exact ⟨n, hn⟩
  classical
  let m := Nat.find hex
  have hm : y ≤ (fun x : ℝ => b ^ x)^[m] 1 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    simp at hm
    linarith
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨p, ?_, by rwa [← show m = p + 1 from hp]⟩
  exact lt_of_not_ge (Nat.find_min hex (show p < m by omega))

private lemma exists_tower_decomp {b : ℝ} (hb : exp (1 / exp 1) < b) {y : ℝ} (hy : 1 < y) :
    ∃ p : ℕ, ∃ c ∈ Ioc 1 b, y = (fun x : ℝ => b ^ x)^[p] c := by
  have hb1 : 1 < b := one_lt_of_exp_inv_e_lt hb
  obtain ⟨p, hlt, hle⟩ := exists_tower_bracket hb hy
  have hy0 : (fun x : ℝ => b ^ x)^[p] 0 < y :=
    lt_trans (iter_rpow_zero_lt_one hb1 p) hlt
  refine ⟨p, (logb b)^[p] y, ⟨?_, ?_⟩, (iter_rpow_iter_logb hb1 p hy0).symm⟩
  · have h1 : (logb b)^[p] ((fun x : ℝ => b ^ x)^[p] 1) < (logb b)^[p] y :=
      iter_logb_strictMonoOn hb1 p (iter_rpow_zero_lt_one hb1 p) hy0 hlt
    rwa [iter_logb_iter_rpow hb1 p 1] at h1
  · rw [iter_rpow_succ_one] at hle
    have hb_gt : (fun x : ℝ => b ^ x)^[p] 0 < (fun x : ℝ => b ^ x)^[p] b :=
      iter_rpow_strictMono_right hb1 p (lt_trans zero_lt_one hb1)
    have h2 : (logb b)^[p] y ≤ (logb b)^[p] ((fun x : ℝ => b ^ x)^[p] b) :=
      (iter_logb_strictMonoOn hb1 p).monotoneOn hy0 hb_gt hle
    rwa [iter_logb_iter_rpow hb1 p b] at h2

end PowerTowers

/-! ### Section 2: Comparison of power towers in different bases -/

section TetrationComparison

private lemma exists_delta_add_le_rpow {a : ℝ} (ha : 1 < a) (lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ lam + δ ≤ a ^ δ := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hlog : 0 < log a := log_pos ha
  let δ : ℝ := max 1 (2 * (max lam 0 + 1) / (log a) ^ 2)
  have hδ : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ1 : 1 ≤ δ := le_max_left _ _
  have hδ2 : 2 * (max lam 0 + 1) / (log a) ^ 2 ≤ δ := le_max_right _ _
  refine ⟨δ, hδ, ?_⟩
  have hexp : 1 + (δ * log a) + (δ * log a) ^ 2 / 2 ≤ exp (δ * log a) := by
    have h := sum_le_exp_of_nonneg (mul_nonneg hδ.le hlog.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, pow_one, Nat.cast_mul] at h
    linarith
  have ha_eq : a ^ δ = exp (δ * log a) := by
    rw [rpow_def_of_pos ha0, mul_comm]
  rw [ha_eq]
  have hsq : 2 * (max lam 0 + 1) ≤ δ * (log a) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos hlog)] at hδ2
  have hquad : max lam 0 + 1 ≤ (δ * log a) ^ 2 / 2 := by
    have hmul : δ * (log a) ^ 2 ≤ δ ^ 2 * (log a) ^ 2 := by
      have : δ ≤ δ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    nlinarith
  have hlin : δ ≤ δ * (max lam 0 + 1) := by nlinarith [le_max_right lam 0]
  -- Actually `lam + δ` needs `δ` bounded by `(δ * log a)^2 / 2`: use `2 * (max lam 0 + 1) / log a`
  -- Wait: if `δ ≥ max 1 (2 * (max lam 0 + 2) / (log a)^2)` then `δ * (log a)^2 / 2 ≥ max lam 0 + 2`
  -- and `δ^2 * (log a)^2 / 2 = δ * (δ * (log a)^2 / 2) ≥ δ * (max lam 0 + 2) ≥ lam + δ`!
  have hbig : lam + δ ≤ δ * (max lam 0 + 1) := by
    have h1 : lam ≤ max lam 0 := le_max_left _ _
    have h2 : 0 ≤ max lam 0 := le_max_right _ _
    nlinarith
  have hquad2 : δ * (max lam 0 + 1) ≤ (δ * log a) ^ 2 / 2 := by
    have : δ * (2 * (max lam 0 + 1)) ≤ δ * (δ * (log a) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hδ.le
    nlinarith
  nlinarith [mul_nonneg hδ.le hlog.le]

private lemma iter_rpow_a_ge_lam_mul_b {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ,
      (fun x : ℝ => b ^ x)^[n] 1 ≤ (fun x : ℝ => a ^ x)^[n] c := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hb1 : 1 < b := lt_trans ha hab
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  let lam : ℝ := log b / log a
  have hlam : 1 < lam := by
    dsimp [lam]
    rw [one_lt_div (log_pos ha)]
    exact log_lt_log ha0 hab
  obtain ⟨δ, hδ, hδ_pow⟩ := exists_delta_add_le_rpow ha lam
  refine ⟨lam + δ, by linarith, fun n => ?_⟩
  have hstrong : ∀ m : ℕ,
      lam * (fun x : ℝ => b ^ x)^[m] 1 + δ ≤ (fun x : ℝ => a ^ x)^[m] (lam + δ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set y := (fun x : ℝ => b ^ x)^[m] 1
      have hy1 : 1 ≤ y := by
        dsimp [y]
        clear ih
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          exact one_le_rpow hb1.le (by linarith)
      have hby1 : 1 ≤ b ^ y := one_le_rpow hb1.le (by linarith)
      have hstep : a ^ (lam * y + δ) ≤ a ^ ((fun x : ℝ => a ^ x)^[m] (lam + δ)) :=
        rpow_le_rpow_of_exponent_le ha.le ih
      have hal : a ^ (lam * y) = b ^ y := by
        rw [rpow_def_of_pos ha0, rpow_def_of_pos hb0]
        congr 1
        dsimp [lam]
        have hloga : log a ≠ 0 := (log_pos ha).ne'
        field_simp
      calc lam * b ^ y + δ ≤ (lam + δ) * b ^ y := by nlinarith
        _ ≤ a ^ δ * b ^ y := mul_le_mul_of_nonneg_right hδ_pow (by linarith)
        _ = a ^ δ * a ^ (lam * y) := by rw [hal]
        _ = a ^ (lam * y + δ) := by rw [rpow_add ha0, mul_comm]
        _ ≤ a ^ ((fun x : ℝ => a ^ x)^[m] (lam + δ)) := hstep
  have hy_nonneg : 0 ≤ (fun x : ℝ => b ^ x)^[n] 1 := iter_rpow_nonneg hb0 zero_le_one n
  nlinarith [hstrong n]

private lemma iter_rpow_mono_base {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (fun x : ℝ => a ^ x)^[n] 1 ≤ (fun x : ℝ => b ^ x)^[n] 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have h1 : 0 ≤ (fun x : ℝ => a ^ x)^[n] 1 := iter_rpow_nonneg ha0 zero_le_one n
    calc a ^ ((fun x : ℝ => a ^ x)^[n] 1)
        ≤ a ^ ((fun x : ℝ => b ^ x)^[n] 1) := rpow_le_rpow_of_exponent_le ha ih
      _ ≤ b ^ ((fun x : ℝ => b ^ x)^[n] 1) :=
          rpow_le_rpow ha0.le hab (le_trans h1 ih)

private lemma iter_logb_tetration_strictMono_and_converges_aux {a b : ℝ}
    (ha : exp (1 / exp 1) < a) (hab : a < b) :
    StrictMono (fun n : ℕ => (logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1)) ∧
      ∃ L : ℝ, Tendsto (fun n : ℕ => (logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1))
        atTop (𝓝 L) := by
  have ha1 : 1 < a := one_lt_of_exp_inv_e_lt ha
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have hb1 : 1 < b := lt_trans ha1 hab
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  have hsm : StrictMono (fun n : ℕ => (logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1)) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [Function.iterate_succ_apply (logb a) n, Function.iterate_succ_apply' (fun x : ℝ => b ^ x) n]
    set y := (fun x : ℝ => b ^ x)^[n] 1
    have hy_ge : (fun x : ℝ => a ^ x)^[n] 1 ≤ y := iter_rpow_mono_base ha1.le hab.le n
    have hy_gt : (fun x : ℝ => a ^ x)^[n] 0 < y :=
      lt_of_lt_of_le (iter_rpow_zero_lt_one ha1 n) hy_ge
    have hy_pos : 0 < y := iter_rpow_pos_of_pos hb0 zero_lt_one n
    have hlogb_gt : 1 < logb a b := by
      rw [← logb_self_eq_one ha1]
      exact logb_lt_logb ha1 ha0 hab
    have hmul_gt : y < y * logb a b := lt_mul_of_one_lt_right hy_pos hlogb_gt
    have hlog_eq : logb a (b ^ y) = y * logb a b := logb_rpow_eq_mul_logb_of_pos hb0
    rw [hlog_eq]
    exact iter_logb_strictMonoOn ha1 n hy_gt (lt_trans hy_gt hmul_gt) hmul_gt
  obtain ⟨c, _, hcb⟩ := iter_rpow_a_ge_lam_mul_b ha1 hab
  have hbdd : BddAbove (range (fun n : ℕ => (logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1))) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hy_gt : (fun x : ℝ => a ^ x)^[n] 0 < (fun x : ℝ => b ^ x)^[n] 1 :=
      lt_of_lt_of_le (iter_rpow_zero_lt_one ha1 n) (iter_rpow_mono_base ha1.le hab.le n)
    have hc_gt : (fun x : ℝ => a ^ x)^[n] 0 < (fun x : ℝ => a ^ x)^[n] c :=
      lt_of_lt_of_le hy_gt (hcb n)
    have hle := (iter_logb_strictMonoOn ha1 n).monotoneOn hy_gt hc_gt (hcb n)
    rwa [iter_logb_iter_rpow ha1 n c] at hle
  exact ⟨hsm, _, tendsto_atTop_ciSup hsm.monotone hbdd⟩

private lemma exists_tetration_eq_iterate_rpow_eventually_aux {a b : ℝ}
    (ha : exp (1 / exp 1) < a) (hb : exp (1 / exp 1) < b) (hab : a ≠ b) :
    ∃ N : ℕ, ∃ k : ℤ, ∃ c : ℕ → ℝ, (∃ L : ℝ, Tendsto c atTop (𝓝 L)) ∧
      ∀ n ≥ N, 0 ≤ (n : ℤ) + k ∧ 1 < c n ∧ c n < b ∧
        (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[((n : ℤ) + k).toNat] (c n) := by
  have ha1 : 1 < a := one_lt_of_exp_inv_e_lt ha
  have hb1 : 1 < b := one_lt_of_exp_inv_e_lt hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · -- Case `a < b`: invert the representation from `a < b`
    obtain ⟨hsm, M, hM⟩ := iter_logb_tetration_strictMono_and_converges_aux ha hlt
    let v : ℕ → ℝ := fun n => (logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1)
    have hv0 : v 0 = 1 := rfl
    have hv_lt_M : ∀ n : ℕ, v n < M := fun n =>
      lt_of_lt_of_le (hsm (Nat.lt_succ_self n)) (ge_of_tendsto hM (eventually_atTop.2
        ⟨n + 1, fun m hm => hsm.monotone hm⟩))
    have hM1 : 1 < M := hv0 ▸ hv_lt_M 0
    obtain ⟨m, hm_lt, hm_le⟩ := exists_tower_bracket ha hM1
    obtain ⟨P, hP⟩ := (hM.eventually (Ioi_mem_nhds hm_lt)).exists_forall_of_atTop
    let N : ℕ := max (P + m + 1) (m + 2)
    let c : ℕ → ℝ := fun n => (logb b)^[n - (m + 1)] ((fun x : ℝ => a ^ x)^[n] 1)
    have hbracket : ∀ n ≥ N,
        (fun x : ℝ => b ^ x)^[n - (m + 1)] 1 < (fun x : ℝ => a ^ x)^[n] 1 ∧
        (fun x : ℝ => a ^ x)^[n] 1 < (fun x : ℝ => b ^ x)^[n - (m + 1) + 1] 1 := by
      intro n hn
      have hnm : m + 1 ≤ n := by omega
      set p := n - (m + 1)
      have hp_eq : p + (m + 1) = n := Nat.sub_add_cancel hnm
      have hp_ge : P ≤ p + 1 := by omega
      have hv_pos : ∀ j : ℕ, (fun x : ℝ => a ^ x)^[j] 0 < (fun x : ℝ => b ^ x)^[j] 1 := fun j =>
        lt_of_lt_of_le (iter_rpow_zero_lt_one ha1 j) (iter_rpow_mono_base ha1.le hlt.le j)
      constructor
      · have h1 : (fun x : ℝ => b ^ x)^[p] 1 = (fun x : ℝ => a ^ x)^[p] (v p) :=
          (iter_rpow_iter_logb ha1 p (hv_pos p)).symm
        rw [h1, ← hp_eq, Function.iterate_add_apply]
        exact iter_rpow_strictMono_right ha1 p (lt_of_lt_of_le (hv_lt_M p) hm_le)
      · have h2 : (fun x : ℝ => b ^ x)^[p + 1] 1 = (fun x : ℝ => a ^ x)^[p + 1] (v (p + 1)) :=
          (iter_rpow_iter_logb ha1 (p + 1) (hv_pos (p + 1))).symm
        have hpm : p + 1 + m = n := by omega
        rw [h2, ← hpm, Function.iterate_add_apply]
        exact iter_rpow_strictMono_right ha1 (p + 1) (hP (p + 1) hp_ge)
    have hc_mem : ∀ n ≥ N, 1 < c n ∧ c n < b ∧
        (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[n - (m + 1)] (c n) := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := hbracket n hn
      set p := n - (m + 1)
      have hy0 : (fun x : ℝ => b ^ x)^[p] 0 < (fun x : ℝ => a ^ x)^[n] 1 :=
        lt_trans (iter_rpow_zero_lt_one hb1 p) hlo
      refine ⟨?_, ?_, (iter_rpow_iter_logb hb1 p hy0).symm⟩
      · have h1 := iter_logb_strictMonoOn hb1 p (iter_rpow_zero_lt_one hb1 p) hy0 hlo
        rwa [iter_logb_iter_rpow hb1 p 1] at h1
      · rw [iter_rpow_succ_one] at hhi
        have hbg : (fun x : ℝ => b ^ x)^[p] 0 < (fun x : ℝ => b ^ x)^[p] b :=
          iter_rpow_strictMono_right hb1 p (lt_trans zero_lt_one hb1)
        have h2 := iter_logb_strictMonoOn hb1 p hy0 hbg hhi
        rwa [iter_logb_iter_rpow hb1 p b] at h2
    have hc_anti : ∀ n ≥ N, c (n + 1) < c n := by
      intro n hn
      have hnm : m + 1 ≤ n := by omega
      set p := n - (m + 1)
      have hp1 : n + 1 - (m + 1) = p + 1 := by omega
      dsimp only [c]
      rw [hp1, Function.iterate_succ_apply (logb b) p,
        Function.iterate_succ_apply' (fun x : ℝ => a ^ x) n]
      set y := (fun x : ℝ => a ^ x)^[n] 1
      have ha0 : 0 < a := lt_trans zero_lt_one ha1
      have hy_pos : 0 < y := iter_rpow_pos_of_pos ha0 zero_lt_one n
      have hlog_eq : logb b (a ^ y) = y * logb b a := logb_rpow_eq_mul_logb_of_pos ha0
      have hlog_lt1 : logb b a < 1 := by
        rw [← logb_self_eq_one hb1]
        exact logb_lt_logb hb1 ha0 hlt
      have hmul_lt : y * logb b a < y := mul_lt_of_lt_one_right hy_pos hlog_lt1
      have hy0 : (fun x : ℝ => b ^ x)^[p] 0 < y :=
        lt_trans (iter_rpow_zero_lt_one hb1 p) (hbracket n hn).1
      have hprod0 : (fun x : ℝ => b ^ x)^[p] 0 < y * logb b a := by
        rw [← hlog_eq]
        have hlo1 := (hbracket (n + 1) (by omega)).1
        rw [hp1] at hlo1
        have hgt : (fun x : ℝ => b ^ x)^[p + 1] 0 < a ^ y := by
          have h1 : (fun x : ℝ => a ^ x)^[n + 1] 1 = a ^ y :=
            Function.iterate_succ_apply' _ n 1
          rw [← h1]
          exact lt_trans (iter_rpow_zero_lt_one hb1 (p + 1)) hlo1
        rw [Function.iterate_succ_apply'] at hgt
        exact (lt_logb_iff_rpow_lt hb1 (rpow_pos_of_pos ha0 y)).2 hgt
      rw [hlog_eq]
      exact iter_logb_strictMonoOn hb1 p hprod0 hy0 hmul_lt
    have hc_conv : ∃ L : ℝ, Tendsto c atTop (𝓝 L) := by
      let c' : ℕ → ℝ := fun j => c (j + N)
      have hc'_anti : Antitone c' := antitone_nat_of_succ_le fun j => by
        dsimp [c']
        rw [show j + 1 + N = (j + N) + 1 by omega]
        exact (hc_anti (j + N) (by omega)).le
      have hc'_bdd : BddBelow (range c') := ⟨1, by
        rintro _ ⟨j, rfl⟩; exact (hc_mem (j + N) (by omega)).1.le⟩
      refine ⟨⨅ j, c' j, ?_⟩
      have hlim := tendsto_atTop_ciInf hc'_anti hc'_bdd
      exact (tendsto_add_atTop_iff_nat N).1 hlim
    refine ⟨N, -((m + 1 : ℕ) : ℤ), c, hc_conv, fun n hn => ?_⟩
    have hnn : 0 ≤ (n : ℤ) + -((m + 1 : ℕ) : ℤ) := by omega
    have hto : ((n : ℤ) + -((m + 1 : ℕ) : ℤ)).toNat = n - (m + 1) := by omega
    rw [hto]
    exact ⟨hnn, hc_mem n hn⟩
  · -- Case `b < a`: apply Lemma 2 directly with `b < a`
    obtain ⟨hsm, L, hL⟩ := iter_logb_tetration_strictMono_and_converges_aux hb hgt
    let u : ℕ → ℝ := fun n => (logb b)^[n] ((fun x : ℝ => a ^ x)^[n] 1)
    have hu0 : u 0 = 1 := rfl
    have hu_lt_L : ∀ n : ℕ, u n < L := fun n =>
      lt_of_lt_of_le (hsm (Nat.lt_succ_self n)) (ge_of_tendsto hL (eventually_atTop.2
        ⟨n + 1, fun m hm => hsm.monotone hm⟩))
    have hL1 : 1 < L := hu0 ▸ hu_lt_L 0
    obtain ⟨m, hm_lt, hm_le⟩ := exists_tower_bracket hb hL1
    obtain ⟨N, hN⟩ := (hL.eventually (Ioi_mem_nhds hm_lt)).exists_forall_of_atTop
    let c : ℕ → ℝ := fun n => (logb b)^[m] (u n)
    have hL_gt0 : (fun x : ℝ => b ^ x)^[m] 0 < L :=
      lt_trans (iter_rpow_zero_lt_one hb1 m) hm_lt
    have hc_conv : ∃ L' : ℝ, Tendsto c atTop (𝓝 L') := by
      refine ⟨(logb b)^[m] L, ?_⟩
      have hcont := (iter_logb_continuousOn hb1 m).continuousAt (isOpen_Ioi.mem_nhds hL_gt0)
      exact hcont.tendsto.comp hL
    refine ⟨N, (m : ℤ), c, hc_conv, fun n hn => ?_⟩
    have hnn : 0 ≤ (n : ℤ) + (m : ℤ) := by omega
    have hto : ((n : ℤ) + (m : ℤ)).toNat = n + m := by omega
    rw [hto]
    have hun_lo : (fun x : ℝ => b ^ x)^[m] 1 < u n := hN n hn
    have hun_hi : u n < (fun x : ℝ => b ^ x)^[m + 1] 1 := lt_of_lt_of_le (hu_lt_L n) hm_le
    have hun_gt0 : (fun x : ℝ => b ^ x)^[m] 0 < u n :=
      lt_trans (iter_rpow_zero_lt_one hb1 m) hun_lo
    have hc1 : 1 < c n := by
      have h1 := iter_logb_strictMonoOn hb1 m (iter_rpow_zero_lt_one hb1 m) hun_gt0 hun_lo
      rwa [iter_logb_iter_rpow hb1 m 1] at h1
    have hcb : c n < b := by
      rw [iter_rpow_succ_one] at hun_hi
      have hbg : (fun x : ℝ => b ^ x)^[m] 0 < (fun x : ℝ => b ^ x)^[m] b :=
        iter_rpow_strictMono_right hb1 m (lt_trans zero_lt_one hb1)
      have h2 := iter_logb_strictMonoOn hb1 m hun_gt0 hbg hun_hi
      rwa [iter_logb_iter_rpow hb1 m b] at h2
    have heq : (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[n + m] (c n) := by
      rw [Function.iterate_add_apply, iter_rpow_iter_logb hb1 m hun_gt0]
      have ha_gt0 : (fun x : ℝ => b ^ x)^[n] 0 < (fun x : ℝ => a ^ x)^[n] 1 :=
        lt_of_lt_of_le (iter_rpow_zero_lt_one hb1 n) (iter_rpow_mono_base hb1.le hgt.le n)
      exact (iter_rpow_iter_logb hb1 n ha_gt0).symm
    exact ⟨hnn, hc1, hcb, heq⟩

end TetrationComparison

/-! ### Section 3: Unified asymptotics for Gamma and factorial orbits -/

section GammaTowerAsymptotics

private lemma Gamma_add_one_le_one_of_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Gamma (r + 1) ≤ 1 := by
  have hconv := convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show 0 ≤ 1 - r by linarith) hr0 (by ring)
  have harg : (1 - r) • (1 : ℝ) + r • (2 : ℝ) = r + 1 := by simp; ring
  rw [harg, Gamma_one, Gamma_two] at hconv
  simpa using hconv

private lemma Gamma_add_one_le_rpow_self {u : ℝ} (hu : 1 ≤ u) :
    Gamma (u + 1) ≤ u ^ u := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let n : ℕ := Nat.floor u
  let r : ℝ := u - n
  have hr0 : 0 ≤ r := sub_nonneg.2 (Nat.floor_le hu0.le)
  have hr1 : r ≤ 1 := by
    dsimp [r, n]
    linarith [Nat.lt_floor_add_one u]
  have hu_eq : r + n = u := by dsimp [r]; ring
  have hprod : ∀ k : ℕ, k ≤ n → Gamma (r + k + 1) ≤ u ^ k := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pow_zero]
      exact Gamma_add_one_le_one_of_mem_Icc hr0 hr1
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have harg : r + ((k + 1 : ℕ) : ℝ) + 1 = (r + k + 1) + 1 := by push_cast; ring
      have hpos : 0 < r + (k : ℝ) + 1 := by positivity
      have hle_u : r + (k : ℝ) + 1 ≤ u := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
        push_cast at hk1
        linarith [hu_eq]
      rw [harg, Gamma_add_one hpos.ne', pow_succ']
      exact mul_le_mul hle_u (ih hk_le) (Gamma_pos_of_pos hpos).le hu0.le
  calc Gamma (u + 1) = Gamma (r + n + 1) := by rw [hu_eq]
    _ ≤ u ^ n := hprod n le_rfl
    _ = u ^ (n : ℝ) := (rpow_natCast u n).symm
    _ ≤ u ^ u := rpow_le_rpow_of_exponent_le hu (Nat.floor_le hu0.le)

private lemma exists_two_mul_logb_le_sqrt {b : ℝ} (hb : 1 < b) :
    ∃ X₀ : ℝ, max b 4 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → 2 * logb b X ≤ √X := by
  have hlogb : 0 < log b := log_pos hb
  let C : ℝ := max (8 / log b) 2
  let X₀ : ℝ := max (max b 4 + 1) (C ^ 4)
  refine ⟨X₀, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _), fun X hX => ?_⟩
  have hX4 : 4 < X := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right b 4)
    (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _))) hX
  have hX0 : 0 < X := by linarith
  have hX_pow : C ^ 4 ≤ X := le_trans (le_max_right _ _) hX
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlog_est : log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos hX0 (1 / 4 : ℝ))
    rw [log_rpow hX0] at h1
    linarith
  have hC_le_rpow : C ≤ X ^ (1 / 4 : ℝ) := by
    have h1 : (C ^ 4) ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
      rpow_le_rpow (by positivity) hX_pow (by norm_num)
    rw [← rpow_natCast, ← rpow_mul hC0.le] at h1
    norm_num at h1
    exact h1
  have h8 : 8 / log b ≤ C := le_max_left _ _
  have h8X : 8 / log b ≤ X ^ (1 / 4 : ℝ) := le_trans h8 hC_le_rpow
  have hprod : X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = √X := by
    rw [← rpow_add hX0, sqrt_eq_rpow]
    norm_num
  rw [logb]
  calc 2 * (log X / log b) = (2 / log b) * log X := by ring
    _ ≤ (2 / log b) * (4 * X ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_est (by positivity)
    _ = (8 / log b) * X ^ (1 / 4 : ℝ) := by ring
    _ ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h8X (rpow_nonneg hX0.le _)
    _ = √X := hprod

private lemma self_rpow_orbit_le_sqrt_iter_rpow {b X₀ : ℝ} (hb : exp (1 / exp 1) < b)
    (hX₀_gt : max b 4 < X₀) (hlog_dom : ∀ X : ℝ, X₀ ≤ X → 2 * logb b X ≤ √X)
    {y : ℕ → ℝ} (hy_ge : ∀ r, 1 ≤ y r) (hy_step : ∀ r, y (r + 1) ≤ y r ^ y r)
    (hy0 : y 0 ≤ √X₀) :
    ∀ r : ℕ, y r ≤ √((fun x : ℝ => b ^ x)^[r] X₀) := by
  have hb1 : 1 < b := one_lt_of_exp_inv_e_lt hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  have hX₀_pos : 0 < X₀ := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_right b 4) hX₀_gt)
  intro r
  induction r with
  | zero => simpa using hy0
  | succ r ih =>
    set X := (fun x : ℝ => b ^ x)^[r] X₀
    have hX_ge : X₀ ≤ X := by
      simpa using (iter_rpow_strictMono_left hb hX₀_pos.le).monotone (Nat.zero_le r)
    have hX_gt4 : 4 < X := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right b 4) hX₀_gt) hX_ge
    have hX_pos : 0 < X := by linarith
    have hX_gt1 : 1 < X := by linarith
    have hlog_pos : 0 < logb b X := logb_pos hb1 hX_gt1
    have hsqrt_le : √X ≤ X / (2 * logb b X) := by
      rw [le_div_iff₀ (by positivity)]
      have hdom := hlog_dom X hX_ge
      have hsq : √X * √X = X := mul_self_sqrt hX_pos.le
      nlinarith [sqrt_nonneg X]
    have hyr_le_X : y r ≤ X := by
      have hsqrt_le_X : √X ≤ X := by
        rw [sqrt_le_left hX_pos.le]
        nlinarith
      exact le_trans ih hsqrt_le_X
    have hlogy_le : logb b (y r) ≤ logb b X :=
      logb_le_logb_of_le hb1 (lt_of_lt_of_le zero_lt_one (hy_ge r)) hyr_le_X
    have hlogy_nn : 0 ≤ logb b (y r) := logb_nonneg hb1 (hy_ge r)
    have hprod_le : y r * logb b (y r) ≤ X / 2 := by
      calc y r * logb b (y r) ≤ √X * logb b X :=
            mul_le_mul ih hlogy_le hlogy_nn (sqrt_nonneg X)
        _ ≤ (X / (2 * logb b X)) * logb b X :=
            mul_le_mul_of_nonneg_right hsqrt_le hlog_pos.le
        _ = X / 2 := by field_simp
    have hy_rpow_eq : y r ^ y r = b ^ (y r * logb b (y r)) := by
      have hypos : 0 < y r := lt_of_lt_of_le zero_lt_one (hy_ge r)
      rw [rpow_def_of_pos hypos, rpow_def_of_pos hb0, logb]
      congr 1
      have hlb : log b ≠ 0 := (log_pos hb1).ne'
      field_simp
    rw [Function.iterate_succ_apply']
    calc y (r + 1) ≤ y r ^ y r := hy_step r
      _ = b ^ (y r * logb b (y r)) := hy_rpow_eq
      _ ≤ b ^ (X / 2) := rpow_le_rpow_of_exponent_le hb1.le hprod_le
      _ = √(b ^ X) := by
          rw [sqrt_eq_rpow, ← rpow_mul hb0.le, show X * (1 / 2 : ℝ) = X / 2 by ring]

private lemma eventually_mul_logb_le_half_rpow {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    ∃ U : ℝ, 2 ≤ U ∧ ∀ u : ℝ, U ≤ u → u * logb b u ≤ (1 / 2) * u ^ (ε * u) := by
  have hlogb : 0 < log b := log_pos hb
  let U : ℝ := max 4 (max (3 / ε) (2 / log b))
  refine ⟨U, le_trans (by norm_num) (le_max_left _ _), fun u hu => ?_⟩
  have hu4 : 4 ≤ u := le_trans (le_max_left _ _) hu
  have hu_eps : 3 / ε ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hu_logb : 2 / log b ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have h3_le : 3 ≤ ε * u := by
    have := (div_le_iff₀ hε).1 hu_eps
    linarith
  have hu_pos : 0 < u := by linarith
  have hlog_u : log u ≤ u := le_trans (log_le_sub_one_of_pos hu_pos) (by linarith)
  have hlogb_u : logb b u ≤ u / log b := by
    rw [logb]
    exact div_le_div_of_nonneg_right hlog_u hlogb.le
  have h2_le_u_logb : 2 ≤ u * log b := (div_le_iff₀ hlogb).1 hu_logb
  have h1 : u * logb b u ≤ (1 / 2) * u ^ (3 : ℝ) := by
    have h2 : u * (u / log b) ≤ (1 / 2) * u ^ 3 := by
      rw [show u * (u / log b) = u ^ 2 / log b by ring, div_le_iff₀ hlogb]
      nlinarith [sq_nonneg u]
    calc u * logb b u ≤ u * (u / log b) := mul_le_mul_of_nonneg_left hlogb_u hu_pos.le
      _ ≤ (1 / 2) * u ^ 3 := h2
      _ = (1 / 2) * u ^ (3 : ℝ) := by norm_cast
  have h3_rpow : u ^ (3 : ℝ) ≤ u ^ (ε * u) :=
    rpow_le_rpow_of_exponent_le (by linarith) h3_le
  linarith

private lemma exists_gamma_shift_orbit_eq_iterate_rpow {b : ℝ} (hb : exp (1 / exp 1) < b)
    {y u : ℕ → ℝ} (hy_top : Tendsto y atTop atTop)
    (hstep : ∀ n : ℕ, y (n + 1) = Gamma (u n + 1))
    (hu_lo : ∀ n : ℕ, y n - 1 ≤ u n) (hu_hi : ∀ n : ℕ, u n ≤ y n) :
    ∃ ℓ : ℤ, ∃ N : ℕ, 0 < N ∧ ∃ c : ℕ → ℝ, ∃ L : ℝ,
      (∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ b ∧
        y n = (fun t : ℝ => b ^ t)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
      StrictMonoOn c (Ici N) ∧ Tendsto c atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (fun t : ℝ => b ^ t)^[((n : ℤ) + ℓ).toNat] L /
          (u n * log (u n))) atTop (𝓝 (1 / log b)) := by
  have hb1 : 1 < b := one_lt_of_exp_inv_e_lt hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  have hlogb_pos : 0 < log b := log_pos hb1
  have hu_top : Tendsto u atTop atTop :=
    tendsto_atTop_mono hu_lo (hy_top.atTop_add tendsto_const_nhds)
  -- Pick `N₀ ≥ 1` so that for all `n ≥ N₀`: `y n ≥ 4`, `u n ≥ max 4 (exp 1 * b ^ 2 + 1)`.
  obtain ⟨N₀', hN₀'⟩ :=
    (hy_top.eventually_ge_atTop (max 4 (exp 1 * b ^ 2 + 2))).exists_forall_of_atTop
  let N₀ : ℕ := max N₀' 1
  have hy_ge_N₀ : ∀ n ≥ N₀, max 4 (exp 1 * b ^ 2 + 2) ≤ y n :=
    fun n hn => hN₀' n (le_trans (le_max_left _ _) hn)
  have hu_ge_N₀ : ∀ n ≥ N₀, exp 1 * b ^ 2 + 1 ≤ u n := fun n hn => by
    have h1 := le_trans (le_max_right 4 _) (hy_ge_N₀ n hn)
    linarith [hu_lo n]
  have hy_ge4 : ∀ n ≥ N₀, 4 ≤ y n := fun n hn =>
    le_trans (le_max_left _ _) (hy_ge_N₀ n hn)
  have hu_ge2 : ∀ n ≥ N₀, 2 ≤ u n := fun n hn => by linarith [hy_ge4 n hn, hu_lo n]
  -- For `n ≥ N₀`, `y (n + 1) > b ^ (y n)`.
  have hy_succ_gt_rpow : ∀ n ≥ N₀, b ^ (y n) < y (n + 1) := by
    intro n hn
    have hy4 := hy_ge4 n hn
    have hu_big := hu_ge_N₀ n hn
    have hu1 : 1 ≤ u n := by linarith [hu_ge2 n hn]
    have hgam := div_exp_one_rpow_lt_Gamma_add_one hu1
    rw [← hstep n] at hgam
    have hdiv_gt : b ^ 2 < u n / exp 1 := by
      rw [lt_div_iff₀ (exp_pos 1)]
      nlinarith [exp_pos 1]
    have hhalf_y : y n ≤ 2 * u n := by linarith [hu_lo n]
    have hbp : b ^ (y n) ≤ (b ^ 2) ^ (u n) := by
      rw [← rpow_natCast b 2, ← rpow_mul hb0.le]
      exact rpow_le_rpow_of_exponent_le hb1.le (by push_cast; linarith)
    have hlt : (b ^ 2) ^ (u n) < (u n / exp 1) ^ (u n) :=
      rpow_lt_rpow (by positivity) hdiv_gt (by linarith)
    exact lt_trans (lt_of_le_of_lt hbp hlt) hgam
  -- Decompose `y N₀ = E b p₀ c₀` with `c₀ ∈ (1, b]`.
  have hyN₀_gt1 : 1 < y N₀ := by linarith [hy_ge4 N₀ le_rfl]
  obtain ⟨p₀, c₀, hc₀_mem, hyN₀_eq⟩ := exists_tower_decomp hb hyN₀_gt1
  -- Define `d n := L b (p₀ + (n - N₀)) (y n)` for `n ≥ N₀`.
  let d : ℕ → ℝ := fun n => (logb b)^[p₀ + (n - N₀)] (y n)
  have hy_gt_zero_tower : ∀ n ≥ N₀,
      (fun t : ℝ => b ^ t)^[p₀ + (n - N₀)] 1 < y n := by
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction r with
    | zero =>
      simp only [add_zero, Nat.sub_self, add_zero]
      rw [hyN₀_eq]
      exact iter_rpow_strictMono_right hb1 p₀ hc₀_mem.1
    | succ r ih =>
      have hidx : p₀ + (N₀ + (r + 1) - N₀) = (p₀ + (N₀ + r - N₀)) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply']
      have h1 : b ^ ((fun t : ℝ => b ^ t)^[p₀ + (N₀ + r - N₀)] 1) < b ^ (y (N₀ + r)) :=
        rpow_lt_rpow_of_exponent_lt hb1 (ih (by omega))
      rw [show N₀ + (r + 1) = (N₀ + r) + 1 by omega]
      exact lt_trans h1 (hy_succ_gt_rpow (N₀ + r) (by omega))
  have hd_gt1 : ∀ n ≥ N₀, 1 < d n := fun n hn => by
    have hlo := hy_gt_zero_tower n hn
    have h0 := lt_trans (iter_rpow_zero_lt_one hb1 _) hlo
    have h1 := iter_logb_strictMonoOn hb1 _ (iter_rpow_zero_lt_one hb1 _) h0 hlo
    rwa [iter_logb_iter_rpow hb1 _ 1] at h1
  have hy_eq_d : ∀ n ≥ N₀, y n = (fun t : ℝ => b ^ t)^[p₀ + (n - N₀)] (d n) := fun n hn =>
    (iter_rpow_iter_logb hb1 _
      (lt_trans (iter_rpow_zero_lt_one hb1 _) (hy_gt_zero_tower n hn))).symm
  have hd_step : ∀ m ≥ N₀, d m < d (m + 1) := by
    intro m hm
    have hidx : p₀ + (m + 1 - N₀) = (p₀ + (m - N₀)) + 1 := by omega
    dsimp only [d]
    rw [hidx, Function.iterate_succ_apply (logb b)]
    have hlog_gt : y m < logb b (y (m + 1)) := by
      have hy1_pos : 0 < y (m + 1) := lt_trans (rpow_pos_of_pos hb0 _) (hy_succ_gt_rpow m hm)
      exact (lt_logb_iff_rpow_lt hb1 hy1_pos).2 (hy_succ_gt_rpow m hm)
    have h0m : (fun t : ℝ => b ^ t)^[p₀ + (m - N₀)] 0 < y m :=
      lt_trans (iter_rpow_zero_lt_one hb1 _) (hy_gt_zero_tower m hm)
    exact iter_logb_strictMonoOn hb1 _ h0m (lt_trans h0m hlog_gt) hlog_gt
  let d' : ℕ → ℝ := fun r => d (N₀ + r)
  have hd'_strictMono : StrictMono d' := strictMono_nat_of_lt_succ fun r => by
    dsimp [d']
    rw [show N₀ + (r + 1) = (N₀ + r) + 1 by omega]
    exact hd_step (N₀ + r) (Nat.le_add_right _ _)
  have hd_strictMono : StrictMonoOn d (Ici N₀) := by
    intro i hi j hj hij
    rw [mem_Ici] at hi hj
    have h := hd'_strictMono (show i - N₀ < j - N₀ by omega)
    dsimp [d'] at h
    rwa [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] at h
  -- Upper bound for `d n` via `self_rpow_orbit_le_sqrt_iter_rpow`!
  obtain ⟨X₀', hX₀'_gt, hlog_dom⟩ := exists_two_mul_logb_le_sqrt hb1
  let X₀ : ℝ := max X₀' ((y N₀) ^ 2 + 1)
  have hX₀_gt : max b 4 < X₀ := lt_of_lt_of_le hX₀'_gt (le_max_left _ _)
  have hX₀_pos : 0 < X₀ := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_right b 4) hX₀_gt)
  have hlog_dom' : ∀ X, X₀ ≤ X → 2 * logb b X ≤ √X :=
    fun X hX => hlog_dom X (le_trans (le_max_left _ _) hX)
  have hy_step_le : ∀ r : ℕ, y (N₀ + r + 1) ≤ y (N₀ + r) ^ y (N₀ + r) := by
    intro r
    have hn : N₀ ≤ N₀ + r := Nat.le_add_right _ _
    have hu1 : 1 ≤ u (N₀ + r) := by linarith [hu_ge2 _ hn]
    have hgam := Gamma_add_one_le_rpow_self hu1
    rw [← hstep (N₀ + r)] at hgam
    have hle1 : u (N₀ + r) ^ u (N₀ + r) ≤ y (N₀ + r) ^ u (N₀ + r) :=
      rpow_le_rpow (by linarith) (hu_hi _) (by linarith)
    have hle2 : y (N₀ + r) ^ u (N₀ + r) ≤ y (N₀ + r) ^ y (N₀ + r) :=
      rpow_le_rpow_of_exponent_le (by linarith [hy_ge4 _ hn]) (hu_hi _)
    exact le_trans hgam (le_trans hle1 hle2)
  have hyN₀_le_sqrt : y N₀ ≤ √X₀ := by
    rw [le_sqrt (by linarith [hy_ge4 N₀ le_rfl]) hX₀_pos.le]
    have h1 : (y N₀) ^ 2 + 1 ≤ X₀ := le_max_right _ _
    nlinarith
  have hy_orbit_bound : ∀ r : ℕ, y (N₀ + r) ≤ (fun t : ℝ => b ^ t)^[r] X₀ := by
    intro r
    have hsqrt := self_rpow_orbit_le_sqrt_iter_rpow hb hX₀_gt hlog_dom'
      (y := fun j => y (N₀ + j))
      (fun j => by linarith [hy_ge4 (N₀ + j) (Nat.le_add_right _ _)])
      (fun j => by simpa [add_assoc] using hy_step_le j)
      (by simpa using hyN₀_le_sqrt) r
    have hX_ge4 : 4 < (fun t : ℝ => b ^ t)^[r] X₀ :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right b 4) hX₀_gt)
        ((iter_rpow_strictMono_left hb hX₀_pos.le).monotone (Nat.zero_le r))
    have hsqrt_le : √((fun t : ℝ => b ^ t)^[r] X₀) ≤ (fun t : ℝ => b ^ t)^[r] X₀ := by
      rw [sqrt_le_left (by linarith)]
      nlinarith
    exact le_trans hsqrt hsqrt_le
  -- Bound `d n` above by `X₀`.
  have hd_le_X₀ : ∀ n ≥ N₀, d n ≤ X₀ := by
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsub : p₀ + (N₀ + r - N₀) = p₀ + r := by omega
    have h1 : y (N₀ + r) ≤ (fun t : ℝ => b ^ t)^[p₀ + r] X₀ :=
      le_trans (hy_orbit_bound r)
        ((iter_rpow_strictMono_left hb hX₀_pos.le).monotone (Nat.le_add_left r p₀))
    have h0y : (fun t : ℝ => b ^ t)^[p₀ + r] 0 < y (N₀ + r) := by
      rw [← hsub]
      exact lt_trans (iter_rpow_zero_lt_one hb1 _)
        (hy_gt_zero_tower (N₀ + r) (Nat.le_add_right _ _))
    have h0X : (fun t : ℝ => b ^ t)^[p₀ + r] 0 < (fun t : ℝ => b ^ t)^[p₀ + r] X₀ :=
      lt_of_lt_of_le h0y h1
    dsimp only [d]
    rw [hsub]
    have hle := (iter_logb_strictMonoOn hb1 (p₀ + r)).monotoneOn h0y h0X h1
    rwa [iter_logb_iter_rpow hb1 (p₀ + r) X₀] at hle
  -- So `d n` converges to a finite limit `D > 1`!
  have hd'_bdd : BddAbove (range d') := ⟨X₀, by
    rintro _ ⟨r, rfl⟩; exact hd_le_X₀ (N₀ + r) (Nat.le_add_right _ _)⟩
  let D : ℝ := ⨆ r, d' r
  have hd_tendsto : Tendsto d atTop (𝓝 D) := by
    have hlim : Tendsto d' atTop (𝓝 D) := tendsto_atTop_ciSup hd'_strictMono.monotone hd'_bdd
    have hlim' : Tendsto (fun r => d (r + N₀)) atTop (𝓝 D) := by
      dsimp only [d'] at hlim
      simpa only [add_comm] using hlim
    exact (tendsto_add_atTop_iff_nat N₀).1 hlim'
  have hd_lt_D : ∀ n ≥ N₀, d n < D := fun n hn =>
    lt_of_lt_of_le (hd_strictMono hn (le_trans hn (Nat.le_succ n)) (Nat.lt_succ_self n))
      (ge_of_tendsto hd_tendsto (eventually_atTop.2
        ⟨n + 1, fun m hm =>
          hd_strictMono.monotoneOn (le_trans hn (Nat.le_succ n))
            (le_trans (le_trans hn (Nat.le_succ n)) hm) hm⟩))
  have hD_gt1 : 1 < D := lt_trans (hd_gt1 N₀ le_rfl) (hd_lt_D N₀ le_rfl)
  -- Normalize `D` into `(1, b]` via `exists_tower_bracket`: `T b q < D ≤ T b (q + 1)`.
  obtain ⟨q, hq_lt, hq_le⟩ := exists_tower_bracket hb hD_gt1
  obtain ⟨N₁', hN₁'⟩ := (hd_tendsto.eventually (Ioi_mem_nhds hq_lt)).exists_forall_of_atTop
  let N : ℕ := max N₀ N₁'
  have hN_pos : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (le_max_left _ _)
  let ℓ : ℤ := (p₀ : ℤ) + (q : ℤ) - (N₀ : ℤ)
  let c : ℕ → ℝ := fun n => (logb b)^[q] (d n)
  let L : ℝ := (logb b)^[q] D
  have hc_props : ∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ b ∧
      y n = (fun t : ℝ => b ^ t)^[((n : ℤ) + ℓ).toNat] (c n) := by
    intro n hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁' ≤ n := le_trans (le_max_right _ _) hn
    have hnn : 0 ≤ (n : ℤ) + ℓ := by omega
    have hto : ((n : ℤ) + ℓ).toNat = (p₀ + (n - N₀)) + q := by omega
    have hdn_lo : (fun t : ℝ => b ^ t)^[q] 1 < d n := hN₁' n hn1
    have hdn_hi : d n < (fun t : ℝ => b ^ t)^[q + 1] 1 := lt_of_lt_of_le (hd_lt_D n hn0) hq_le
    have hdn_gt0 : (fun t : ℝ => b ^ t)^[q] 0 < d n :=
      lt_trans (iter_rpow_zero_lt_one hb1 q) hdn_lo
    have hc1 : 1 < c n := by
      have h1 := iter_logb_strictMonoOn hb1 q (iter_rpow_zero_lt_one hb1 q) hdn_gt0 hdn_lo
      rwa [iter_logb_iter_rpow hb1 q 1] at h1
    have hcb : c n ≤ b := by
      rw [iter_rpow_succ_one] at hdn_hi
      have hbg : (fun t : ℝ => b ^ t)^[q] 0 < (fun t : ℝ => b ^ t)^[q] b :=
        iter_rpow_strictMono_right hb1 q (lt_trans zero_lt_one hb1)
      have h2 := (iter_logb_strictMonoOn hb1 q hdn_gt0 hbg hdn_hi).le
      rwa [iter_logb_iter_rpow hb1 q b] at h2
    have heq : y n = (fun t : ℝ => b ^ t)^[((n : ℤ) + ℓ).toNat] (c n) := by
      rw [hto, Function.iterate_add_apply, iter_rpow_iter_logb hb1 q hdn_gt0]
      exact hy_eq_d n hn0
    exact ⟨hnn, hc1, hcb, heq⟩
  have hc_strictMono : StrictMonoOn c (Ici N) := by
    intro i hi j hj hij
    rw [mem_Ici] at hi hj
    have hi0 : N₀ ≤ i := le_trans (le_max_left _ _) hi
    have hj0 : N₀ ≤ j := le_trans (le_max_left _ _) hj
    have hi1 : N₁' ≤ i := le_trans (le_max_right _ _) hi
    have hj1 : N₁' ≤ j := le_trans (le_max_right _ _) hj
    have hdi0 : (fun t : ℝ => b ^ t)^[q] 0 < d i :=
      lt_trans (iter_rpow_zero_lt_one hb1 q) (hN₁' i hi1)
    have hdj0 : (fun t : ℝ => b ^ t)^[q] 0 < d j :=
      lt_trans (iter_rpow_zero_lt_one hb1 q) (hN₁' j hj1)
    exact iter_logb_strictMonoOn hb1 q hdi0 hdj0 (hd_strictMono hi0 hj0 hij)
  have hc_tendsto : Tendsto c atTop (𝓝 L) := by
    have hD_gt0 : (fun t : ℝ => b ^ t)^[q] 0 < D :=
      lt_trans (iter_rpow_zero_lt_one hb1 q) hq_lt
    have hcont := (iter_logb_continuousOn hb1 q).continuousAt (isOpen_Ioi.mem_nhds hD_gt0)
    exact hcont.tendsto.comp hd_tendsto
  have hc_lt_L : ∀ n ≥ N, c n < L := fun n hn =>
    lt_of_lt_of_le (hc_strictMono hn (le_trans hn (Nat.le_succ n)) (Nat.lt_succ_self n))
      (ge_of_tendsto hc_tendsto (eventually_atTop.2
        ⟨n + 1, fun m hm =>
          hc_strictMono.monotoneOn (le_trans hn (Nat.le_succ n))
            (le_trans (le_trans hn (Nat.le_succ n)) hm) hm⟩))
  -- Now prove the asymptotic ratio limit `E b m(n) L / (u n * log (u n)) → 1 / log b`!
  have hratio : Tendsto (fun n : ℕ => (fun t : ℝ => b ^ t)^[((n : ℤ) + ℓ).toNat] L /
      (u n * log (u n))) atTop (𝓝 (1 / log b)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := min (1 / 2) (δ * log b / 2)
    have hε_pos : 0 < ε := by positivity
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_delta : ε / log b < δ := by
      have h1 : ε ≤ δ * log b / 2 := min_le_right _ _
      rw [div_lt_iff₀ hlogb_pos]
      linarith
    obtain ⟨U₁, hU₁_ge, hU₁⟩ := eventually_mul_logb_le_half_rpow hb1 hε_pos
    let U₂ : ℝ := max U₁ (max (exp (1 / ε)) (max X₀ 4))
    obtain ⟨N₂, hN₂⟩ := (hu_top.eventually_ge_atTop U₂).exists_forall_of_atTop
    refine ⟨max N N₂, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
    have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hun_U₂ : U₂ ≤ u n := hN₂ n hnN₂
    have hun_U₁ : U₁ ≤ u n := le_trans (le_max_left _ _) hun_U₂
    have hun_exp : exp (1 / ε) ≤ u n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hun_U₂
    have hun_X₀ : X₀ ≤ u n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hun_U₂
    have hun_4 : 4 ≤ u n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hun_U₂
    have hun_pos : 0 < u n := by linarith
    have hlog_un_pos : 0 < log (u n) := log_pos (by linarith)
    have hden_pos : 0 < u n * log (u n) := mul_pos hun_pos hlog_un_pos
    set m : ℕ := ((n : ℤ) + ℓ).toNat
    have hm_succ : ∀ k : ℕ, (((n + k : ℕ) : ℤ) + ℓ).toNat = m + k := fun k => by
      have hnn := (hc_props n hnN).1
      omega
    -- Lower bound: `E b m L > E b m (c (n + 1)) = logb b (y (n + 1))`
    have hlo : (1 - ε) / log b ≤ (fun t : ℝ => b ^ t)^[m] L / (u n * log (u n)) := by
      have h1 : (fun t : ℝ => b ^ t)^[m] (c (n + 1)) < (fun t : ℝ => b ^ t)^[m] L :=
        iter_rpow_strictMono_right hb1 m (hc_lt_L (n + 1) (by omega))
      have hy1_eq : y (n + 1) = b ^ ((fun t : ℝ => b ^ t)^[m] (c (n + 1))) := by
        have h := (hc_props (n + 1) (by omega)).2.2.2
        rw [hm_succ 1, Function.iterate_succ_apply'] at h
        exact h
      have hEm_eq : (fun t : ℝ => b ^ t)^[m] (c (n + 1)) = logb b (y (n + 1)) := by
        rw [hy1_eq, logb_rpow hb0 hb1.ne']
      have hgam : (u n / exp 1) ^ (u n) < y (n + 1) := by
        rw [hstep n]
        exact div_exp_one_rpow_lt_Gamma_add_one (by linarith)
      have hlog_gam : (u n * log (u n) - u n) / log b < logb b (y (n + 1)) := by
        rw [logb]
        refine div_lt_div_of_pos_right ?_ hlogb_pos
        have hlt := log_lt_log (rpow_pos_of_pos (by positivity) _) hgam
        rw [log_rpow (by positivity), log_div hun_pos.ne' (exp_pos 1).ne', log_exp] at hlt
        linarith
      have hinv_log : 1 / log (u n) ≤ ε := by
        have h1' : 1 / ε ≤ log (u n) := by
          calc 1 / ε = log (exp (1 / ε)) := (log_exp _).symm
            _ ≤ log (u n) := log_le_log (exp_pos _) hun_exp
        rw [div_le_iff₀ hlog_un_pos]
        have := (div_le_iff₀ hε_pos).1 h1'
        linarith
      have hbound : (1 - ε) * (u n * log (u n)) ≤ u n * log (u n) - u n := by
        have h1' : u n ≤ ε * (u n * log (u n)) := by
          have := (div_le_iff₀ hlog_un_pos).1 hinv_log
          nlinarith
        linarith
      have hEm_gt : (1 - ε) * (u n * log (u n)) / log b ≤ (fun t : ℝ => b ^ t)^[m] L := by
        have hlt := lt_trans hlog_gam (hEm_eq ▸ h1)
        exact le_trans (div_le_div_of_nonneg_right hbound hlogb_pos.le) hlt.le
      rw [le_div_iff₀ hden_pos]
      calc (1 - ε) / log b * (u n * log (u n))
          = (1 - ε) * (u n * log (u n)) / log b := by ring
        _ ≤ (fun t : ℝ => b ^ t)^[m] L := hEm_gt
    -- Upper bound: show `y (n + k) ≤ E b k A` for all `k ≥ 1`, where
    -- `A = (1 + ε) * (u n * log (u n)) / log b`.
    let A : ℝ := (1 + ε) * (u n * log (u n)) / log b
    have hbA_eq : b ^ A = (u n) ^ ((1 + ε) * u n) := by
      rw [rpow_def_of_pos hb0, rpow_def_of_pos hun_pos]
      congr 1
      dsimp [A]
      have hlb : log b ≠ 0 := hlogb_pos.ne'
      field_simp
    let X₁ : ℝ := b ^ A
    let X₂ : ℝ := b ^ X₁
    have hX₁_eq : X₁ = (u n) ^ (u n) * (u n) ^ (ε * u n) := by
      dsimp [X₁]
      rw [hbA_eq, ← rpow_add hun_pos]
      congr 1
      ring
    have hX₁_ge_X₀ : X₀ ≤ X₁ := by
      have h1 : (u n) ^ (1 : ℝ) ≤ (u n) ^ ((1 + ε) * u n) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      rw [rpow_one] at h1
      exact le_trans hun_X₀ (by dsimp [X₁]; rw [hbA_eq]; exact h1)
    have hX₂_gt : max b 4 < X₂ := by
      have hX₁_pos : 0 < X₁ := lt_of_lt_of_le hX₀_pos hX₁_ge_X₀
      have hstep1 : X₁ < X₂ := by
        simpa [X₂] using iter_rpow_step_gt hb hX₁_pos.le 0
      exact lt_trans (lt_of_lt_of_le hX₀_gt hX₁_ge_X₀) hstep1
    have hX₂_ge_X₀ : X₀ ≤ X₂ := by
      have hX₁_pos : 0 < X₁ := lt_of_lt_of_le hX₀_pos hX₁_ge_X₀
      have hstep1 : X₁ < X₂ := by
        simpa [X₂] using iter_rpow_step_gt hb hX₁_pos.le 0
      exact le_trans hX₁_ge_X₀ hstep1.le
    have hy1_le_uu : y (n + 1) ≤ (u n) ^ (u n) := by
      rw [hstep n]
      exact Gamma_add_one_le_rpow_self (by linarith)
    have hy1_le_X₁ : y (n + 1) ≤ X₁ := by
      rw [hX₁_eq]
      have h1 : (1 : ℝ) ≤ (u n) ^ (ε * u n) :=
        one_le_rpow (by linarith) (mul_nonneg hε_pos.le hun_pos.le)
      nlinarith [rpow_pos_of_pos hun_pos (u n)]
    have hy2_le_sqrt_X₂ : y (n + 2) ≤ √X₂ := by
      have hy1_pos : 0 < y (n + 1) := by linarith [hy_ge4 (n + 1) (by omega)]
      have hy1_ge1 : 1 ≤ y (n + 1) := by linarith [hy_ge4 (n + 1) (by omega)]
      have hstep2 : y (n + 2) ≤ y (n + 1) ^ y (n + 1) := by
        have h := hy_step_le (n - N₀ + 1)
        rw [show N₀ + (n - N₀ + 1) = n + 1 by omega] at h
        exact h
      have hlogb_y1 : logb b (y (n + 1)) ≤ u n * logb b (u n) := by
        have h1 : logb b (y (n + 1)) ≤ logb b ((u n) ^ (u n)) :=
          logb_le_logb_of_le hb1 hy1_pos hy1_le_uu
        rwa [logb_rpow_eq_mul_logb_of_pos hun_pos] at h1
      have hprod_le : y (n + 1) * logb b (y (n + 1)) ≤ X₁ / 2 := by
        have hlog_nn : 0 ≤ logb b (y (n + 1)) := logb_nonneg hb1 hy1_ge1
        have hmul1 : y (n + 1) * logb b (y (n + 1)) ≤
            (u n) ^ (u n) * (u n * logb b (u n)) :=
          mul_le_mul hy1_le_uu hlogb_y1 hlog_nn (rpow_pos_of_pos hun_pos _).le
        have hmul2 : (u n) ^ (u n) * (u n * logb b (u n)) ≤
            (u n) ^ (u n) * ((1 / 2) * (u n) ^ (ε * u n)) :=
          mul_le_mul_of_nonneg_left (hU₁ (u n) hun_U₁) (rpow_pos_of_pos hun_pos _).le
        rw [hX₁_eq]
        linarith
      have hy1_rpow : y (n + 1) ^ y (n + 1) = b ^ (y (n + 1) * logb b (y (n + 1))) := by
        rw [rpow_def_of_pos hy1_pos, rpow_def_of_pos hb0, logb]
        congr 1
        have hlb : log b ≠ 0 := hlogb_pos.ne'
        field_simp
      calc y (n + 2) ≤ y (n + 1) ^ y (n + 1) := hstep2
        _ = b ^ (y (n + 1) * logb b (y (n + 1))) := hy1_rpow
        _ ≤ b ^ (X₁ / 2) := rpow_le_rpow_of_exponent_le hb1.le hprod_le
        _ = √X₂ := by
            dsimp [X₂]
            rw [sqrt_eq_rpow, ← rpow_mul hb0.le, show X₁ * (1 / 2 : ℝ) = X₁ / 2 by ring]
    have hy_all_le : ∀ k ≥ 1, y (n + k) ≤ (fun t : ℝ => b ^ t)^[k] A := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simpa [X₁] using hy1_le_X₁
      · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 2 := ⟨k - 2, by omega⟩
        have hsqrt := self_rpow_orbit_le_sqrt_iter_rpow hb hX₂_gt
          (fun X hX => hlog_dom' X (le_trans hX₂_ge_X₀ hX))
          (y := fun j => y (n + 2 + j))
          (fun j => by linarith [hy_ge4 (n + 2 + j) (by omega)])
          (fun j => by
            have h := hy_step_le (n - N₀ + 2 + j)
            rw [show N₀ + (n - N₀ + 2 + j) = n + 2 + j by omega] at h
            exact h)
          (by simpa using hy2_le_sqrt_X₂) r
        have hX₂_pos : 0 < X₂ := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_right b 4) hX₂_gt)
        have hXr_gt4 : 4 < (fun t : ℝ => b ^ t)^[r] X₂ :=
          lt_of_lt_of_le (lt_of_le_of_lt (le_max_right b 4) hX₂_gt)
            ((iter_rpow_strictMono_left hb hX₂_pos.le).monotone (Nat.zero_le r))
        have hsqrt_le : √((fun t : ℝ => b ^ t)^[r] X₂) ≤ (fun t : ℝ => b ^ t)^[r] X₂ := by
          rw [sqrt_le_left (by linarith)]
          nlinarith
        have hiter_eq : (fun t : ℝ => b ^ t)^[r] X₂ = (fun t : ℝ => b ^ t)^[r + 2] A := by
          rw [Function.iterate_add_apply]
          rfl
        have hidx_eq : n + (r + 2) = n + 2 + r := by omega
        rw [hidx_eq, ← hiter_eq]
        exact le_trans hsqrt hsqrt_le
    have hEm_c_le : ∀ k ≥ 1, (fun t : ℝ => b ^ t)^[m] (c (n + k)) ≤ A := by
      intro k hk
      have hyk := hy_all_le k hk
      have hyk_eq : y (n + k) =
          (fun t : ℝ => b ^ t)^[k] ((fun t : ℝ => b ^ t)^[m] (c (n + k))) := by
        have h := (hc_props (n + k) (by omega)).2.2.2
        rw [hm_succ k, add_comm m k, Function.iterate_add_apply] at h
        exact h
      rw [hyk_eq] at hyk
      exact (iter_rpow_strictMono_right hb1 k).le_iff_le.1 hyk
    have hEm_L_le : (fun t : ℝ => b ^ t)^[m] L ≤ A := by
      have htend : Tendsto (fun k : ℕ => (fun t : ℝ => b ^ t)^[m] (c (n + k))) atTop
          (𝓝 ((fun t : ℝ => b ^ t)^[m] L)) := by
        have hc_shift : Tendsto (fun k : ℕ => c (n + k)) atTop (𝓝 L) := by
          simpa only [add_comm] using (tendsto_add_atTop_iff_nat n).2 hc_tendsto
        exact ((iter_rpow_continuous_right hb0 m).tendsto L).comp hc_shift
      exact le_of_tendsto htend (eventually_atTop.2 ⟨1, hEm_c_le⟩)
    have hhi : (fun t : ℝ => b ^ t)^[m] L / (u n * log (u n)) ≤ (1 + ε) / log b := by
      rw [div_le_iff₀ hden_pos]
      calc (fun t : ℝ => b ^ t)^[m] L ≤ A := hEm_L_le
        _ = (1 + ε) / log b * (u n * log (u n)) := by dsimp [A]; ring
    rw [Real.dist_eq, abs_lt]
    have hdiff_lo : -(ε / log b) = (1 - ε) / log b - 1 / log b := by ring
    have hdiff_hi : ε / log b = (1 + ε) / log b - 1 / log b := by ring
    constructor <;> linarith
  exact ⟨ℓ, N, hN_pos, c, L, hc_props, hc_strictMono, hc_tendsto, hratio⟩

private lemma three_lt_of_Gamma_fixed {z : ℝ} (hz : 1 < z) (hΓz : Gamma z = z) : 3 < z := by
  by_contra hle
  push Not at hle
  by_cases hz2 : z ≤ 2
  · have h1 : Gamma z ≤ 1 := by
      have h := Gamma_add_one_le_one_of_mem_Icc (r := z - 1) (by linarith) (by linarith)
      rwa [sub_add_cancel] at h
    linarith
  · push Not at hz2
    have hz1 : 0 < z - 1 := by linarith
    have h1 : Gamma (z - 1) ≤ 1 := by
      have h := Gamma_add_one_le_one_of_mem_Icc (r := z - 2) (by linarith) (by linarith)
      rwa [show z - 2 + 1 = z - 1 by ring] at h
    have hrec : Gamma z = (z - 1) * Gamma (z - 1) := by
      simpa [sub_add_cancel] using Gamma_add_one hz1.ne'
    have hlt : Gamma z ≤ z - 1 := by nlinarith
    linarith

private lemma Gamma_div_self_strictMonoOn_Ici_three :
    StrictMonoOn (fun t : ℝ => Gamma t / t) (Ici 3) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hga : Gamma a / a = (1 - 1 / a) * Gamma (a - 1) := by
    have h := Gamma_add_one ha1.ne'
    rw [sub_add_cancel] at h
    rw [h]
    field_simp
  have hgb : Gamma b / b = (1 - 1 / b) * Gamma (b - 1) := by
    have h := Gamma_add_one hb1.ne'
    rw [sub_add_cancel] at h
    rw [h]
    field_simp
  dsimp only
  rw [hga, hgb]
  have hfac : 1 - 1 / a < 1 - 1 / b := by
    have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha0 hab
    linarith
  have hgam : Gamma (a - 1) < Gamma (b - 1) :=
    Gamma_strictMonoOn_Ici (show (2 : ℝ) ≤ a - 1 by linarith)
      (show (2 : ℝ) ≤ b - 1 by linarith) (by linarith)
  have hfac_pos : 0 < 1 - 1 / a := by
    have : 1 / a < 1 := (div_lt_one ha0).2 (by linarith)
    linarith
  have hgam_pos : 0 < Gamma (a - 1) := Gamma_pos_of_pos ha1
  exact mul_lt_mul'' hfac hgam hfac_pos.le hgam_pos.le

private lemma tendsto_iter_Gamma_atTop {z x : ℝ} (hz : 1 < z) (hΓz : Gamma z = z) (hx : z < x) :
    Tendsto (fun n : ℕ => Gamma^[n] x) atTop atTop := by
  have hz3 : 3 < z := three_lt_of_Gamma_fixed hz hΓz
  have hq : 1 < Gamma x / x := by
    have h := Gamma_div_self_strictMonoOn_Ici_three (show (3 : ℝ) ≤ z by linarith)
      (show (3 : ℝ) ≤ x by linarith) hx
    dsimp only at h
    rw [hΓz, div_self (by linarith)] at h
    exact h
  set q : ℝ := Gamma x / x
  have hge : ∀ n : ℕ, x * q ^ n ≤ Gamma^[n] x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have hqn : 1 ≤ q ^ n := one_le_pow₀ hq.le
      have hx_le : x ≤ Gamma^[n] x := le_trans (by nlinarith) ih
      have hratio : q ≤ Gamma (Gamma^[n] x) / Gamma^[n] x :=
        Gamma_div_self_strictMonoOn_Ici_three.monotoneOn
          (show (3 : ℝ) ≤ x by linarith) (show (3 : ℝ) ≤ Gamma^[n] x by linarith) hx_le
      have hgn_pos : 0 < Gamma^[n] x := by linarith
      have hstep : q * Gamma^[n] x ≤ Gamma (Gamma^[n] x) := (le_div_iff₀ hgn_pos).1 hratio
      have hmul : x * q ^ n * q ≤ q * Gamma^[n] x := by nlinarith
      linarith
  refine tendsto_atTop_mono hge ?_
  have hpow : Tendsto (fun n : ℕ => q ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  exact hpow.const_mul_atTop (by linarith)

end GammaTowerAsymptotics

/-! ### Section 4: Iterated factorials as tetrations (Theorem 8) -/

section FactorialAsTetration

private lemma iter_rpow_exp_inv_e_lt_e (n : ℕ) :
    (fun x : ℝ => (exp (1 / exp 1)) ^ x)^[n] 1 < exp 1 := by
  have hb1 : 1 < exp (1 / exp 1) := by
    calc (1 : ℝ) = exp 0 := exp_zero.symm
      _ < exp (1 / exp 1) := exp_lt_exp.2 (by positivity)
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    linarith [exp_one_gt_d9]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc (exp (1 / exp 1)) ^ ((fun x : ℝ => (exp (1 / exp 1)) ^ x)^[n] 1)
        < (exp (1 / exp 1)) ^ (exp 1) := rpow_lt_rpow_of_exponent_lt hb1 ih
      _ = exp 1 := by
          rw [← exp_mul, one_div_mul_cancel (exp_pos 1).ne']

private lemma iter_rpow_continuousOn_base (n : ℕ) :
    ContinuousOn (fun β : ℝ => (fun x : ℝ => β ^ x)^[n] 1) (Ici 1) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hne : ∀ β ∈ Ici (1 : ℝ), id β ≠ 0 ∨ 0 < (fun x : ℝ => β ^ x)^[n] 1 := fun β hβ =>
      Or.inl (lt_of_lt_of_le zero_lt_one hβ).ne'
    simpa only [Function.iterate_succ_apply', id_eq] using continuousOn_id.rpow ih hne

private lemma iter_rpow_strictMonoOn_base {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun β : ℝ => (fun x : ℝ => β ^ x)^[n] 1) (Ici 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    intro a ha b hb hab
    simp [rpow_one, hab]
  | succ m ih =>
    intro a ha b hb hab
    rw [mem_Ici] at ha hb
    dsimp only
    rw [Function.iterate_succ_apply' (fun x : ℝ => a ^ x),
      Function.iterate_succ_apply' (fun x : ℝ => b ^ x)]
    have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have h1 : (fun x : ℝ => a ^ x)^[m + 1] 1 < (fun x : ℝ => b ^ x)^[m + 1] 1 :=
      ih (Nat.succ_pos _) ha hb hab
    have hpos : 0 < (fun x : ℝ => b ^ x)^[m + 1] 1 :=
      iter_rpow_pos_of_pos (lt_trans ha0 hab) zero_lt_one (m + 1)
    have hle : a ^ ((fun x : ℝ => a ^ x)^[m + 1] 1) ≤ a ^ ((fun x : ℝ => b ^ x)^[m + 1] 1) :=
      rpow_le_rpow_of_exponent_le ha h1.le
    have hlt : a ^ ((fun x : ℝ => b ^ x)^[m + 1] 1) < b ^ ((fun x : ℝ => b ^ x)^[m + 1] 1) :=
      rpow_lt_rpow ha0.le hab hpos
    exact lt_of_le_of_lt hle hlt

private lemma iter_rpow_ge_base {β : ℝ} (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    β ≤ (fun x : ℝ => β ^ x)^[n] 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [rpow_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 : 1 ≤ (fun x : ℝ => β ^ x)^[m + 1] 1 := le_trans hβ (ih (Nat.succ_pos _))
    calc β = β ^ (1 : ℝ) := (rpow_one β).symm
      _ ≤ β ^ ((fun x : ℝ => β ^ x)^[m + 1] 1) := rpow_le_rpow_of_exponent_le hβ h1

private lemma factorial_mul_le_half_pow {M : ℕ} (hM : 6 ≤ M) :
    (M.factorial : ℝ) * (M : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) ^ M := by
  -- Equivalent to `2 * (M - 1)! ≤ M ^ (M - 2)`!
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, M = r + 6 := ⟨M - 6, by omega⟩
  have hnat : ∀ s : ℕ, 2 * (s + 5).factorial ≤ (s + 6) ^ (s + 4) := by
    intro s
    induction s with
    | zero => decide
    | succ s ih =>
      calc 2 * (s + 1 + 5).factorial = (s + 6) * (2 * (s + 5).factorial) := by
            rw [show s + 1 + 5 = (s + 5) + 1 by omega, Nat.factorial_succ]; ring
        _ ≤ (s + 6) * (s + 6) ^ (s + 4) := Nat.mul_le_mul_left _ ih
        _ = (s + 6) ^ (s + 5) := by ring
        _ ≤ (s + 1 + 6) ^ (s + 1 + 4) := Nat.pow_le_pow_left (by omega) _
  have hnat2 : 2 * (r + 6).factorial * (r + 6) ≤ (r + 6) ^ (r + 6) := by
    calc 2 * (r + 6).factorial * (r + 6)
        = (r + 6) * (r + 6) * (2 * (r + 5).factorial) := by
            rw [show r + 6 = (r + 5) + 1 by omega, Nat.factorial_succ]; ring
      _ ≤ (r + 6) * (r + 6) * (r + 6) ^ (r + 4) := Nat.mul_le_mul_left _ (hnat r)
      _ = (r + 6) ^ (r + 6) := by
            rw [show r + 6 = (r + 4) + 2 by omega]; ring
  have hreal : (2 : ℝ) * ((r + 6).factorial : ℝ) * ((r + 6 : ℕ) : ℝ) ≤
      ((r + 6 : ℕ) : ℝ) ^ (r + 6) := by
    exact_mod_cast hnat2
  linarith

private lemma two_mul_logb_le_sqrt_of_ge_six {M X : ℝ} (hM : 6 ≤ M) (hX : 4096 ≤ X) :
    2 * logb M X ≤ √X := by
  have hlogM : 1 < log M := by
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ < log M := log_lt_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hX0 : 0 < X := by linarith
  have hlog_est : log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos hX0 (1 / 4 : ℝ))
    rw [log_rpow hX0] at h1
    linarith
  have h8 : (8 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h1 : (4096 : ℝ) ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
      rpow_le_rpow (by norm_num) hX (by norm_num)
    have h4096 : (4096 : ℝ) ^ (1 / 4 : ℝ) = 8 := by
      have : (4096 : ℝ) = (8 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [this, ← rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, rpow_one]
    linarith
  have hprod : X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = √X := by
    rw [← rpow_add hX0, sqrt_eq_rpow]
    norm_num
  have hdiv : log X / log M ≤ log X := div_le_self (log_nonneg (by linarith)) hlogM.le
  rw [logb]
  calc 2 * (log X / log M) ≤ 2 * log X := by linarith
    _ ≤ 2 * (4 * X ^ (1 / 4 : ℝ)) := by linarith
    _ = 8 * X ^ (1 / 4 : ℝ) := by ring
    _ ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h8 (rpow_nonneg hX0.le _)
    _ = √X := hprod

private lemma iterate_factorial_ge_six {k : ℕ} (hk : 3 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    6 ≤ Nat.factorial^[n] k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    simp only [zero_add, Function.iterate_one]
    exact le_trans (by decide : 6 ≤ Nat.factorial 3) (Nat.factorial_le hk)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := ih (Nat.succ_pos _)
    exact le_trans h1 (Nat.self_le_factorial _)

private lemma iterate_factorial_lt_tetration {k : ℕ} (hk : 3 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.factorial^[n] k : ℕ) : ℝ) < (fun x : ℝ => ((k.factorial : ℕ) : ℝ) ^ x)^[n] 1 := by
  let M : ℕ := k.factorial
  have hM6 : 6 ≤ M := le_trans (by decide : 6 ≤ Nat.factorial 3) (Nat.factorial_le hk)
  have hM_real : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM6
  have hM_gt_exp : exp (1 / exp 1) < (M : ℝ) := by
    have h1 : exp (1 / exp 1) < exp 1 := exp_lt_exp.2 (by
      rw [div_lt_one (exp_pos 1)]; linarith [exp_one_gt_d9])
    linarith [exp_one_lt_d9]
  have hM1 : 1 < (M : ℝ) := by linarith
  have hM0 : 0 < (M : ℝ) := by linarith
  have hF1 : Nat.factorial^[1] k = M := rfl
  have hF2 : Nat.factorial^[2] k = M.factorial := rfl
  have hF3 : Nat.factorial^[3] k = M.factorial.factorial := rfl
  rcases eq_or_lt_of_le hn with rfl | hn3
  · -- Case `n = 2`: `M! < M ^ M`
    have hlt : M.factorial < M ^ M := by
      have h1 := factorial_mul_le_half_pow hM6
      have h2 : (M.factorial : ℝ) < (M : ℝ) ^ M := by
        nlinarith [show (0 : ℝ) < (M.factorial : ℝ) by positivity]
      exact_mod_cast h2
    rw [hF2]
    have hT2 : (fun x : ℝ => (M : ℝ) ^ x)^[2] 1 = (M : ℝ) ^ M := by
      simp [Function.iterate_succ_apply', rpow_one, rpow_natCast]
    rw [hT2]
    exact_mod_cast hlt
  · -- Case `n ≥ 3`: use `self_rpow_orbit_le_sqrt_iter_rpow` starting at `T 3 M`!
    let X₀ : ℝ := (fun x : ℝ => (M : ℝ) ^ x)^[3] 1
    have hX₀_eq : X₀ = (M : ℝ) ^ ((M : ℝ) ^ M) := by
      dsimp [X₀]
      rw [rpow_one, rpow_natCast]
    have hMM_ge : (46656 : ℝ) ≤ (M : ℝ) ^ M := by
      have hnat : 6 ^ 6 ≤ M ^ M :=
        le_trans (Nat.pow_le_pow_left hM6 6) (Nat.pow_le_pow_right (by omega) hM6)
      exact_mod_cast hnat
    have hX₀_ge : (4096 : ℝ) ≤ X₀ := by
      rw [hX₀_eq]
      have h1 : (M : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ ((M : ℝ) ^ M) :=
        rpow_le_rpow_of_exponent_le hM1.le (by linarith)
      have h2 : (M : ℝ) ^ (M : ℝ) ≤ (M : ℝ) ^ ((M : ℝ) ^ M) :=
        rpow_le_rpow_of_exponent_le hM1.le (by
          have hle : (M : ℝ) ≤ (M : ℝ) ^ M := by
            have : M ^ 1 ≤ M ^ M := Nat.pow_le_pow_right (by omega) (by omega)
            simpa using (by exact_mod_cast this : (M : ℝ) ^ 1 ≤ (M : ℝ) ^ M)
          exact hle)
      rw [rpow_natCast] at h2
      linarith
    have hX₀_gt : max (M : ℝ) 4 < X₀ := by
      have h1 : (M : ℝ) < (M : ℝ) ^ M := by
        have hnat : M ^ 1 < M ^ M := Nat.pow_lt_pow_right (by omega) (by omega)
        simpa using (by exact_mod_cast hnat : (M : ℝ) ^ 1 < (M : ℝ) ^ M)
      have h2 : (M : ℝ) ^ M < X₀ := by
        rw [hX₀_eq]
        have := iter_rpow_step_gt hM_gt_exp (c := (M : ℝ) ^ M) (by positivity) 0
        simpa using this
      rw [max_lt_iff]
      exact ⟨lt_trans h1 h2, by linarith⟩
    have hF3_le_sqrt : ((Nat.factorial^[3] k : ℕ) : ℝ) ≤ √X₀ := by
      rw [hF3]
      have hMf_pos : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
      have hgam : ((M.factorial.factorial : ℕ) : ℝ) ≤
          ((M.factorial : ℕ) : ℝ) ^ ((M.factorial : ℕ) : ℝ) := by
        have h1 := Gamma_add_one_le_rpow_self hMf_pos
        simpa only [Gamma_nat_eq_factorial, Nat.cast_add, Nat.cast_one] using h1
      have hlog_Mf : log (M.factorial : ℝ) ≤ (M : ℝ) * log (M : ℝ) := by
        have hle : (M.factorial : ℝ) ≤ (M : ℝ) ^ M := by
          have := factorial_mul_le_half_pow hM6
          nlinarith
        have h1 := log_le_log (by positivity) hle
        rwa [log_pow] at h1
      have hprod : (M.factorial : ℝ) * log (M.factorial : ℝ) ≤
          (1 / 2) * (M : ℝ) ^ M * log (M : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlog_Mf (by positivity : (0 : ℝ) ≤ M.factorial)
        have h2 := mul_le_mul_of_nonneg_right (factorial_mul_le_half_pow hM6) (log_pos hM1).le
        linarith
      have hpow_le : ((M.factorial : ℕ) : ℝ) ^ ((M.factorial : ℕ) : ℝ) ≤
          (M : ℝ) ^ ((M : ℝ) ^ M / 2) := by
        rw [rpow_def_of_pos (by positivity), rpow_def_of_pos hM0]
        exact exp_le_exp.2 (by linarith)
      have hsqrt_eq : (M : ℝ) ^ ((M : ℝ) ^ M / 2) = √X₀ := by
        rw [hX₀_eq, sqrt_eq_rpow, ← rpow_mul hM0.le]
        congr 1
        ring
      linarith
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 3 := ⟨n - 3, by omega⟩
    have hsqrt := self_rpow_orbit_le_sqrt_iter_rpow hM_gt_exp hX₀_gt
      (fun X hX => two_mul_logb_le_sqrt_of_ge_six hM_real (le_trans hX₀_ge hX))
      (y := fun j => ((Nat.factorial^[j + 3] k : ℕ) : ℝ))
      (fun j => by
        have h6 := iterate_factorial_ge_six hk (n := j + 3) (by omega)
        have : (6 : ℝ) ≤ ((Nat.factorial^[j + 3] k : ℕ) : ℝ) := by exact_mod_cast h6
        linarith)
      (fun j => by
        have hj : Nat.factorial^[j + 1 + 3] k = (Nat.factorial^[j + 3] k).factorial := by
          rw [show j + 1 + 3 = (j + 3) + 1 by omega, Function.iterate_succ_apply']
        rw [hj]
        have hge1 : (1 : ℝ) ≤ ((Nat.factorial^[j + 3] k : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (by
            have := iterate_factorial_ge_six hk (n := j + 3) (by omega); omega)
        simpa only [Gamma_nat_eq_factorial, Nat.cast_add, Nat.cast_one] using
          Gamma_add_one_le_rpow_self hge1)
      (by simpa using hF3_le_sqrt) r
    have hX₀_pos : 0 < X₀ := by linarith
    have hXr_gt4 : 4 < (fun x : ℝ => (M : ℝ) ^ x)^[r] X₀ :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ 4) hX₀_gt)
        ((iter_rpow_strictMono_left hM_gt_exp hX₀_pos.le).monotone (Nat.zero_le r))
    have hsqrt_lt : √((fun x : ℝ => (M : ℝ) ^ x)^[r] X₀) < (fun x : ℝ => (M : ℝ) ^ x)^[r] X₀ := by
      rw [sqrt_lt' (by linarith)]
      nlinarith
    have hiter_eq : (fun x : ℝ => (M : ℝ) ^ x)^[r] X₀ = (fun x : ℝ => (M : ℝ) ^ x)^[r + 3] 1 :=
      (Function.iterate_add_apply (fun x : ℝ => (M : ℝ) ^ x) r 3 1).symm
    rw [← hiter_eq]
    exact lt_of_le_of_lt hsqrt hsqrt_lt

end FactorialAsTetration

/-! ### Section 5: Tetrations as iterated Gamma values (Theorem 12) -/

section TetrationAsIteratedGamma

private lemma iter_Gamma_ge_fixed {z : ℝ} (hz : 1 < z) (hΓz : Gamma z = z) (n : ℕ)
    {t : ℝ} (ht : z ≤ t) : t ≤ Gamma^[n] t := by
  have hz3 : 3 < z := three_lt_of_Gamma_fixed hz hΓz
  have hstep : ∀ y : ℝ, z ≤ y → y ≤ Gamma y := fun y hy => by
    have h := Gamma_div_self_strictMonoOn_Ici_three.monotoneOn
      (show (3 : ℝ) ≤ z by linarith) (show (3 : ℝ) ≤ y by linarith) hy
    rw [hΓz, div_self (by linarith)] at h
    have hy0 : 0 < y := by linarith
    have := (le_div_iff₀ hy0).1 h
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (hstep _ (le_trans ht ih))

private lemma iter_Gamma_continuousOn_Ici {z : ℝ} (hz : 1 < z) (hΓz : Gamma z = z) (n : ℕ) :
    ContinuousOn (Gamma^[n]) (Ici z) := by
  have hz3 : 3 < z := three_lt_of_Gamma_fixed hz hΓz
  have hGamma_cont : ContinuousOn Gamma (Ici z) := fun y hy => by
    have hy0 : 0 < y := lt_of_lt_of_le (by linarith) hy
    exact (differentiableAt_Gamma fun m => by linarith).continuousAt.continuousWithinAt
  have hmaps : MapsTo Gamma (Ici z) (Ici z) := fun y hy =>
    le_trans hy (by simpa using iter_Gamma_ge_fixed hz hΓz 1 hy)
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    simpa only [Function.iterate_succ'] using hGamma_cont.comp ih (fun y hy =>
      le_trans hy (iter_Gamma_ge_fixed hz hΓz n hy))

private lemma iter_Gamma_strictMonoOn_Ici {z : ℝ} (hz : 1 < z) (hΓz : Gamma z = z) (n : ℕ) :
    StrictMonoOn (Gamma^[n]) (Ici z) := by
  have hz3 : 3 < z := three_lt_of_Gamma_fixed hz hΓz
  induction n with
  | zero => exact strictMonoOn_id
  | succ n ih =>
    intro a ha b hb hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha' : (2 : ℝ) ≤ Gamma^[n] a := by
      have := iter_Gamma_ge_fixed hz hΓz n ha
      rw [mem_Ici] at ha
      linarith
    have hb' : (2 : ℝ) ≤ Gamma^[n] b := by
      have := iter_Gamma_ge_fixed hz hΓz n hb
      rw [mem_Ici] at hb
      linarith
    exact Gamma_strictMonoOn_Ici ha' hb' (ih ha hb hab)

private lemma iter_Gamma_fixed_eq {z : ℝ} (hΓz : Gamma z = z) (n : ℕ) : Gamma^[n] z = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hΓz]

end TetrationAsIteratedGamma

/-! ### Section 6: Public theorems -/

@[expose] public section

/-- **Iterated logarithms of power towers increase to a limit.** Let $a, b$ be real numbers
with $e^{1/e} < a < b$. For $n \ge 0$ let $b \uparrow\uparrow n$ be the $n$-fold iterate of
$x \mapsto b^x$ starting at $1$ (so $b \uparrow\uparrow 0 = 1$ and $b \uparrow\uparrow 1 = b$),
and let $a_n = \log_a^{(n)}(b \uparrow\uparrow n)$ be its $n$-fold iterated base-$a$
logarithm, so that $a_0 = 1$. Then the sequence $(a_n)_{n \ge 0}$ is strictly increasing and
converges to a real number.

The paper's "increasing" is read as strictly increasing, and its finite limit as convergence
to a real number.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of
Integer Sequences 28 (2025), Article 25.2.8, Lemma 2 (`jis-2025-25.2.8-lem-2`). -/
public theorem iterate_logb_tetration_strictMono_and_converges {a b : ℝ}
    (ha : Real.exp (1 / Real.exp 1) < a) (hab : a < b) :
    StrictMono (fun n : ℕ => (Real.logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1)) ∧
      ∃ L : ℝ, Tendsto (fun n : ℕ => (Real.logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1))
        atTop (𝓝 L) :=
  iter_logb_tetration_strictMono_and_converges_aux ha hab

/-- **Normalization of power towers.** Let $a, b > e^{1/e}$ be real numbers with $a \ne b$. For
a real number $c$ and $m \ge 0$ let $E_m(b, c)$ be the $m$-fold iterate of $x \mapsto b^x$
starting at $c$ (the tower $b^{b^{\cdots^{c}}}$ with $m$ copies of $b$), and let
$a \uparrow\uparrow n$ be the $n$-fold iterate of $x \mapsto a^x$ starting at $1$. Then there
are a natural number $N$, an integer $k$ and a convergent sequence $(c_n)$ of real numbers such
that for every $n \ge N$ we have $n + k \ge 0$, $1 < c_n < b$ and
$a \uparrow\uparrow n = E_{n+k}(b, c_n)$.

The paper leaves the condition $n + k \ge 0$ implicit.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 1 (`jis-2025-25.2.8-thm-1`), quoted from the
author's earlier paper. -/
public theorem exists_tetration_eq_iterate_rpow_eventually {a b : ℝ}
    (ha : Real.exp (1 / Real.exp 1) < a) (hb : Real.exp (1 / Real.exp 1) < b) (hab : a ≠ b) :
    ∃ N : ℕ, ∃ k : ℤ, ∃ c : ℕ → ℝ, (∃ L : ℝ, Tendsto c atTop (𝓝 L)) ∧
      ∀ n ≥ N, 0 ≤ (n : ℤ) + k ∧ 1 < c n ∧ c n < b ∧
        (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[((n : ℤ) + k).toNat] (c n) :=
  exists_tetration_eq_iterate_rpow_eventually_aux ha hb hab

/-- **Power towers rewritten in another base.** Let $a, b > e^{1/e}$ be real numbers and $n > 0$
a natural number. Let $a \uparrow\uparrow n$ be the $n$-fold iterate of $x \mapsto a^x$ starting
at $1$, and $E_p(b, c)$ the $p$-fold iterate of $x \mapsto b^x$ starting at $c$. Then there are
a natural number $p$ and a real number $c$ with $1 < c \le b$ such that
$a \uparrow\uparrow n = E_p(b, c)$.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Lemma 3 (`jis-2025-25.2.8-lem-3`), quoted from the
author's earlier paper. -/
public theorem exists_tetration_eq_iterate_rpow {a b : ℝ}
    (ha : Real.exp (1 / Real.exp 1) < a) (hb : Real.exp (1 / Real.exp 1) < b) {n : ℕ}
    (hn : 0 < n) :
    ∃ p : ℕ, ∃ c ∈ Set.Ioc 1 b, (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[p] c := by
  have hy : 1 < (fun x : ℝ => a ^ x)^[n] 1 := by
    simpa using iter_rpow_strictMono_left ha zero_le_one hn
  exact exists_tower_decomp hb hy

/-- **Iterated factorials as base-$10$ power towers.** Let $k \ge 3$ be a natural number, let
$F_n(k)$ be the $n$-fold iterated factorial of $k$, viewed as a real number, and for a real
number $c$ and $m \ge 0$ let $E_m(10, c)$ be the $m$-fold iterate of $x \mapsto 10^x$ starting
at $c$. Then there are an integer $\ell$, a natural number $N > 0$, a sequence $(c_n)$ of real
numbers and a real number $L$ with the following properties: for every $n \ge N$ we have
$n + \ell \ge 0$, $1 < c_n \le 10$ and $F_n(k) = E_{n+\ell}(10, c_n)$; the sequence
$(c_n)_{n \ge N}$ is strictly increasing and converges to $L$; and
$E_{n+\ell}(10, L) / (F_n(k) \ln F_n(k)) \to 1 / \ln 10$ as $n \to \infty$.

The paper leaves the condition $n + \ell \ge 0$ implicit.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 5 (`jis-2025-25.2.8-thm-5`). -/
public theorem exists_iterate_factorial_eq_iterate_rpow_ten {k : ℕ} (hk : 3 ≤ k) :
    ∃ ℓ : ℤ, ∃ N : ℕ, 0 < N ∧ ∃ c : ℕ → ℝ, ∃ L : ℝ,
      (∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ 10 ∧
        ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
      StrictMonoOn c (Set.Ici N) ∧ Tendsto c atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] L /
          (((Nat.factorial^[n] k : ℕ) : ℝ) * Real.log ((Nat.factorial^[n] k : ℕ) : ℝ)))
        atTop (𝓝 (1 / Real.log 10)) := by
  have hb10 : exp (1 / exp 1) < (10 : ℝ) := by
    have h1 : exp (1 / exp 1) < exp 1 := exp_lt_exp.2 (by
      rw [div_lt_one (exp_pos 1)]; linarith [exp_one_gt_d9])
    linarith [exp_one_lt_d9]
  have hy_top : Tendsto (fun n : ℕ => ((Nat.factorial^[n] k : ℕ) : ℝ)) atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) ≤ ((Nat.factorial^[n] k : ℕ) : ℝ) := by
      intro n
      have hnat : n + 3 ≤ Nat.factorial^[n] k := by
        induction n with
        | zero => simpa using hk
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have h1 : n + 3 < (n + 3).factorial := by
            have h2 : 2 * (n + 3) ≤ (n + 3).factorial := by
              rw [show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ]
              have h3 : 2 ≤ (n + 2).factorial :=
                le_trans (by decide : 2 ≤ Nat.factorial 2) (Nat.factorial_le (by omega))
              nlinarith
            omega
          exact Nat.lt_of_lt_of_le h1 (Nat.factorial_le ih)
      exact_mod_cast (show n ≤ Nat.factorial^[n] k by omega)
    exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  have hstep : ∀ n : ℕ, ((Nat.factorial^[n + 1] k : ℕ) : ℝ) =
      Gamma (((Nat.factorial^[n] k : ℕ) : ℝ) + 1) := by
    intro n
    rw [Function.iterate_succ_apply', ← Gamma_nat_eq_factorial]
  exact exists_gamma_shift_orbit_eq_iterate_rpow hb10 hy_top hstep
    (fun n => by linarith) (fun n => le_rfl)

/-- **Iterated factorials as tetrations.** Let $k \ge 3$ be a natural number and $F_n(k)$ the
$n$-fold iterated factorial of $k$; for a real number $\beta$ let $\beta \uparrow\uparrow n$ be
the $n$-fold iterate of $x \mapsto \beta^x$ starting at $1$. Then there is a sequence $(b_n)$ of
real numbers such that $b_n > e^{1/e}$ and $F_n(k) = b_n \uparrow\uparrow n$ for every
$n \ge 1$, and $(b_n)$ converges to a limit $b \le k!$.

The case $n = 0$ is excluded, as the paper defines power towers only for $n \ge 1$.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 8 (`jis-2025-25.2.8-thm-8`). -/
public theorem exists_iterate_factorial_eq_tetration {k : ℕ} (hk : 3 ≤ k) :
    ∃ b : ℕ → ℝ, (∀ n ≥ 1, Real.exp (1 / Real.exp 1) < b n ∧
        ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => b n ^ x)^[n] 1) ∧
      ∃ L ≤ ((k.factorial : ℕ) : ℝ), Tendsto b atTop (𝓝 L) := by
  have he_gt1 : 1 < exp (1 / exp 1) := by
    calc (1 : ℝ) = exp 0 := exp_zero.symm
      _ < exp (1 / exp 1) := exp_lt_exp.2 (by positivity)
  have hex : ∀ n : ℕ, 1 ≤ n → ∃ β : ℝ, exp (1 / exp 1) < β ∧
      ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => β ^ x)^[n] 1 := by
    intro n hn
    let F : ℝ := ((Nat.factorial^[n] k : ℕ) : ℝ)
    have hF6 : (6 : ℝ) ≤ F := by dsimp [F]; exact_mod_cast iterate_factorial_ge_six hk hn
    have hlo : (fun x : ℝ => (exp (1 / exp 1)) ^ x)^[n] 1 < F :=
      lt_of_lt_of_le (iter_rpow_exp_inv_e_lt_e n) (by linarith [exp_one_lt_d9])
    have hhi : F ≤ (fun x : ℝ => F ^ x)^[n] 1 := iter_rpow_ge_base (by linarith) hn
    have hle : exp (1 / exp 1) ≤ F := by
      have : exp (1 / exp 1) < exp 1 := exp_lt_exp.2 (by
        rw [div_lt_one (exp_pos 1)]; linarith [exp_one_gt_d9])
      linarith [exp_one_lt_d9]
    have hcont : ContinuousOn (fun β : ℝ => (fun x : ℝ => β ^ x)^[n] 1)
        (Icc (exp (1 / exp 1)) F) :=
      (iter_rpow_continuousOn_base n).mono fun β hβ => le_trans he_gt1.le hβ.1
    obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc hle hcont ⟨hlo.le, hhi⟩
    have hβ_gt : exp (1 / exp 1) < β := lt_of_le_of_ne hβ_mem.1 fun heq => by
      rw [← heq] at hβ_eq
      linarith
    exact ⟨β, hβ_gt, hβ_eq.symm⟩
  classical
  let b : ℕ → ℝ := fun n => if h : 1 ≤ n then (hex n h).choose else 0
  have hb_spec : ∀ n ≥ 1, exp (1 / exp 1) < b n ∧
      ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => b n ^ x)^[n] 1 := fun n hn => by
    simp only [b, hn, ↓reduceDIte]
    exact (hex n hn).choose_spec
  have hb_lt_fac : ∀ n ≥ 2, b n < ((k.factorial : ℕ) : ℝ) := by
    intro n hn
    have hbn1 : 1 ≤ b n := le_trans he_gt1.le (hb_spec n (by omega)).1.le
    have hfac1 : (1 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hlt := iterate_factorial_lt_tetration hk hn
    rw [(hb_spec n (by omega)).2] at hlt
    exact (iter_rpow_strictMonoOn_base (n := n) (by omega)).lt_iff_lt hbn1 hfac1 |>.1 hlt
  have hb_inc : ∀ n ≥ 2, b n < b (n + 1) := by
    intro n hn
    have hbn1 : 1 ≤ b n := le_trans he_gt1.le (hb_spec n (by omega)).1.le
    have hbn1' : 1 ≤ b (n + 1) := le_trans he_gt1.le (hb_spec (n + 1) (by omega)).1.le
    have hFn_ge : k.factorial.factorial ≤ Nat.factorial^[n] k := by
      have haux : ∀ r : ℕ, k.factorial.factorial ≤ Nat.factorial^[r + 2] k := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [show r + 1 + 2 = (r + 2) + 1 by omega, Function.iterate_succ_apply']
          exact le_trans ih (Nat.self_le_factorial _)
      simpa [Nat.sub_add_cancel hn] using haux (n - 2)
    have hM6 : 6 ≤ k.factorial := le_trans (by decide : 6 ≤ Nat.factorial 3) (Nat.factorial_le hk)
    have hM_lt_div : ((k.factorial : ℕ) : ℝ) < ((Nat.factorial^[n] k : ℕ) : ℝ) / exp 1 := by
      have h1 : 3 * k.factorial ≤ k.factorial.factorial := by
        obtain ⟨s, hs⟩ : ∃ s : ℕ, k.factorial = s + 1 := ⟨k.factorial - 1, by omega⟩
        rw [hs, Nat.factorial_succ]
        have hs5 : 5 ≤ s := by omega
        have hsf : 3 ≤ s.factorial :=
          le_trans (by decide : 3 ≤ Nat.factorial 3) (Nat.factorial_le (by omega))
        nlinarith
      have h2 : 3 * k.factorial ≤ Nat.factorial^[n] k := le_trans h1 hFn_ge
      have h3 : (3 : ℝ) * ((k.factorial : ℕ) : ℝ) ≤ ((Nat.factorial^[n] k : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [lt_div_iff₀ (exp_pos 1)]
      have he3 : exp 1 < 3 := by linarith [exp_one_lt_d9]
      nlinarith [show (0 : ℝ) < (k.factorial : ℝ) by positivity]
    have hbn_lt_div : b n < ((Nat.factorial^[n] k : ℕ) : ℝ) / exp 1 :=
      lt_trans (hb_lt_fac n hn) hM_lt_div
    have hFn_pos : (1 : ℝ) ≤ ((Nat.factorial^[n] k : ℕ) : ℝ) := by
      exact_mod_cast (by have := iterate_factorial_ge_six hk (n := n) (by omega); omega :
        1 ≤ Nat.factorial^[n] k)
    have hT_lt : (fun x : ℝ => b n ^ x)^[n + 1] 1 < (fun x : ℝ => b (n + 1) ^ x)^[n + 1] 1 := by
      rw [Function.iterate_succ_apply', ← (hb_spec n (by omega)).2,
        ← (hb_spec (n + 1) (by omega)).2, Function.iterate_succ_apply', ← Gamma_nat_eq_factorial]
      have hpow : b n ^ ((Nat.factorial^[n] k : ℕ) : ℝ) <
          (((Nat.factorial^[n] k : ℕ) : ℝ) / exp 1) ^ ((Nat.factorial^[n] k : ℕ) : ℝ) :=
        rpow_lt_rpow (by linarith) hbn_lt_div (by linarith)
      exact lt_trans hpow (div_exp_one_rpow_lt_Gamma_add_one hFn_pos)
    exact (iter_rpow_strictMonoOn_base (n := n + 1) (by omega)).lt_iff_lt hbn1 hbn1' |>.1 hT_lt
  let b' : ℕ → ℝ := fun r => b (r + 2)
  have hb'_mono : Monotone b' := monotone_nat_of_le_succ fun r => by
    dsimp [b']
    rw [show r + 1 + 2 = (r + 2) + 1 by omega]
    exact (hb_inc (r + 2) (by omega)).le
  have hb'_bdd : BddAbove (range b') := ⟨((k.factorial : ℕ) : ℝ), by
    rintro _ ⟨r, rfl⟩; exact (hb_lt_fac (r + 2) (by omega)).le⟩
  let L : ℝ := ⨆ r, b' r
  have hL_le : L ≤ ((k.factorial : ℕ) : ℝ) := ciSup_le fun r => (hb_lt_fac (r + 2) (by omega)).le
  have hb_tendsto : Tendsto b atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 2).1 (tendsto_atTop_ciSup hb'_mono hb'_bdd)
  exact ⟨b, hb_spec, L, hL_le, hb_tendsto⟩

/-- **Iterated Gamma values as power towers.** Let $z > 1$ be a real number with
$\Gamma(z) = z$, let $b > e^{1/e}$ and $x > z$ be real numbers, let $\Gamma^n$ be the $n$-fold
iterate of $\Gamma$, and for a real number $c$ and $m \ge 0$ let $E_m(b, c)$ be the $m$-fold
iterate of $y \mapsto b^y$ starting at $c$. Then there are an integer $\ell$, a natural number
$N > 0$, a sequence $(c_n)$ of real numbers and a real number $L$ with the following
properties: for every $n \ge N$ we have $n + \ell \ge 0$, $1 < c_n \le b$ and
$\Gamma^n(x) = E_{n+\ell}(b, c_n)$; the sequence $(c_n)_{n \ge N}$ is strictly increasing and
converges to $L$; and
$E_{n+\ell}(b, L) / ((\Gamma^n(x) - 1) \ln(\Gamma^n(x) - 1)) \to 1 / \ln b$ as $n \to \infty$.

This is a corrected reading of the printed statement: $x > z$ for the printed $x \ge z$ (at
$x = z$ the orbit is constant while $E_{n+\ell}(b, c_n)$ tends to infinity); $\Gamma^n(x)$ for
the printed $\Gamma^n(k)$ ($k$ is unbound); and $c_n \le b$, the bound of the proof and of its
restatement in the proof of Theorem 12, for the printed $c_n \le 10$ (copied from Theorem 5).

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 10 (`jis-2025-25.2.8-thm-10`). -/
public theorem exists_iterate_Gamma_eq_iterate_rpow {z b x : ℝ} (hz : 1 < z)
    (hΓz : Real.Gamma z = z) (hb : Real.exp (1 / Real.exp 1) < b) (hx : z < x) :
    ∃ ℓ : ℤ, ∃ N : ℕ, 0 < N ∧ ∃ c : ℕ → ℝ, ∃ L : ℝ,
      (∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ b ∧
        Real.Gamma^[n] x = (fun y : ℝ => b ^ y)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
      StrictMonoOn c (Set.Ici N) ∧ Tendsto c atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (fun y : ℝ => b ^ y)^[((n : ℤ) + ℓ).toNat] L /
          ((Real.Gamma^[n] x - 1) * Real.log (Real.Gamma^[n] x - 1)))
        atTop (𝓝 (1 / Real.log b)) :=
  exists_gamma_shift_orbit_eq_iterate_rpow hb (tendsto_iter_Gamma_atTop hz hΓz hx)
    (fun n => by rw [Function.iterate_succ_apply', sub_add_cancel])
    (fun _ => le_rfl) (fun _ => by linarith)

/-- **Tetrations as iterated Gamma values.** Let $z > 1$ be a real number with $\Gamma(z) = z$,
and let $b > z$. Let $b \uparrow\uparrow n$ be the $n$-fold iterate of $y \mapsto b^y$ starting
at $1$, and $\Gamma^n$ the $n$-fold iterate of $\Gamma$. Then there is a convergent sequence
$(x_n)$ of real numbers, strictly decreasing from some index on, such that
$b \uparrow\uparrow n = \Gamma^n(x_n)$ for every $n \ge 1$.

The case $n = 0$ is excluded, as the paper defines power towers only for $n \ge 1$.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 12 (`jis-2025-25.2.8-thm-12`). -/
public theorem exists_tetration_eq_iterate_Gamma {z b : ℝ} (hz : 1 < z)
    (hΓz : Real.Gamma z = z) (hb : z < b) :
    ∃ x : ℕ → ℝ, (∀ n ≥ 1, (fun y : ℝ => b ^ y)^[n] 1 = Real.Gamma^[n] (x n)) ∧
      (∃ L : ℝ, Tendsto x atTop (𝓝 L)) ∧ ∃ M : ℕ, StrictAntiOn x (Set.Ici M) := by
  have hz3 : 3 < z := three_lt_of_Gamma_fixed hz hΓz
  have hbe : exp 1 ≤ b := by linarith [exp_one_lt_d9]
  have hb1 : 1 < b := by linarith
  have hex : ∀ n : ℕ, 1 ≤ n → ∃ t : ℝ, z < t ∧
      (fun y : ℝ => b ^ y)^[n] 1 = Gamma^[n] t := by
    intro n hn
    set T : ℝ := (fun y : ℝ => b ^ y)^[n] 1
    have hT_ge : b ≤ T := iter_rpow_ge_base hb1.le hn
    have hlo : Gamma^[n] z < T := by
      rw [iter_Gamma_fixed_eq hΓz n]
      linarith
    have hhi : T ≤ Gamma^[n] T := iter_Gamma_ge_fixed hz hΓz n (by linarith)
    have hcont : ContinuousOn (Gamma^[n]) (Icc z T) :=
      (iter_Gamma_continuousOn_Ici hz hΓz n).mono fun y hy => hy.1
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by linarith : z ≤ T) hcont ⟨hlo.le, hhi⟩
    have ht_gt : z < t := lt_of_le_of_ne ht_mem.1 fun heq => by
      rw [← heq] at ht_eq
      linarith
    exact ⟨t, ht_gt, ht_eq.symm⟩
  classical
  let x : ℕ → ℝ := fun n => if h : 1 ≤ n then (hex n h).choose else 0
  have hx_spec : ∀ n ≥ 1, z < x n ∧ (fun y : ℝ => b ^ y)^[n] 1 = Gamma^[n] (x n) := fun n hn => by
    simp only [x, hn, ↓reduceDIte]
    exact (hex n hn).choose_spec
  have hx_dec : ∀ n ≥ 2, x (n + 1) < x n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm_pos : 0 < m := by omega
    have hstep := iterate_rpow_succ_lt_Gamma_iterate_rpow hbe hm_pos
    rw [← iter_rpow_succ_one (m + 1), ← iter_rpow_succ_one m] at hstep
    rw [(hx_spec (m + 2) (by omega)).2, (hx_spec (m + 1) (by omega)).2,
      ← Function.iterate_succ_apply' Gamma (m + 1)] at hstep
    exact (iter_Gamma_strictMonoOn_Ici hz hΓz (m + 2)).lt_iff_lt
      (hx_spec (m + 2) (by omega)).1.le (hx_spec (m + 1) (by omega)).1.le |>.1 hstep
  let x' : ℕ → ℝ := fun r => x (r + 2)
  have hx'_strictAnti : StrictAnti x' := strictAnti_nat_of_succ_lt fun r => by
    dsimp [x']
    rw [show r + 1 + 2 = (r + 2) + 1 by omega]
    exact hx_dec (r + 2) (by omega)
  have hx_strictAnti : StrictAntiOn x (Ici 2) := by
    intro i hi j hj hij
    rw [mem_Ici] at hi hj
    have h := hx'_strictAnti (show i - 2 < j - 2 by omega)
    dsimp [x'] at h
    rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at h
  have hx'_bdd : BddBelow (range x') := ⟨z, by
    rintro _ ⟨r, rfl⟩; exact (hx_spec (r + 2) (by omega)).1.le⟩
  have hx_tendsto : Tendsto x atTop (𝓝 (⨅ r, x' r)) :=
    (tendsto_add_atTop_iff_nat 2).1 (tendsto_atTop_ciInf hx'_strictAnti.antitone hx'_bdd)
  exact ⟨x, fun n hn => (hx_spec n hn).2, ⟨_, hx_tendsto⟩, 2, hx_strictAnti⟩

end

end MetaMathlibExt



