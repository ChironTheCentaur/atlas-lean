/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceClosedLoopUnweighted

/-!
# The weighted closed-loop diagram sums (P37-H3)

`lcu_WeightedDiagramSumsNMu` is the `(1 - μ_p D̂(k))`-weighted conjunct of
`lcz_DiagramSumsNMu`, the last hypothesis of the mean-field capstone
`lcu_highDimPercolation_of_weighted`. This file reduces it to bounds on finitely many weighted
box chains, linear in `W = 1 - μ_p D̂(k)`.

* **A. The weighted contraction** (any finite site set). With a weight `ω ≥ 0` obeying
  `ω(a, c) ≤ 2 ω(a, b) + 2 ω(b, c)`, the weight on the closed loop is moved onto one line at a
  time: `∑_x ω(o, x) top(H_N^{(x)})(o) ≤ 2 T_w M₀ P^N + 2 T 2^N (X P^N + N P_w M₀ P^{N-1})`
  (`lcw_sum_top_w`), where `M₀ = S E₃`, `P = 2 S E₄ + 2 T E₃` are the unweighted constants and
  `T_w`, `P_w`, `X = 2 S E_w + 2 E₃ B_w` the weighted ones.
* **B. The weighted copy.** `P_w ≤ Q (14 S C₄ + 14 T C₃)` (`lcw_Pw_le`) from weighted three- and
  four-line chains, `Q` the bond row sum.
* **C. Convolution on `ℤ^d`.** `(f ⋆ g)^ = f̂ ĝ` (`lcw_ft_conv`) and the inversion sup bound
  `f(x) ≤ (2π)^{-d} ∫ ‖f̂‖` (`lcw_le_integral_norm_ft`), tools for the chain bounds.
* **D. The box.** The weight `ω_k(a, b) = 1 - cos k·(b - a)`, the unweighted box constants
  `T ≤ c_T`, `E ≤ κ β_d` (`lcw_box_TE`) and the final arithmetic (`lcw_arith`).
* **E. Main results.** The named `Prop` `lcw_WeightedBoxChains d K G` (the weighted chains
  `≤ G W`, the weighted bond path `≤ G β_d W`) implies `lcu_WeightedDiagramSumsNMu d K A` for
  `d ≥ 32`, `A ≥ A₁(G) = 2000 Z⁷` (`lcw_weightedDiagramSums_of_chains`), and the capstone
  `lcw_highDimPercolation_of_chains` rests on `lcw_WeightedBoxChains` alone.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. The weighted contraction on a finite site set -/

section Finite

variable {V : Type*} [Fintype V] {q : Sym2 V → ℝ} {t : V → V → ℝ} {ω : V → V → ℝ}

/-- The weighted line `ω(a, b) t(a, b)`. -/
def lcw_tw (ω t : V → V → ℝ) (a b : V) : ℝ := ω a b * t a b

section Bounds

variable (ht : ∀ a b, 0 ≤ t a b) (hsym : ∀ a b, t a b = t b a) (hq : ∀ e, 0 ≤ q e)
  (hω0 : ∀ a b, 0 ≤ ω a b) (hωt : ∀ a b c, ω a c ≤ 2 * ω a b + 2 * ω b c)
include ht hq hω0 hωt

omit hω0 hωt in
theorem lcw_F_nonneg {h : V → V → ℝ} (hh : ∀ v y, 0 ≤ h v y) (a b : V) :
    0 ≤ lcu_F q t h a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hq _) (ht _ _)) (hh _ _)

omit ht hq in
/-- **Splitting the weight at one site.** If `∑_x F_x ≤ M` and `∑_x ω(c, x) F_x ≤ M_w`, then
`∑_x ω(a, x) F_x ≤ 2 ω(a, c) M + 2 M_w`. -/
theorem lcw_split {F : V → ℝ} (hF : ∀ x, 0 ≤ F x) {c : V} {M Mw : ℝ} (hM : ∑ x, F x ≤ M)
    (hMw : ∑ x, ω c x * F x ≤ Mw) (a : V) :
    ∑ x, ω a x * F x ≤ 2 * ω a c * M + 2 * Mw := by
  calc ∑ x, ω a x * F x ≤ ∑ x, (2 * ω a c * F x + 2 * (ω c x * F x)) :=
        sum_le_sum fun x _ => by
          have := mul_le_mul_of_nonneg_right (hωt a c x) (hF x)
          linarith
    _ = 2 * ω a c * ∑ x, F x + 2 * ∑ x, ω c x * F x := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * ω a c * M + 2 * Mw := by
        have : 0 ≤ 2 * ω a c := by have := hω0 a c; positivity
        nlinarith

include hsym in
/-- **The first copy, weighted.** With `∑_x F_{h_x} ≤ M`, `∑_x ω(m, x) F_{h_x}(u, m) ≤ M_w`,
the weighted triangle `T_w` and the triangle `T`:
`∑_x ω(o, x) top(h_x)(o) ≤ 2 T_w M + 2 T M_w`. -/
theorem lcw_sum_top_w_le {T Tw M Mw : ℝ} (hM0 : 0 ≤ M) (hMw0 : 0 ≤ Mw)
    (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hTw : ∀ a, ∑ u, ∑ z, t a u * lcw_tw ω t a z * t z u ≤ Tw)
    (h : V → V → V → ℝ) (hh : ∀ x v y, 0 ≤ h x v y)
    (hM : ∀ u m, ∑ x, lcu_F q t (h x) u m ≤ M)
    (hMw : ∀ u m, ∑ x, ω m x * lcu_F q t (h x) u m ≤ Mw) (o : V) :
    ∑ x, ω o x * lzd_top q t (h x) o ≤ 2 * Tw * M + 2 * T * Mw := by
  simp only [lcu_top_eq]
  have hre : ∑ x, ω o x * ∑ u, ∑ z, t o u * t o z * t z u * lcu_F q t (h x) u z =
      ∑ u, ∑ z, t o u * t o z * t z u * ∑ x, ω o x * lcu_F q t (h x) u z := by
    simp only [Finset.mul_sum]
    refine (sum_comm).trans (sum_congr rfl fun u _ => (sum_comm).trans
      (sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring))
  rw [hre]
  have hc : ∀ u z, 0 ≤ t o u * t o z * t z u := fun u z => by
    have := ht o u; have := ht o z; have := ht z u; positivity
  calc ∑ u, ∑ z, t o u * t o z * t z u * ∑ x, ω o x * lcu_F q t (h x) u z
      ≤ ∑ u, ∑ z, t o u * t o z * t z u * (2 * ω o z * M + 2 * Mw) :=
        sum_le_sum fun u _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (lcw_split hω0 hωt (fun x => lcw_F_nonneg ht hq (hh x) u z) (hM u z)
            (hMw u z) o) (hc u z)
    _ = 2 * M * ∑ u, ∑ z, t o u * lcw_tw ω t o z * t z u +
          2 * Mw * ∑ u, ∑ z, t o u * t o z * t z u := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by unfold lcw_tw; ring
    _ ≤ 2 * M * Tw + 2 * Mw * T := by
        have e : ∑ u, ∑ z, t o u * t o z * t z u = ∑ z, ∑ u, t o z * t z u * t u o := by
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => by rw [hsym u o]; ring
        rw [e]
        exact add_le_add (mul_le_mul_of_nonneg_left (hTw o) (by positivity))
          (mul_le_mul_of_nonneg_left (hT o o) (by positivity))
    _ = 2 * Tw * M + 2 * T * Mw := by ring

omit hsym in
/-- **The weighted contraction step.** With `P`, `P_w` bounding one copy with its bond,
unweighted and with the weight `ω(b, m)` from the joining site `b` of the copy before to the
joining site `m` of this copy: if `∑_x F_{h_x} ≤ M` and `∑_x ω(m, x) F_{h_x}(u, m) ≤ M_w`, then
`∑_x ω(b, x) F_{T h_x}(a, b) ≤ 2 M P_w + 2 M_w P`. -/
theorem lcw_Fsum_T_w_le {P Pw M Mw : ℝ} (hM0 : 0 ≤ M) (hMw0 : 0 ≤ Mw)
    (hP : ∀ a b, ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m ≤ P)
    (hPw : ∀ a b, ∑ v, ∑ y, q s(a, v) * t b y *
      ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m ≤ Pw)
    (h : V → V → V → ℝ) (hh : ∀ x v y, 0 ≤ h x v y)
    (hM : ∀ u m, ∑ x, lcu_F q t (h x) u m ≤ M)
    (hMw : ∀ u m, ∑ x, ω m x * lcu_F q t (h x) u m ≤ Mw) (a b : V) :
    ∑ x, ω b x * lcu_F q t (lcz_T q t (h x)) a b ≤ 2 * M * Pw + 2 * Mw * P := by
  have hre : ∑ x, ω b x * lcu_F q t (lcz_T q t (h x)) a b =
      ∑ v, ∑ y, q s(a, v) * t b y *
        ∑ u, ∑ s, ∑ m, lcu_L t v u y s m * ∑ x, ω b x * lcu_F q t (h x) u m := by
    have := lcu_sum_swap5 (fun v y => q s(a, v) * t b y) (lcu_L t)
      (fun x u m => ω b x * lcu_F q t (h x) u m)
    rw [← this]
    refine sum_congr rfl fun x _ => ?_
    rw [lcu_F_T_eq, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun s _ => sum_congr rfl fun m _ => by ring
  rw [hre]
  have hL0 := lcu_L_nonneg ht (t := t)
  calc ∑ v, ∑ y, q s(a, v) * t b y *
        ∑ u, ∑ s, ∑ m, lcu_L t v u y s m * ∑ x, ω b x * lcu_F q t (h x) u m
      ≤ ∑ v, ∑ y, q s(a, v) * t b y *
          ∑ u, ∑ s, ∑ m, lcu_L t v u y s m * (2 * ω b m * M + 2 * Mw) := by
        refine sum_le_sum fun v _ => sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hq _) (ht _ _))
        exact sum_le_sum fun u _ => sum_le_sum fun s _ => sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (lcw_split hω0 hωt
            (fun x => lcw_F_nonneg ht hq (hh x) u m) (hM u m) (hMw u m) b) (hL0 _ _ _ _ _)
    _ = 2 * M * ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m +
          2 * Mw * ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
          sum_congr rfl fun s _ => sum_congr rfl fun m _ => by ring
    _ ≤ 2 * M * Pw + 2 * Mw * P :=
        add_le_add (mul_le_mul_of_nonneg_left (hPw a b) (by positivity))
          (mul_le_mul_of_nonneg_left (hP a b) (by positivity))

/-- **The last copy, weighted.** `∑_x ω(b, x) F_{H₀^{(x)}}(a, b) ≤ 2 S E_w + 2 E₃ B_w`, with
`E_w` the bond followed by a three-line path whose last line is weighted and `B_w` the weighted
bubble. -/
theorem lcw_Fsum_H0_w_le {S E3 Ew Bw : ℝ} (hS0 : 0 ≤ S) (hBw0 : 0 ≤ Bw)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S)
    (hE3 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E3)
    (hEw : ∀ a b, ∑ v, q s(a, v) * ∑ y, lcw_tw ω t b y * ∑ s, t v s * t s y ≤ Ew)
    (hBw : ∀ a c, ∑ x, lcw_tw ω t a x * t c x ≤ Bw) (a b : V) :
    ∑ x, ω b x * lcu_F q t (lzd_H0 t x) a b ≤ 2 * S * Ew + 2 * E3 * Bw := by
  unfold lcu_F lzd_H0
  have hre : ∑ x, ω b x * ∑ v, ∑ y, q s(a, v) * t b y * ∑ s, t v s * t s y * t s x * t y x =
      ∑ v, ∑ y, q s(a, v) * ∑ s, t v s * t s y * ∑ x, ω b x * t b y * t s x * t y x := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
  rw [hre]
  have hin : ∀ y s, ∑ x, ω b x * t b y * t s x * t y x ≤
      2 * lcw_tw ω t b y * S + 2 * t b y * Bw := by
    intro y s
    calc ∑ x, ω b x * t b y * t s x * t y x
        ≤ ∑ x, (2 * lcw_tw ω t b y * (t s x * t y x) +
            2 * t b y * (lcw_tw ω t y x * t s x)) := sum_le_sum fun x _ => by
          unfold lcw_tw
          have h1 := hωt b y x
          have h0 : 0 ≤ t b y * t s x * t y x := by
            have := ht b y; have := ht s x; have := ht y x; positivity
          have := mul_le_mul_of_nonneg_right h1 h0
          nlinarith
      _ = 2 * lcw_tw ω t b y * ∑ x, t s x * t y x + 2 * t b y * ∑ x, lcw_tw ω t y x * t s x := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * lcw_tw ω t b y * S + 2 * t b y * Bw := by
          have h0 : 0 ≤ 2 * lcw_tw ω t b y := by
            unfold lcw_tw; have := hω0 b y; have := ht b y; positivity
          have h1 : 0 ≤ 2 * t b y := by have := ht b y; positivity
          exact add_le_add (mul_le_mul_of_nonneg_left (hS s y) h0)
            (mul_le_mul_of_nonneg_left (hBw y s) h1)
  calc ∑ v, ∑ y, q s(a, v) * ∑ s, t v s * t s y * ∑ x, ω b x * t b y * t s x * t y x
      ≤ ∑ v, ∑ y, q s(a, v) * ∑ s, t v s * t s y *
          (2 * lcw_tw ω t b y * S + 2 * t b y * Bw) :=
        sum_le_sum fun v _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hin y s)
            (mul_nonneg (ht _ _) (ht _ _))) (hq _)
    _ = 2 * S * ∑ v, q s(a, v) * ∑ y, lcw_tw ω t b y * ∑ s, t v s * t s y +
          2 * Bw * ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => sum_congr rfl fun s _ => by
          ring
    _ ≤ 2 * S * Ew + 2 * Bw * E3 :=
        add_le_add (mul_le_mul_of_nonneg_left (hEw a b) (by positivity))
          (mul_le_mul_of_nonneg_left (hE3 a b) (by positivity))
    _ = 2 * S * Ew + 2 * E3 * Bw := by ring

omit hω0 hωt in
/-- `∑_x F_{H_N^{(x)}} ≤ S E₃ P^N` with `P = 2 S E₄ + 2 T E₃` (the unweighted contraction). -/
theorem lcw_Fsum_le {S T E3 E4 : ℝ} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hE3 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E3)
    (hE4 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ E4)
    (hsym : ∀ a b, t a b = t b a) (x0 : V) :
    ∀ N a b, ∑ x, lcu_F q t (lcz_H q t x N) a b ≤
      S * E3 * (2 * S * E4 + 2 * T * E3) ^ N := by
  have hE30 : 0 ≤ E3 := le_trans (sum_nonneg fun v _ => mul_nonneg (hq _) (sum_nonneg
    fun y _ => mul_nonneg (ht _ _) (sum_nonneg fun s _ => mul_nonneg (ht _ _) (ht _ _))))
    (hE3 x0 x0)
  have hE40 : 0 ≤ E4 := le_trans (sum_nonneg fun v _ => mul_nonneg (hq _) (sum_nonneg
    fun y _ => mul_nonneg (ht _ _) (sum_nonneg fun s _ => sum_nonneg fun m _ => by
      apply_rules [mul_nonneg]))) (hE4 x0 x0)
  intro N
  induction N with
  | zero =>
    intro a b
    simpa [lcz_H] using lcu_Fsum_H0_le ht hq hS0 hS hE3 a b
  | succ n ih =>
    intro a b
    have := lcu_Fsum_T_le ht hsym hq hS0 hT0 (by positivity) hS hT hE3 hE4
      (fun x => lcz_H q t x n) ih a b
    calc ∑ x, lcu_F q t (lcz_H q t x (n + 1)) a b
        = ∑ x, lcu_F q t (lcz_T q t (lcz_H q t x n)) a b := rfl
      _ ≤ _ := this
      _ = _ := by ring

/-- The weighted bound after `N` steps, `2^N (X P^N + N P_w M₀ P^{N-1})`. -/
def lcw_Mw (X P Pw M0 : ℝ) (N : ℕ) : ℝ := 2 ^ N * (X * P ^ N + N * Pw * M0 * P ^ (N - 1))

omit ht hq hω0 hωt in
theorem lcw_Mw_nonneg {X P Pw M0 : ℝ} (hX : 0 ≤ X) (hP : 0 ≤ P) (hPw : 0 ≤ Pw) (hM0 : 0 ≤ M0)
    (N : ℕ) : 0 ≤ lcw_Mw X P Pw M0 N := by
  unfold lcw_Mw; positivity

omit ht hq hω0 hωt in
theorem lcw_Mw_succ {X P Pw M0 : ℝ} (hP : 0 ≤ P) (hPw : 0 ≤ Pw) (hM0 : 0 ≤ M0)
    (N : ℕ) : 2 * (M0 * P ^ N) * Pw + 2 * lcw_Mw X P Pw M0 N * P ≤ lcw_Mw X P Pw M0 (N + 1) := by
  unfold lcw_Mw
  have h2 : (2 : ℝ) ≤ 2 ^ (N + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hA : 0 ≤ M0 * P ^ N * Pw := by positivity
  rcases N with _ | N
  · simp only [pow_zero, CharP.cast_eq_zero, zero_mul, add_zero, mul_one, zero_add,
      Nat.cast_one, one_mul, pow_one, Nat.sub_self]
    nlinarith
  · simp only [Nat.add_sub_cancel, show N + 1 + 1 - 1 = N + 1 by omega]
    have e : 2 * (M0 * P ^ (N + 1)) * Pw + 2 * (2 ^ (N + 1) * (X * P ^ (N + 1) +
        ((N + 1 : ℕ) : ℝ) * Pw * M0 * P ^ N)) * P =
        2 * (M0 * P ^ (N + 1) * Pw) + 2 ^ (N + 1 + 1) * (X * P ^ (N + 1 + 1) +
          ((N + 1 : ℕ) : ℝ) * Pw * M0 * P ^ (N + 1)) := by
      rw [pow_succ 2 (N + 1), pow_succ P (N + 1), pow_succ P N]; ring
    rw [e]
    have : 2 * (M0 * P ^ (N + 1) * Pw) ≤ 2 ^ (N + 1 + 1) * (M0 * P ^ (N + 1) * Pw) :=
      mul_le_mul_of_nonneg_right (by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (N + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    push_cast
    nlinarith

omit hω0 hωt in
theorem lcw_H_nonneg (x : V) : ∀ N v y, 0 ≤ lcz_H q t x N v y
  | 0, v, y => lzd_H0_nonneg ht x v y
  | N + 1, _, _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _)
      (sum_nonneg fun _ _ => mul_nonneg (lcw_H_nonneg x N _ _) (lcz_mid_nonneg ht _ _ _ _))

include hsym in
/-- **The weighted closed-loop diagram sums on a finite site set.** With the unweighted
constants `S, T, E₃, E₄` and `P = 2 S E₄ + 2 T E₃`, the weighted triangle `T_w`, the weighted
copy `P_w`, the weighted bond path `E_w` and the weighted bubble `B_w`:
`∑_x ω(o, x) top(H_N^{(x)})(o) ≤ 2 T_w M₀ P^N + 2 T 2^N (X P^N + N P_w M₀ P^{N-1})` with
`M₀ = S E₃` and `X = 2 S E_w + 2 E₃ B_w`. -/
theorem lcw_sum_top_w {S T E3 E4 Tw Pw Ew Bw : ℝ} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hPw0 : 0 ≤ Pw) (hEw0 : 0 ≤ Ew) (hBw0 : 0 ≤ Bw)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hE3 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E3)
    (hE4 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ E4)
    (hTw : ∀ a, ∑ u, ∑ z, t a u * lcw_tw ω t a z * t z u ≤ Tw)
    (hPw : ∀ a b, ∑ v, ∑ y, q s(a, v) * t b y *
      ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m ≤ Pw)
    (hEw : ∀ a b, ∑ v, q s(a, v) * ∑ y, lcw_tw ω t b y * ∑ s, t v s * t s y ≤ Ew)
    (hBw : ∀ a c, ∑ x, lcw_tw ω t a x * t c x ≤ Bw) (o : V) (N : ℕ) :
    ∑ x, ω o x * lzd_top q t (lcz_H q t x N) o ≤
      2 * Tw * (S * E3 * (2 * S * E4 + 2 * T * E3) ^ N) +
        2 * T * lcw_Mw (2 * S * Ew + 2 * E3 * Bw) (2 * S * E4 + 2 * T * E3) Pw (S * E3) N := by
  have hE30 : 0 ≤ E3 := le_trans (sum_nonneg fun v _ => mul_nonneg (hq _) (sum_nonneg
    fun y _ => mul_nonneg (ht _ _) (sum_nonneg fun s _ => mul_nonneg (ht _ _) (ht _ _))))
    (hE3 o o)
  have hE40 : 0 ≤ E4 := le_trans (sum_nonneg fun v _ => mul_nonneg (hq _) (sum_nonneg
    fun y _ => mul_nonneg (ht _ _) (sum_nonneg fun s _ => sum_nonneg fun m _ => by
      apply_rules [mul_nonneg]))) (hE4 o o)
  set P := 2 * S * E4 + 2 * T * E3
  set X := 2 * S * Ew + 2 * E3 * Bw
  have hP0 : 0 ≤ P := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hM := lcw_Fsum_le ht hq hS0 hT0 hS hT hE3 hE4 hsym o
  have hMw : ∀ n u m, ∑ x, ω m x * lcu_F q t (lcz_H q t x n) u m ≤
      lcw_Mw X P Pw (S * E3) n := by
    intro n
    induction n with
    | zero =>
      intro u m
      have := lcw_Fsum_H0_w_le ht hq hω0 hωt hS0 hBw0 hS hE3 hEw hBw u m
      simpa [lcz_H, lcw_Mw, X] using this
    | succ n ih =>
      intro u m
      have hP : ∀ a b, ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m ≤ P :=
        fun a b => lcu_P_le ht hsym hq hS0 hT0 hS hT hE3 hE4 a b
      have := lcw_Fsum_T_w_le ht hq hω0 hωt (by positivity)
        (lcw_Mw_nonneg hX0 hP0 hPw0 (by positivity) n) hP hPw (fun x => lcz_H q t x n)
        (fun x => lcw_H_nonneg ht hq x n) (hM n) ih u m
      exact this.trans (lcw_Mw_succ hP0 hPw0 (by positivity) n)
  exact lcw_sum_top_w_le ht hsym hq hω0 hωt (by positivity)
    (lcw_Mw_nonneg hX0 hP0 hPw0 (by positivity) N) hT hTw (fun x => lcz_H q t x N)
    (fun x => lcw_H_nonneg ht hq x N) (hM N) (hMw N) o

end Bounds

/-! ## B. The weighted copy `P_w` from weighted chains -/

section Copy

variable (ht : ∀ a b, 0 ≤ t a b) (hsym : ∀ a b, t a b = t b a)
  (hω0 : ∀ a b, 0 ≤ ω a b) (hωt : ∀ a b c, ω a c ≤ 2 * ω a b + 2 * ω b c)
  (hωs : ∀ a b, ω a b = ω b a)
include ht hω0 hωt

/-- The four-line path `v → m → s → y` with its third line weighted. -/
def lcw_P4c (ω t : V → V → ℝ) (v y : V) : ℝ := ∑ s, ∑ m, t v m * t m s * lcw_tw ω t s y

/-- The four-line path `v → m → s → y` with its second line weighted. -/
def lcw_P4b (ω t : V → V → ℝ) (v y : V) : ℝ := ∑ s, ∑ m, t v m * lcw_tw ω t m s * t s y

include hωs in
/-- Term `A` of `L` with the weight `ω(y', m)`. -/
theorem lcw_caseA {S : ℝ} (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (v y : V) :
    ∑ u, ∑ s, ∑ m, ω y m * (t v m * t m s * t s y * t y u * t s u) ≤
      2 * S * lcw_P4c ω t v y + 2 * S * lcw_P4b ω t v y := by
  have hS0 : 0 ≤ S := le_trans (sum_nonneg fun u _ => mul_nonneg (ht _ _) (ht _ _)) (hS v v)
  rw [lcu_sum3_rot]
  unfold lcw_P4c lcw_P4b
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have hX : 0 ≤ t v m * t m s * t s y := by
    have := ht v m; have := ht m s; have := ht s y; positivity
  calc ∑ u, ω y m * (t v m * t m s * t s y * t y u * t s u)
      = ω y m * (t v m * t m s * t s y) * ∑ u, t y u * t s u := by
        rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    _ ≤ ω y m * (t v m * t m s * t s y) * S :=
        mul_le_mul_of_nonneg_left (hS y s) (mul_nonneg (hω0 _ _) hX)
    _ ≤ (2 * ω y s + 2 * ω s m) * (t v m * t m s * t s y) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hωt y s m) hX) hS0
    _ = 2 * S * (t v m * t m s * lcw_tw ω t s y) + 2 * S * (t v m * lcw_tw ω t m s * t s y) := by
        unfold lcw_tw; rw [hωs y s, hωs s m]; ring

omit hωt in
include hωs in
/-- Term `B` of `L` with the weight `ω(y', m)`. -/
theorem lcw_caseB {S : ℝ} (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (v y : V) :
    ∑ u, ∑ s, ∑ m, ω y m * (t v s * t s m * t m y * t y u * t s u) ≤
      S * lcw_P4c ω t v y := by
  rw [lcu_sum3_rot]
  unfold lcw_P4c
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hX : 0 ≤ t v s * t s m * lcw_tw ω t m y := by
    unfold lcw_tw; have := ht v s; have := ht s m; have := ht m y; have := hω0 m y; positivity
  calc ∑ u, ω y m * (t v s * t s m * t m y * t y u * t s u)
      = (t v s * t s m * lcw_tw ω t m y) * ∑ u, t y u * t s u := by
        rw [mul_sum]; refine sum_congr rfl fun u _ => ?_
        unfold lcw_tw; rw [hωs y m]; ring
    _ ≤ (t v s * t s m * lcw_tw ω t m y) * S := mul_le_mul_of_nonneg_left (hS y s) hX
    _ = S * (t v s * t s m * lcw_tw ω t m y) := mul_comm _ _

omit hω0 hωt in
include hsym in
/-- Term `C` of `L` with the weight `ω(y', m)`: a weighted triangle at `(y', s)`. -/
theorem lcw_caseC {C3 : ℝ} (hC3 : ∀ a c, ∑ m, ∑ u, lcw_tw ω t a m * t m u * t u c ≤ C3)
    (v y : V) :
    ∑ u, ∑ s, ∑ m, ω y m * (t v s * t s y * t y m * t m u * t s u) ≤
      C3 * ∑ s, t v s * t s y := by
  rw [lcu_sum3_rot, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h0 : 0 ≤ t v s * t s y := mul_nonneg (ht _ _) (ht _ _)
  calc ∑ m, ∑ u, ω y m * (t v s * t s y * t y m * t m u * t s u)
      = (t v s * t s y) * ∑ m, ∑ u, lcw_tw ω t y m * t m u * t u s := by
        rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun u _ => ?_
        unfold lcw_tw; rw [hsym s u]; ring
    _ ≤ (t v s * t s y) * C3 := mul_le_mul_of_nonneg_left (hC3 y s) h0
    _ = C3 * (t v s * t s y) := mul_comm _ _

omit hω0 in
include hsym in
/-- Term `D` of `L` with the weight `ω(y', m)`: split at `u`, two weighted triangles. -/
theorem lcw_caseD {C3 : ℝ} (hC3a : ∀ a c, ∑ m, ∑ u, lcw_tw ω t a m * t m u * t u c ≤ C3)
    (hC3b : ∀ a c, ∑ m, ∑ u, t a m * lcw_tw ω t m u * t u c ≤ C3) (v y : V) :
    ∑ u, ∑ s, ∑ m, ω y m * (t v s * t s y * t y u * t s m * t m u) ≤
      4 * C3 * ∑ s, t v s * t s y := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h0 : 0 ≤ t v s * t s y := mul_nonneg (ht _ _) (ht _ _)
  calc ∑ u, ∑ m, ω y m * (t v s * t s y * t y u * t s m * t m u)
      ≤ ∑ u, ∑ m, (2 * (t v s * t s y) * (lcw_tw ω t y u * t u m * t m s) +
          2 * (t v s * t s y) * (t y u * lcw_tw ω t u m * t m s)) :=
        sum_le_sum fun u _ => sum_le_sum fun m _ => by
          have hX : 0 ≤ t v s * t s y * t y u * t s m * t m u := by
            have := ht y u; have := ht s m; have := ht m u; positivity
          have := mul_le_mul_of_nonneg_right (hωt y u m) hX
          unfold lcw_tw
          rw [hsym s m, hsym m u] at this ⊢
          nlinarith
    _ = 2 * (t v s * t s y) * ∑ u, ∑ m, lcw_tw ω t y u * t u m * t m s +
          2 * (t v s * t s y) * ∑ u, ∑ m, t y u * lcw_tw ω t u m * t m s := by
        simp only [mul_sum, ← sum_add_distrib]
    _ ≤ 2 * (t v s * t s y) * C3 + 2 * (t v s * t s y) * C3 :=
        add_le_add (mul_le_mul_of_nonneg_left (hC3a y s) (by positivity))
          (mul_le_mul_of_nonneg_left (hC3b y s) (by positivity))
    _ = 4 * C3 * (t v s * t s y) := by ring

include hsym hωs in
/-- **One copy with the weight `ω(y', m)`.** -/
theorem lcw_inner_w {S C3 : ℝ} (hS : ∀ a b, ∑ u, t a u * t b u ≤ S)
    (hC3a : ∀ a c, ∑ m, ∑ u, lcw_tw ω t a m * t m u * t u c ≤ C3)
    (hC3b : ∀ a c, ∑ m, ∑ u, t a m * lcw_tw ω t m u * t u c ≤ C3) (v y : V) :
    ∑ u, ∑ s, ∑ m, ω y m * lcu_L t v u y s m ≤
      3 * S * lcw_P4c ω t v y + 2 * S * lcw_P4b ω t v y + 5 * C3 * ∑ s, t v s * t s y := by
  unfold lcu_L
  simp only [mul_add, sum_add_distrib]
  have hA := lcw_caseA ht hω0 hωt hωs hS v y
  have hB := lcw_caseB ht hω0 hωs hS v y
  have hC := lcw_caseC ht hsym hC3a v y
  have hD := lcw_caseD ht hsym hωt hC3a hC3b v y
  linarith

include hsym hωs in
/-- **The weighted copy.** If `∑_v q{a, v} ≤ Q`, then the copy with its bond and the weight
`ω(b, m)` is at most `Q (14 S C₄ + 14 T C₃)`, with `C₃`, `C₄` the weighted three- and four-line
chains in every position needed. -/
theorem lcw_Pw_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e) {Q S T C3 C4 : ℝ}
    (hQ : ∀ a, ∑ v, q s(a, v) ≤ Q) (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hC3a : ∀ a c, ∑ m, ∑ u, lcw_tw ω t a m * t m u * t u c ≤ C3)
    (hC3b : ∀ a c, ∑ m, ∑ u, t a m * lcw_tw ω t m u * t u c ≤ C3)
    (hC3e : ∀ v b, ∑ y, lcw_tw ω t b y * ∑ s, t v s * t s y ≤ C3)
    (hC4e : ∀ v b, ∑ y, lcw_tw ω t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ C4)
    (hC4c : ∀ v b, ∑ y, t b y * lcw_P4c ω t v y ≤ C4)
    (hC4b : ∀ v b, ∑ y, t b y * lcw_P4b ω t v y ≤ C4) (a b : V) :
    ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m ≤
      Q * (14 * S * C4 + 14 * T * C3) := by
  have hC30 : 0 ≤ C3 := le_trans (sum_nonneg fun y _ => mul_nonneg (by
    unfold lcw_tw; exact mul_nonneg (hω0 _ _) (ht _ _)) (sum_nonneg fun s _ =>
      mul_nonneg (ht _ _) (ht _ _))) (hC3e a a)
  have hC40 : 0 ≤ C4 := le_trans (sum_nonneg fun y _ => mul_nonneg (by
    unfold lcw_tw; exact mul_nonneg (hω0 _ _) (ht _ _)) (sum_nonneg fun s _ =>
      sum_nonneg fun m _ => by have := ht a m; have := ht m s; have := ht s y; positivity))
      (hC4e a a)
  have hG : ∀ v, ∑ y, t b y * ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m ≤
      14 * S * C4 + 14 * T * C3 := by
    intro v
    have hpt : ∀ y, ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m ≤
        2 * ω b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m +
          2 * ∑ u, ∑ s, ∑ m, ω y m * lcu_L t v u y s m := by
      intro y
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun u _ => sum_le_sum fun s _ => sum_le_sum fun m _ => ?_
      have := mul_le_mul_of_nonneg_right (hωt b y m) (lcu_L_nonneg ht v u y s m)
      linarith
    have hin := lcu_inner_le ht hsym hS hT
    have hT3 : ∑ y, t b y * ∑ s, t v s * t s y ≤ T := by
      refine le_trans (le_of_eq ?_) (hT v b)
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun y _ => by rw [hsym b y]; ring
    calc ∑ y, t b y * ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m
        ≤ ∑ y, t b y * (2 * ω b y * (2 * S * ∑ s, ∑ m, t v m * t m s * t s y +
            2 * T * ∑ s, t v s * t s y) +
            2 * (3 * S * lcw_P4c ω t v y + 2 * S * lcw_P4b ω t v y +
              5 * C3 * ∑ s, t v s * t s y)) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (ht _ _)
          refine (hpt y).trans ?_
          have h1 := hin v y
          have hswap : ∑ s, ∑ m, t v s * t s m * t m y = ∑ s, ∑ m, t v m * t m s * t s y :=
            sum_comm
          rw [hswap] at h1
          have h2 := lcw_inner_w ht hsym hω0 hωt hωs hS hC3a hC3b v y
          have hwb : 0 ≤ 2 * ω b y := by have := hω0 b y; positivity
          have := mul_le_mul_of_nonneg_left h1 hwb
          nlinarith
      _ = 4 * S * ∑ y, lcw_tw ω t b y * ∑ s, ∑ m, t v m * t m s * t s y +
            4 * T * ∑ y, lcw_tw ω t b y * ∑ s, t v s * t s y +
            6 * S * ∑ y, t b y * lcw_P4c ω t v y + 4 * S * ∑ y, t b y * lcw_P4b ω t v y +
            10 * C3 * ∑ y, t b y * ∑ s, t v s * t s y := by
          have e : ∀ y, t b y * (2 * ω b y * (2 * S * ∑ s, ∑ m, t v m * t m s * t s y +
              2 * T * ∑ s, t v s * t s y) +
              2 * (3 * S * lcw_P4c ω t v y + 2 * S * lcw_P4b ω t v y +
                5 * C3 * ∑ s, t v s * t s y)) =
              4 * S * (lcw_tw ω t b y * ∑ s, ∑ m, t v m * t m s * t s y) +
              4 * T * (lcw_tw ω t b y * ∑ s, t v s * t s y) +
              6 * S * (t b y * lcw_P4c ω t v y) + 4 * S * (t b y * lcw_P4b ω t v y) +
              10 * C3 * (t b y * ∑ s, t v s * t s y) := fun y => by unfold lcw_tw; ring
          rw [sum_congr rfl fun y _ => e y]
          simp only [sum_add_distrib, ← mul_sum]
      _ ≤ 4 * S * C4 + 4 * T * C3 + 6 * S * C4 + 4 * S * C4 + 10 * C3 * T := by
          gcongr
          exacts [hC4e v b, hC3e v b, hC4c v b, hC4b v b]
      _ = 14 * S * C4 + 14 * T * C3 := by ring
  calc ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m
      = ∑ v, q s(a, v) * ∑ y, t b y * ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m := by
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ ≤ ∑ v, q s(a, v) * (14 * S * C4 + 14 * T * C3) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hG v) (hq _)
    _ = (∑ v, q s(a, v)) * (14 * S * C4 + 14 * T * C3) := by rw [sum_mul]
    _ ≤ Q * (14 * S * C4 + 14 * T * C3) :=
        mul_le_mul_of_nonneg_right (hQ a) (by positivity)

end Copy

end Finite

/-! ## C. Convolution on `ℤ^d` and the sup bound by Fourier inversion -/

section Conv

open MeasureTheory

variable {d : ℕ}

/-- `(f ⋆ g)(x) = ∑_a f(a) g(x - a)`. -/
def lcw_conv (f g : Site d → ℝ) (x : Site d) : ℝ := ∑' a, f a * g (x - a)

variable {f g : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f) (hg0 : ∀ x, 0 ≤ g x)
  (hgs : Summable g)

include hf0 hfs hg0 hgs in
theorem lcw_summable_conv_term (x : Site d) : Summable fun a => f a * g (x - a) :=
  (hfs.mul_right (∑' b, g b)).of_nonneg_of_le (fun _ => mul_nonneg (hf0 _) (hg0 _))
    fun a => mul_le_mul_of_nonneg_left (hgs.le_tsum (x - a) fun j _ => hg0 j) (hf0 a)

include hf0 hg0 in
theorem lcw_conv_nonneg (x : Site d) : 0 ≤ lcw_conv f g x :=
  tsum_nonneg fun _ => mul_nonneg (hf0 _) (hg0 _)

include hf0 hfs hg0 hgs in
theorem lcw_summable_conv_F :
    Summable fun w : Site d × Site d => f w.2 * g (w.1 - w.2) := by
  have hn : ∀ {h : Site d → ℝ}, (∀ x, 0 ≤ h x) → Summable h → Summable fun x => ‖h x‖ :=
    fun h0 hs => hs.congr fun x => (Real.norm_of_nonneg (h0 x)).symm
  have h := summable_mul_of_summable_norm (hn hf0 hfs) (hn hg0 hgs)
  rw [← (lcu_eqv d).summable_iff] at h
  exact h

include hf0 hfs hg0 hgs in
theorem lcw_summable_conv : Summable (lcw_conv f g) :=
  (lcw_summable_conv_F hf0 hfs hg0 hgs).prod

include hf0 hfs hg0 hgs in
/-- **`(f ⋆ g)^ = f̂ ĝ`.** -/
theorem lcw_ft_conv (k : Fin d → ℝ) : htc_ft (lcw_conv f g) k = htc_ft f k * htc_ft g k := by
  set H : Site d × Site d → ℂ := fun w => ((f w.2 * g (w.1 - w.2) : ℝ) : ℂ) * htc_e k w.1
  have hH : Summable H := by
    refine Summable.of_norm ((lcw_summable_conv_F hf0 hfs hg0 hgs).congr fun w => ?_)
    simp only [H, norm_mul, htc_norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hf0 _) (hg0 _))]
  have h1 : htc_ft (lcw_conv f g) k = ∑' x, ∑' a, H (x, a) := by
    unfold htc_ft lcw_conv
    refine tsum_congr fun x => ?_
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
  rw [h1, ← hH.tsum_prod, htc_ft, htc_ft,
    tsum_mul_tsum_of_summable_norm (htc_summable_norm_term f hf0 hfs k)
      (htc_summable_norm_term g hg0 hgs k), ← (lcu_eqv d).symm.tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [H, lcu_eqv, Equiv.coe_fn_symm_mk, add_sub_cancel_left, htc_e_add]
  push_cast; ring

theorem lcw_conv_even (hfe : ∀ x, f (-x) = f x) (hge : ∀ x, g (-x) = g x) (x : Site d) :
    lcw_conv f g (-x) = lcw_conv f g x := by
  unfold lcw_conv
  rw [← (Equiv.neg (Site d)).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Equiv.neg_apply]
  rw [hfe, show -x - -a = -(x - a) by abel, hge]

include hf0 in
/-- **The sup bound by inversion.** `f(x) ≤ (2π)^{-d} ∫ ‖f̂‖` for summable `f ≥ 0`. -/
theorem lcw_le_integral_norm_ft (hfs : Summable f) (x : Site d) :
    f x ≤ ((2 * π) ^ d)⁻¹ * ∫ l, ‖htc_ft f l‖ ∂htc_torus d := by
  have hpi : (0 : ℝ) < (2 * π) ^ d := by have := Real.pi_pos; positivity
  have h := lwm_integral_ft_e f hf0 hfs (-x)
  rw [neg_neg] at h
  have hx : f x = ((2 * π) ^ d)⁻¹ * (∫ l, htc_ft f l * htc_e l (-x) ∂htc_torus d).re := by
    rw [h]
    have : ((2 * π : ℂ)) ^ d * (f x : ℂ) = (((2 * π) ^ d * f x : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]
  rw [hx]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpi.le)
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
  refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
  simp only
  rw [norm_mul, htc_norm_e, mul_one]

include hf0 in
/-- A box sum of `f(u - a) g(c - u)` is at most `(f ⋆ g)(c - a)`. -/
theorem lcw_box_conv_le (hfs : Summable f) (hg0 : ∀ x, 0 ≤ g x) (hgs : Summable g) (n : ℕ)
    (a c : Site d) :
    ∑ u : lbc_Box d n, f (u.1 - a) * g (c - u.1) ≤ lcw_conv f g (c - a) := by
  have h := lcu_sum_le_tsum (fun z => mul_nonneg (hf0 z) (hg0 (c - a - z)))
    (lcw_summable_conv_term hf0 hfs hg0 hgs (c - a)) (lcu_val_sub_inj n a)
  simpa [sub_sub_sub_cancel_right, lcw_conv] using h

end Conv

/-! ## D. The box: the weight, the unweighted constants and the arithmetic -/

section Box

variable {d : ℕ}

theorem lcw_dot_add (k : Fin d → ℝ) (x y : Site d) :
    htc_dot k (x + y) = htc_dot k x + htc_dot k y := by
  simp only [htc_dot, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]

theorem lcw_dot_neg (k : Fin d → ℝ) (x : Site d) : htc_dot k (-x) = -htc_dot k x := by
  simp only [htc_dot, Pi.neg_apply, Int.cast_neg, mul_neg, sum_neg_distrib]

/-- The box weight `ω_k(a, b) = 1 - cos k·(b - a)`. -/
def lcw_om (k : Fin d → ℝ) (n : ℕ) (a b : lbc_Box d n) : ℝ :=
  1 - Real.cos (htc_dot k (b.1 - a.1))

theorem lcw_om_nonneg (k : Fin d → ℝ) (n : ℕ) (a b : lbc_Box d n) : 0 ≤ lcw_om k n a b :=
  sub_nonneg.2 (Real.cos_le_one _)

theorem lcw_om_symm (k : Fin d → ℝ) (n : ℕ) (a b : lbc_Box d n) :
    lcw_om k n a b = lcw_om k n b a := by
  unfold lcw_om; rw [show b.1 - a.1 = -(a.1 - b.1) by abel, lcw_dot_neg, Real.cos_neg]

theorem lcw_om_tri (k : Fin d → ℝ) (n : ℕ) (a b c : lbc_Box d n) :
    lcw_om k n a c ≤ 2 * lcw_om k n a b + 2 * lcw_om k n b c := by
  unfold lcw_om
  have h := lbf_one_sub_cos_add_le (htc_dot k (b.1 - a.1)) (htc_dot k (c.1 - b.1))
  rwa [← lcw_dot_add, show b.1 - a.1 + (c.1 - b.1) = c.1 - a.1 by abel] at h

theorem lcw_om_origin (k : Fin d → ℝ) (n : ℕ) (x : lbc_Box d n) :
    lcw_om k n (lzd_o d n) x = 1 - Real.cos (htc_dot k x.1) := by
  unfold lcw_om; congr 2; simp [lzd_o]

/-- The bond row sum on the box: `∑_v q{a, v} ≤ 2dp`. -/
theorem lcw_boxQ_sum_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (a : lbc_Box d n) :
    ∑ v, lbc_boxQ d n p s(a, v) ≤ lsb_f1 d p := by
  have h := lcu_boxQ_le n hp0 (Ψ := fun _ => 1) (fun _ => zero_le_one) a
  simp only [mul_one] at h
  refine h.trans (le_of_eq ?_)
  simp [lsb_f1]; ring

/-- **The unweighted box constants** (from the proof of `lcu_boxDiagramSums`): for `d ≥ 32`,
the box triangle is at most `c_T` and the bond followed by a four-line path at most `κ β_d`. -/
theorem lcw_box_TE (hd : 32 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) (n : ℕ) :
    (∀ a c : lbc_Box d n, ∑ m, ∑ u, lzd_t d p n a m * lzd_t d p n m u *
      lzd_t d p n u c ≤ lcu_cT) ∧
    (∀ a c : lbc_Box d n, ∑ v, lbc_boxQ d n p s(a, v) * ∑ y, lzd_t d p n c y *
      ∑ s, ∑ m, lzd_t d p n v m * lzd_t d p n m s * lzd_t d p n s y ≤
        lcu_kappa * lbc_beta d) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  set f := lcu_tau d p with hfdef
  have hf0 : ∀ x, 0 ≤ f x := lcu_tau_nonneg p
  have hf1 : ∀ x, f x ≤ 1 := lcu_tau_le_one p
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have heven : ∀ x, f (-x) = f x := lcu_tau_even p
  have hfb : ∀ x, f x ≤ lcu_delta x + p * lzs_g f x := lcu_tau_fb hp0 hp1
  have hgf := lcu_summable_pg hd0 hp0 hp
  have hgb : Summable fun x => (p * lzs_g (lcu_b f) x) ^ 2 :=
    lcu_summable_gb_sq hf0 hf1 hfs (lcu_tsum_tau_pos hd0 hp0 hp) p
  have hf2 := lcu_summable_tau_sq hd0 hp0 hp
  have hb2 : Summable fun x => lcu_b f x ^ 2 := lcu_summable_b_sq hf0 hf1 hfs
  -- the kernel
  have ht : ∀ a c : lbc_Box d n, lzd_t d p n a c = f (c.1 - a.1) := fun a c =>
    tbr_conn_sub p c.1 a.1
  set T := √(∑' x, f x ^ 2) * √(∑' x, lcu_b f x ^ 2)
  set Gf := √(∑' x, (p * lzs_g f x) ^ 2)
  set Gb := √(∑' x, (p * lzs_g (lcu_b f) x) ^ 2)
  set E := p * (1 + √(2 * d) * (Gf + Gb)) + Gb * (Gf + Gb)
  have hT : ∀ a c : lbc_Box d n, ∑ m, ∑ u, lzd_t d p n a m * lzd_t d p n m u *
      lzd_t d p n u c ≤ T := fun a c => by
    simp only [ht]; exact lcu_box_T hf0 hf1 hfs hf2 hb2 n a c
  have hE : ∀ a c : lbc_Box d n, ∑ v, lbc_boxQ d n p s(a, v) * ∑ y, lzd_t d p n c y *
      ∑ s, ∑ m, lzd_t d p n v m * lzd_t d p n m s * lzd_t d p n s y ≤ E := fun a c => by
    simp only [ht]; exact lcu_box_E hf0 hf1 hfs heven hp0 hfb hgf hgb n a c
  -- the constants
  set β := lbc_beta d
  have hβ0 : 0 ≤ β := lbc_beta_nonneg hd0
  have hβge : 1 / (8 * d) ≤ β := lwm_beta_ge (by omega)
  have hdβ : 1 / (d : ℝ) ≤ 8 * β := by
    have : 1 / (d : ℝ) = 8 * (1 / (8 * d)) := by field_simp
    rw [this]; linarith
  set sβ := √β
  have hs0 : 0 ≤ sβ := Real.sqrt_nonneg _
  have hss : sβ ^ 2 = β := Real.sq_sqrt hβ0
  have hpd : p ≤ 1 / d := by
    have : 2 * d * p ≤ 2 := h1
    rw [le_div_iff₀ hdR]; nlinarith
  have hp8 : p ≤ 8 * sβ ^ 2 := by rw [hss]; linarith
  have hpr : p * √(2 * d) ≤ 4 * sβ := by
    have hsq : (p * √(2 * d)) ^ 2 ≤ (4 * sβ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, hss]
      have : p ^ 2 * (2 * d) ≤ 2 / d := by
        have hp2 : p ^ 2 ≤ (1 / d) ^ 2 := pow_le_pow_left₀ hp0 hpd 2
        calc p ^ 2 * (2 * d) ≤ (1 / d) ^ 2 * (2 * d) :=
              mul_le_mul_of_nonneg_right hp2 (by positivity)
          _ = 2 / d := by field_simp
      have : 2 / (d : ℝ) ≤ 16 * β := by
        have : 2 / (d : ℝ) = 2 * (1 / d) := by ring
        rw [this]; linarith
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hGf : Gf ≤ 16 * sβ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hss]
    have := lcu_Gf_le (by omega) hp0 hp h1 h2
    linarith
  have hGb : Gb ≤ lcu_cb * sβ := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg lcu_cb_nonneg hs0, ?_⟩
    rw [mul_pow, hss, lcu_cb, Real.sq_sqrt (by have := lsb_C_pos 1 4; positivity)]
    have h := lcu_Gb_le hd hp0 hp h1 h2
    have hC := (lsb_C_pos 1 4).le
    have : 16384 * lsb_C 1 4 / d = 16384 * lsb_C 1 4 * (1 / d) := by ring
    rw [this] at h
    nlinarith
  have hE0 : E ≤ lcu_kappa * β := by
    rw [← hss]
    exact lcu_E_le_kappa hs0 hp8 hpr (Real.sqrt_nonneg _) hGf (Real.sqrt_nonneg _) hGb
  have hTc : T ≤ lcu_cT := by
    have hN := lcu_Nf_le hd0 hp0 hp
    have hG := lcu_Gf_le (by omega) hp0 hp h1 h2
    have hβm := lcu_beta_le (d := d) (by omega)
    refine mul_le_mul (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_le_sqrt (lcu_Nb_le hd hp0 hp h2)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨fun a c => (hT a c).trans hTc, fun a c => (hE a c).trans hE0⟩

/-- **The arithmetic of the weighted bound.** With every constant at most `Z ≥ 1` and
`β ≤ Z`, the right side of `lcw_sum_top_w` is at most `(2000 Z⁷ β)^{max(N,1)} W`. -/
theorem lcw_arith {Z β W : ℝ} (hZ : 1 ≤ Z) (hβ0 : 0 ≤ β) (hβ : β ≤ Z) (hW : 0 ≤ W) (N : ℕ) :
    2 * (Z * W) * (Z * (Z * β) * (2 * Z * (Z * β) + 2 * Z * (Z * β)) ^ N) +
        2 * Z * lcw_Mw (2 * Z * (Z * β * W) + 2 * (Z * β) * (Z * W))
          (2 * Z * (Z * β) + 2 * Z * (Z * β)) (56 * Z ^ 2 * W) (Z * (Z * β)) N ≤
      (2000 * Z ^ 7 * β) ^ max N 1 * W := by
  have hZ0 : 0 ≤ Z := by linarith
  have e1 : 2 * Z * (Z * β) + 2 * Z * (Z * β) = 4 * Z ^ 2 * β := by ring
  rw [e1]
  unfold lcw_Mw
  have hZ5 : Z ^ 5 ≤ Z ^ 6 := pow_le_pow_right₀ hZ (by norm_num)
  have hZ6 : Z ^ 6 ≤ Z ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
  have hZ3 : Z ^ 3 ≤ Z ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
  rcases N with _ | m
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, one_mul,
      max_eq_right zero_le_one, pow_one]
    have h : 2 * (Z * W) * (Z * (Z * β)) + 2 * Z * (2 * Z * (Z * β * W) + 2 * (Z * β) * (Z * W)) =
        10 * Z ^ 3 * (β * W) := by ring
    rw [h, show 2000 * Z ^ 7 * β * W = 2000 * Z ^ 7 * (β * W) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hβ0 hW)
    have : 0 ≤ Z ^ 7 := by positivity
    linarith
  · rw [max_eq_left (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
    set R := (4 * Z ^ 2) ^ m
    set Y := β ^ m
    set s : ℝ := 2 ^ m
    have hR0 : 0 ≤ R := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
    have hP1 : (4 * Z ^ 2 * β) ^ (m + 1) = 4 * Z ^ 2 * β * (R * Y) := by
      rw [pow_succ, mul_pow]; ring
    have hP0 : (4 * Z ^ 2 * β) ^ m = R * Y := mul_pow _ _ _
    have h2 : (2 : ℝ) ^ (m + 1) = 2 * s := by rw [pow_succ]; ring
    have hm : ((m + 1 : ℕ) : ℝ) ≤ 2 * s := by
      have : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast this
      simp only [Nat.cast_pow, Nat.cast_ofNat] at this
      linarith
    have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hRHS : (2000 * Z ^ 7 * β) ^ (m + 1) * W =
        2000 * Z ^ 7 * (β * W * Y * (2000 * Z ^ 7) ^ m) := by
      rw [pow_succ, mul_pow (2000 * Z ^ 7) β m]; ring
    rw [hP1, hP0, h2, hRHS]
    have hLHS : 2 * (Z * W) * (Z * (Z * β) * (4 * Z ^ 2 * β * (R * Y))) +
        2 * Z * (2 * s * ((2 * Z * (Z * β * W) + 2 * (Z * β) * (Z * W)) *
          (4 * Z ^ 2 * β * (R * Y)) + ((m + 1 : ℕ) : ℝ) * (56 * Z ^ 2 * W) * (Z * (Z * β)) *
            (R * Y))) =
        (β * W * Y * R) * (8 * Z ^ 5 * β + 64 * Z ^ 5 * s * β +
          224 * Z ^ 5 * s * ((m + 1 : ℕ) : ℝ)) := by ring
    rw [hLHS]
    have hB : 8 * Z ^ 5 * β + 64 * Z ^ 5 * s * β + 224 * Z ^ 5 * s * ((m + 1 : ℕ) : ℝ) ≤
        968 * Z ^ 6 * (s * s) := by
      have hZ50 : 0 ≤ Z ^ 5 := by positivity
      have a1 : Z ^ 5 * β ≤ Z ^ 6 := by
        calc Z ^ 5 * β ≤ Z ^ 5 * Z := mul_le_mul_of_nonneg_left hβ hZ50
          _ = Z ^ 6 := by ring
      have a2 : Z ^ 5 * s * β ≤ Z ^ 6 * (s * s) := by
        calc Z ^ 5 * s * β = Z ^ 5 * β * s := by ring
          _ ≤ Z ^ 6 * s := mul_le_mul_of_nonneg_right a1 (by linarith)
          _ ≤ Z ^ 6 * (s * s) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      have a3 : Z ^ 5 * s * ((m + 1 : ℕ) : ℝ) ≤ 2 * (Z ^ 6 * (s * s)) := by
        calc Z ^ 5 * s * ((m + 1 : ℕ) : ℝ) ≤ Z ^ 5 * s * (2 * s) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = 2 * (Z ^ 5 * (s * s)) := by ring
          _ ≤ 2 * (Z ^ 6 * (s * s)) := by gcongr
      have a4 : Z ^ 6 ≤ Z ^ 6 * (s * s) := le_mul_of_one_le_right (by positivity) (by nlinarith)
      nlinarith
    have hK : R * (s * s) ≤ (2000 * Z ^ 7) ^ m := by
      have : R * (s * s) = (16 * Z ^ 2) ^ m := by
        simp only [R, s]; rw [← mul_pow, ← mul_pow]; ring_nf
      rw [this]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : Z ^ 2 ≤ Z ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
      have : 0 ≤ Z ^ 7 := by positivity
      linarith
    have hX : 0 ≤ β * W * Y := by positivity
    calc β * W * Y * R * (8 * Z ^ 5 * β + 64 * Z ^ 5 * s * β +
          224 * Z ^ 5 * s * ((m + 1 : ℕ) : ℝ))
        ≤ β * W * Y * R * (968 * Z ^ 6 * (s * s)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 968 * Z ^ 6 * (β * W * Y * (R * (s * s))) := by ring
      _ ≤ 968 * Z ^ 6 * (β * W * Y * (2000 * Z ^ 7) ^ m) := by gcongr
      _ ≤ 2000 * Z ^ 7 * (β * W * Y * (2000 * Z ^ 7) ^ m) := by
          gcongr; linarith

end Box

/-! ## E. The weighted diagram sums from the weighted box chain bounds -/

section Main

variable {d : ℕ}

/-- **Named `Prop`: the weighted box chain bounds (P37-H4).** Under the two-sided bootstrap
hypothesis, on every box and for every `k`, with `t = τ_p` on `Λ_n`, `ω(a, b) = 1 - cos k·(b - a)`
and `W = 1 - μ_p D̂(k)`: the weighted triangle `T_w`, bubble `B_w`, three-line chains `C₃` (weight
on the first, second, or last line seen from the free end), four-line chains `C₄` (weight on
the last, third or second line) are at most `G W`, and the weighted bond path `E_w` is at most
`G β_d W`. Not proved here. -/
def lcw_WeightedBoxChains (d : ℕ) (K G : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ (n : ℕ) (k : Fin d → ℝ),
      (∀ a, ∑ u, ∑ z, lzd_t d p n a u * lcw_tw (lcw_om k n) (lzd_t d p n) a z *
        lzd_t d p n z u ≤ G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ a c, ∑ x, lcw_tw (lcw_om k n) (lzd_t d p n) a x * lzd_t d p n c x ≤
        G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ a c, ∑ m, ∑ u, lcw_tw (lcw_om k n) (lzd_t d p n) a m * lzd_t d p n m u *
        lzd_t d p n u c ≤ G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ a c, ∑ m, ∑ u, lzd_t d p n a m * lcw_tw (lcw_om k n) (lzd_t d p n) m u *
        lzd_t d p n u c ≤ G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ v b, ∑ y, lcw_tw (lcw_om k n) (lzd_t d p n) b y *
        ∑ s, lzd_t d p n v s * lzd_t d p n s y ≤ G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ v b, ∑ y, lcw_tw (lcw_om k n) (lzd_t d p n) b y *
        ∑ s, ∑ m, lzd_t d p n v m * lzd_t d p n m s * lzd_t d p n s y ≤
          G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ v b, ∑ y, lzd_t d p n b y * lcw_P4c (lcw_om k n) (lzd_t d p n) v y ≤
        G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ v b, ∑ y, lzd_t d p n b y * lcw_P4b (lcw_om k n) (lzd_t d p n) v y ≤
        G * (1 - lsb_mu d p * htc_Dhat k)) ∧
      (∀ a b, ∑ v, lbc_boxQ d n p s(a, v) * ∑ y, lcw_tw (lcw_om k n) (lzd_t d p n) b y *
        ∑ s, lzd_t d p n v s * lzd_t d p n s y ≤
          G * lbc_beta d * (1 - lsb_mu d p * htc_Dhat k))

/-- The single constant `Z = max(1, G, c_T, κ, C_{1,2} + C_{1,3})`. -/
def lcw_Z (G : ℝ) : ℝ := max (max 1 G) (max lcu_cT (max lcu_kappa (lsb_C 1 2 + lsb_C 1 3)))

/-- **The constant of the weighted diagram sums**: `A₁(G) = 2000 Z⁷`. -/
def lcw_A1 (G : ℝ) : ℝ := 2000 * lcw_Z G ^ 7

theorem lcw_one_le_Z (G : ℝ) : 1 ≤ lcw_Z G := le_trans (le_max_left _ _) (le_max_left _ _)

/-- **The weighted closed-loop diagram sums from the weighted box chain bounds.** For `d ≥ 32`
and `A ≥ A₁(G)`, `lcw_WeightedBoxChains d K G` implies `lcu_WeightedDiagramSumsNMu d K A`. -/
theorem lcw_weightedDiagramSums_of_chains (hd : 32 ≤ d) {K G A : ℝ}
    (hC : lcw_WeightedBoxChains d K G) (hA : lcw_A1 G ≤ A) :
    lcu_WeightedDiagramSumsNMu d K A := by
  intro p hp0 hp h1 h2 h3 n N k
  obtain ⟨hTw, hBw, hC3a, hC3b, hC3e, hC4e, hC4c, hC4b, hEw⟩ := hC p hp0 hp h1 h2 h3 n k
  obtain ⟨hT, hE⟩ := lcw_box_TE hd hp0 hp h1 h2 n
  have hd0 : 0 < d := by omega
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  set t := lzd_t d p n
  set ω := lcw_om k n
  set q := lbc_boxQ d n p
  set β := lbc_beta d
  set W := 1 - lsb_mu d p * htc_Dhat k
  set Z := lcw_Z G
  have ht : ∀ a b, 0 ≤ t a b := lzd_t_nonneg p n
  have hsym : ∀ a b, t a b = t b a := fun a c => htc_conn_comm p a.1 c.1
  have hq : ∀ e, 0 ≤ q e := lcu_boxQ_nonneg n hp0
  have hdiag : ∀ a, t a a = 1 := fun a => tri_conn_self hp1 a.1
  have hω0 : ∀ a b, 0 ≤ ω a b := lcw_om_nonneg k n
  have hωt : ∀ a b c, ω a c ≤ 2 * ω a b + 2 * ω b c := lcw_om_tri k n
  have hωs : ∀ a b, ω a b = ω b a := lcw_om_symm k n
  obtain ⟨hμ0, hμ⟩ := lsb_mu_facts hd0 hp0 hp
  have hμ1 : lsb_mu d p < 1 := by
    have := tri_one_le_chi hd0 hp0 hp
    have : 0 < 1 / tri_chi d p := by positivity
    linarith
  have hW0 : 0 ≤ W := (lwm_den_pos hμ0 hμ1 hd0 k).le
  have hβ0 : 0 ≤ β := lbc_beta_nonneg hd0
  have hZ1 : 1 ≤ Z := lcw_one_le_Z G
  have hZ0 : 0 ≤ Z := by linarith
  have hGZ : G ≤ Z := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcT : lcu_cT ≤ Z := le_trans (le_max_left _ _) (le_max_right _ _)
  have hκ : lcu_kappa ≤ Z :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hB0 : lsb_C 1 2 + lsb_C 1 3 ≤ Z :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hβZ : β ≤ Z := (lcu_beta_le (by omega)).trans hB0
  have hGW : G * W ≤ Z * W := mul_le_mul_of_nonneg_right hGZ hW0
  have hGβW : G * β * W ≤ Z * β * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGZ hβ0) hW0
  -- the unweighted constants, all at most `Z` (resp. `Z β`)
  have hT' : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ Z := fun a b => (hT a b).trans hcT
  have hS' : ∀ a b, ∑ u, t a u * t b u ≤ Z := lcu_S_of_T ht hsym hdiag hT'
  have hE4' : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ Z * β :=
    fun a b => (hE a b).trans (mul_le_mul_of_nonneg_right hκ hβ0)
  have hE3' := lcu_E3_of_E4 ht hq hdiag hE4'
  -- the weighted constants
  have hQ : ∀ a, ∑ v, q s(a, v) ≤ 2 := fun a => (lcw_boxQ_sum_le n hp0 a).trans h1
  have hPw := lcw_Pw_le ht hsym hω0 hωt hωs hq hQ hZ0 hZ0 hS' hT'
    (fun a c => (hC3a a c).trans hGW) (fun a c => (hC3b a c).trans hGW)
    (fun a c => (hC3e a c).trans hGW) (fun a c => (hC4e a c).trans hGW)
    (fun a c => (hC4c a c).trans hGW) (fun a c => (hC4b a c).trans hGW)
  have hPw' : ∀ a b, ∑ v, ∑ y, q s(a, v) * t b y *
      ∑ u, ∑ s, ∑ m, ω b m * lcu_L t v u y s m ≤ 56 * Z ^ 2 * W := fun a b =>
    (hPw a b).trans (le_of_eq (by ring))
  have hmain := lcw_sum_top_w ht hsym hq hω0 hωt hZ0 hZ0 (by positivity) (by positivity)
    (by positivity) hS' hT' hE3' hE4' (fun a => (hTw a).trans hGW) hPw'
    (fun a b => (hEw a b).trans hGβW) (fun a c => (hBw a c).trans hGW) (lzd_o d n) N
  have harith := lcw_arith hZ1 hβ0 hβZ hW0 N
  have hpow : (2000 * Z ^ 7 * β) ^ max N 1 * W ≤ (A * β) ^ max N 1 * W :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hZ0 7)) hβ0)
      (mul_le_mul_of_nonneg_right hA hβ0) _) hW0
  simp only [← lcw_om_origin k n]
  exact (hmain.trans harith).trans hpow

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from the
weighted box chain bounds alone** (re-wired `lcu_highDimPercolation_of_weighted`): with
`K ≥ 8000` and `lcw_WeightedBoxChains d K G` for all large `d`, take
`A = max(288 + 256 K Q, A₀, A₁(G))`. -/
theorem lcw_highDimPercolation_of_chains {K G : ℝ} (hK : 8000 ≤ K) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lcw_WeightedBoxChains d K G) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lcu_highDimPercolation_of_weighted (A := max (max (288 + 256 * K * lwm_Q) lcu_A0) (lcw_A1 G))
    hK (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _)) (d₀ := max d₀ 32) fun d hd =>
      lcw_weightedDiagramSums_of_chains (le_trans (le_max_right _ _) hd)
        (h d (le_trans (le_max_left _ _) hd)) (le_max_right _ _)

end Main

end StatMech.Percolation
