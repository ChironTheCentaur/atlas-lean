/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceClosedLoopZd

/-!
# The unweighted closed-loop diagram sums (P37-H2)

`LaceClosedLoopZd.lean` (P37-H1) re-states the `N`-step diagram `Prop` with the closed-loop
middle kernel `lcz_mid` as `lcz_DiagramSumsNMu`. This file proves its unweighted half:
`∑_x top(H_N^{(x)})(0) ≤ (A β_d)^{N+1}` on every box, for `d ≥ 32` and `A ≥ lcu_A0`, under the
bootstrap hypotheses `2dp ≤ 2`, `f₂^{abs}(p) ≤ 8` (`lcu_boxDiagramSums`).

## The contraction (any finite site set)

For a kernel `h` put `F_h(a, b) = ∑_{v, y} q{a, v} t(b, y) h(v, y)`: the rest of the diagram from
one copy on, seen from the bond end `a` and the joining site `b` of the copy before. Every product
of `lcz_mid4` ends in `t(m, y)`, so `T h (w, y') = ∑_{u, s, m} L(w, u, y', s, m) F_h(u, m)`
(`lcu_T_eq`). In each of the four products `L` both `u` and `m` lie on a closed loop, so after
`F_h ≤ M` a copy is the bond, a path of at most four lines, and a bubble or a triangle
(`lcu_caseA` … `lcu_caseD`). With `T` the triangle and `E` the bond followed by a four-line path,
uniformly in the end points, and `t(c, c) = 1`:
`∑_x top(H_N^{(x)})(o) ≤ T² E (4 T E)^N` (`lcu_sum_top_le_TE`). On P37-D's bridged kernel
`lzd_mid` this step is impossible: its second term leaves `u` on the single line `t(m, u)`, and
P37-G3e (`lgn_not_diagramSumsNMu`) shows that kernel's sums are `≥ p⁴ χ(p)`.

## The box constants from `ℤ^d`

With `b = τ * τ` (`lcu_b`) and `g_F(x) = ∑_j F(x - e_j)`:
* `T ≤ ‖τ‖₂ ‖b‖₂` (`lcu_box_T`, Cauchy–Schwarz after one convolution);
* the first bond `τ ≤ δ + p g_τ` gives `b ≤ δ + p g_τ + p g_b` (`lcu_b_le_three`), so
  `E ≤ p (1 + (2d)^{1/2} (‖p g_τ‖₂ + ‖p g_b‖₂)) + ‖p g_b‖₂ (‖p g_τ‖₂ + ‖p g_b‖₂)` (`lcu_box_E`);
* `‖p g_τ‖₂² ≤ 256 β_d`, `‖τ‖₂² ≤ 1 + 256 β_d` (`lcu_Gf_le`, `lcu_Nf_le`);
* `b̂ = τ̂²` (`lcu_ft_b`), so by Parseval `‖b‖₂² ≤ 4096 C_{0,4}` and
  `‖p g_b‖₂² ≤ 16384 C_{1,4} / d` (`lcu_Nb_le`, `lcu_Gb_le`, `d ≥ 32`);
* `β_d ≥ 1/(8d)` turns every `1/d` into `β_d`: `T ≤ c_T`, `E ≤ κ β_d`.

## Consequences

* `lcu_diagramSumsNMu_of_weighted`: `lcz_DiagramSumsNMu d K A` from its weighted half
  `lcu_WeightedDiagramSumsNMu d K A` (P37-H3, a named `Prop`, not proved here).
* `lcu_highDimPercolation_of_weighted`: mean-field exponents for large `d` from
  `lcu_WeightedDiagramSumsNMu` alone.

## References

* T. Hara and G. Slade, Comm. Math. Phys. 128 (1990), 333–391.
* G. Slade, *The lace expansion and its applications*, LNM 1879 (2006), Ch. 4–5.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. Rearranging finite sums -/

section Sums

variable {V : Type*} [Fintype V]

theorem lcu_sum4_comm (f : V → V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := sum_congr rfl fun c _ => sum_comm

theorem lcu_sum3_rev (f : V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun a _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := sum_congr rfl fun c _ => sum_comm

theorem lcu_sum3_rot (f : V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := sum_congr rfl fun b _ => sum_comm

end Sums

/-! ## B. The contraction on a finite site set -/

section Finite

variable {V : Type*} [Fintype V] {q : Sym2 V → ℝ} {t : V → V → ℝ}

/-- The four five-line products of `lcz_mid4` without their last line `t(m, y)`. -/
def lcu_L (t : V → V → ℝ) (w u y' s m : V) : ℝ :=
  t w m * t m s * t s y' * t y' u * t s u +
    t w s * t s m * t m y' * t y' u * t s u +
    t w s * t s y' * t y' m * t m u * t s u +
    t w s * t s y' * t y' u * t s m * t m u

omit [Fintype V] in
theorem lcu_mid4_eq (t : V → V → ℝ) (w u y' y s m : V) :
    lcz_mid4 t w u y' y s m = lcu_L t w u y' s m * t m y := by
  unfold lcz_mid4 lcu_L; ring

omit [Fintype V] in
theorem lcu_L_nonneg (ht : ∀ a b, 0 ≤ t a b) (w u y' s m : V) : 0 ≤ lcu_L t w u y' s m := by
  unfold lcu_L; apply_rules [mul_nonneg, add_nonneg]

/-- `F_h(a, b) = ∑_{v, y} q{a, v} t(b, y) h(v, y)`: the diagram from one copy on, seen from the
bond end `a` and the joining site `b` of the copy before. -/
def lcu_F (q : Sym2 V → ℝ) (t : V → V → ℝ) (h : V → V → ℝ) (a b : V) : ℝ :=
  ∑ v, ∑ y, q s(a, v) * t b y * h v y

/-- `lcz_T` through `F`: `T h (w, y') = ∑_{u, s, m} L(w, u, y', s, m) F_h(u, m)`. -/
theorem lcu_T_eq (q : Sym2 V → ℝ) (t : V → V → ℝ) (h : V → V → ℝ) (w y' : V) :
    lcz_T q t h w y' = ∑ u, ∑ s, ∑ m, lcu_L t w u y' s m * lcu_F q t h u m := by
  unfold lcz_T lcu_F lcz_mid
  simp only [lcu_mid4_eq, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [lcu_sum4_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun m _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun y _ => by ring

section Bounds

variable (ht : ∀ a b, 0 ≤ t a b) (hsym : ∀ a b, t a b = t b a)
include ht hsym

omit ht hsym in
/-- Pull a nonnegative factor out of a sum bounded by `S`. -/
theorem lcu_sum_mul_le {g : V → ℝ} {c S : ℝ} (hc : 0 ≤ c) (hg : ∑ u, g u ≤ S) :
    ∑ u, c * g u ≤ c * S := by
  rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hg hc

omit hsym in
/-- Term `A` of `L`: the loop `s → y' → u → s` is a bubble at `(y', s)`. -/
theorem lcu_caseA {S : ℝ} (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (v y : V) :
    ∑ u, ∑ s, ∑ m, t v m * t m s * t s y * t y u * t s u ≤
      S * ∑ s, ∑ m, t v m * t m s * t s y := by
  rw [lcu_sum3_rot, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  have h0 : 0 ≤ t v m * t m s * t s y := by apply_rules [mul_nonneg, add_nonneg]
  calc ∑ u, t v m * t m s * t s y * t y u * t s u
        = ∑ u, (t v m * t m s * t s y) * (t y u * t s u) :=
          sum_congr rfl fun u _ => by ring
    _ ≤ (t v m * t m s * t s y) * S := lcu_sum_mul_le h0 (hS y s)
    _ = S * (t v m * t m s * t s y) := mul_comm _ _

omit hsym in
/-- Term `B` of `L`: again a bubble at `(y', s)`. -/
theorem lcu_caseB {S : ℝ} (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (v y : V) :
    ∑ u, ∑ s, ∑ m, t v s * t s m * t m y * t y u * t s u ≤
      S * ∑ s, ∑ m, t v s * t s m * t m y := by
  rw [lcu_sum3_rot, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  have h0 : 0 ≤ t v s * t s m * t m y := by apply_rules [mul_nonneg, add_nonneg]
  calc ∑ u, t v s * t s m * t m y * t y u * t s u
        = ∑ u, (t v s * t s m * t m y) * (t y u * t s u) :=
          sum_congr rfl fun u _ => by ring
    _ ≤ (t v s * t s m * t m y) * S := lcu_sum_mul_le h0 (hS y s)
    _ = S * (t v s * t s m * t m y) := mul_comm _ _

/-- Term `C` of `L`: the loop `y' → m → u → s` is a triangle at `(y', s)`. -/
theorem lcu_caseC {T : ℝ} (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T) (v y : V) :
    ∑ u, ∑ s, ∑ m, t v s * t s y * t y m * t m u * t s u ≤ T * ∑ s, t v s * t s y := by
  rw [lcu_sum3_rot, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h0 : 0 ≤ t v s * t s y := by apply_rules [mul_nonneg, add_nonneg]
  calc ∑ m, ∑ u, t v s * t s y * t y m * t m u * t s u
        = (t v s * t s y) * ∑ m, ∑ u, t y m * t m u * t u s := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [hsym s u]; ring
    _ ≤ (t v s * t s y) * T := mul_le_mul_of_nonneg_left (hT y s) h0
    _ = T * (t v s * t s y) := mul_comm _ _

/-- Term `D` of `L`: the loop `y' → u → m → s` is a triangle at `(y', s)`. -/
theorem lcu_caseD {T : ℝ} (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T) (v y : V) :
    ∑ u, ∑ s, ∑ m, t v s * t s y * t y u * t s m * t m u ≤ T * ∑ s, t v s * t s y := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h0 : 0 ≤ t v s * t s y := by apply_rules [mul_nonneg, add_nonneg]
  calc ∑ u, ∑ m, t v s * t s y * t y u * t s m * t m u
        = (t v s * t s y) * ∑ u, ∑ m, t y u * t u m * t m s := by
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [hsym s m, hsym m u]; ring
    _ ≤ (t v s * t s y) * T := mul_le_mul_of_nonneg_left (hT y s) h0
    _ = T * (t v s * t s y) := mul_comm _ _

/-- **One copy.** `∑_{u, s, m} L(v, u, y, s, m) ≤ S (Φ₄(v, y) + Φ₄'(v, y)) + 2 T Φ₃(v, y)`, with
`Φ₄`, `Φ₄'` the two four-line paths and `Φ₃` the three-line path from `v` to `y`. -/
theorem lcu_inner_le {S T : ℝ} (hS : ∀ a b, ∑ u, t a u * t b u ≤ S)
    (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T) (v y : V) :
    ∑ u, ∑ s, ∑ m, lcu_L t v u y s m ≤
      S * ((∑ s, ∑ m, t v m * t m s * t s y) + ∑ s, ∑ m, t v s * t s m * t m y) +
        2 * T * ∑ s, t v s * t s y := by
  unfold lcu_L
  simp only [sum_add_distrib]
  have hA := lcu_caseA ht hS v y
  have hB := lcu_caseB ht hS v y
  have hC := lcu_caseC ht hsym hT v y
  have hD := lcu_caseD ht hsym hT v y
  linarith

/-- **One copy, with its bond.** With `E₃`, `E₄` bounding the bond followed by a three- or
four-line path, `∑_{v, y} q{a, v} t(b, y) ∑_{u, s, m} L ≤ 2 S E₄ + 2 T E₃`. -/
theorem lcu_P_le (hq : ∀ e, 0 ≤ q e) {S T E3 E4 : ℝ} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hE3 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E3)
    (hE4 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ E4)
    (a b : V) :
    ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m ≤
      2 * S * E4 + 2 * T * E3 := by
  calc ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m
        ≤ ∑ v, ∑ y, (2 * S * (q s(a, v) * (t b y * ∑ s, ∑ m, t v m * t m s * t s y)) +
            2 * T * (q s(a, v) * (t b y * ∑ s, t v s * t s y))) := by
          refine sum_le_sum fun v _ => sum_le_sum fun y _ => ?_
          have hin := lcu_inner_le ht hsym hS hT v y
          have hswap : ∑ s, ∑ m, t v s * t s m * t m y = ∑ s, ∑ m, t v m * t m s * t s y :=
            sum_comm
          rw [hswap] at hin
          have hc : 0 ≤ q s(a, v) * t b y := mul_nonneg (hq _) (ht _ _)
          calc q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m
              ≤ q s(a, v) * t b y * (S * ((∑ s, ∑ m, t v m * t m s * t s y) +
                  ∑ s, ∑ m, t v m * t m s * t s y) + 2 * T * ∑ s, t v s * t s y) :=
                mul_le_mul_of_nonneg_left hin hc
            _ = _ := by ring
    _ = 2 * S * ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y +
          2 * T * ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y := by
          simp only [sum_add_distrib, ← mul_sum]
    _ ≤ 2 * S * E4 + 2 * T * E3 :=
          add_le_add (mul_le_mul_of_nonneg_left (hE4 a b) (by positivity))
            (mul_le_mul_of_nonneg_left (hE3 a b) (by positivity))

omit ht hsym in
/-- `F` of the transfer operator through `F`. -/
theorem lcu_F_T_eq (h : V → V → ℝ) (a b : V) :
    lcu_F q t (lcz_T q t h) a b =
      ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m * lcu_F q t h u m := by
  rw [lcu_F]; simp only [lcu_T_eq]

omit ht hsym in
theorem lcu_sum_swap5 (c : V → V → ℝ) (L : V → V → V → V → V → ℝ) (G : V → V → V → ℝ) :
    ∑ x, ∑ v, ∑ y, c v y * ∑ u, ∑ s, ∑ m, L v u y s m * G x u m =
      ∑ v, ∑ y, c v y * ∑ u, ∑ s, ∑ m, L v u y s m * ∑ x, G x u m := by
  simp only [Finset.mul_sum]
  exact (sum_comm).trans (sum_congr rfl fun v _ => (sum_comm).trans
    (sum_congr rfl fun y _ => (sum_comm).trans (sum_congr rfl fun u _ => (sum_comm).trans
      (sum_congr rfl fun s _ => sum_comm))))

omit ht hsym in
/-- `F` of the transfer operator, summed over the end point `x` of the last copy:
`∑_x F_{T h_x}(a, b) = ∑_{v, y} q{a, v} t(b, y) ∑_{u, s, m} L(v, u, y, s, m) ∑_x F_{h_x}(u, m)`. -/
theorem lcu_Fsum_T_eq (h : V → V → V → ℝ) (a b : V) :
    ∑ x, lcu_F q t (lcz_T q t (h x)) a b =
      ∑ v, ∑ y, q s(a, v) * t b y *
        ∑ u, ∑ s, ∑ m, lcu_L t v u y s m * ∑ x, lcu_F q t (h x) u m := by
  simp only [lcu_F_T_eq]
  exact lcu_sum_swap5 (fun v y => q s(a, v) * t b y) (lcu_L t)
    (fun x u m => lcu_F q t (h x) u m)

/-- **The contraction step.** If `∑_x F_{h_x} ≤ M` everywhere, then
`∑_x F_{T h_x} ≤ M (2 S E₄ + 2 T E₃)` everywhere. -/
theorem lcu_Fsum_T_le (hq : ∀ e, 0 ≤ q e) {S T E3 E4 M : ℝ} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hM0 : 0 ≤ M)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hE3 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E3)
    (hE4 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ E4)
    (h : V → V → V → ℝ) (hM : ∀ u m, ∑ x, lcu_F q t (h x) u m ≤ M) (a b : V) :
    ∑ x, lcu_F q t (lcz_T q t (h x)) a b ≤ M * (2 * S * E4 + 2 * T * E3) := by
  rw [lcu_Fsum_T_eq]
  calc ∑ v, ∑ y, q s(a, v) * t b y *
          ∑ u, ∑ s, ∑ m, lcu_L t v u y s m * ∑ x, lcu_F q t (h x) u m
        ≤ ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m * M := by
          refine sum_le_sum fun v _ => sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hq _) (ht _ _))
          exact sum_le_sum fun u _ => sum_le_sum fun s _ => sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (hM u m) (lcu_L_nonneg ht _ _ _ _ _)
    _ = M * ∑ v, ∑ y, q s(a, v) * t b y * ∑ u, ∑ s, ∑ m, lcu_L t v u y s m := by
          rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
          simp only [← Finset.sum_mul]; ring
    _ ≤ M * (2 * S * E4 + 2 * T * E3) :=
          mul_le_mul_of_nonneg_left (lcu_P_le ht hsym hq hS0 hT0 hS hT hE3 hE4 a b) hM0

omit hsym in
/-- **The last copy, summed over `x`.** `∑_x F_{H₀^{(x)}}(a, b) ≤ S E₃`: the `x`-sum is the
bubble at `(s, y)`. -/
theorem lcu_Fsum_H0_le (hq : ∀ e, 0 ≤ q e) {S E3 : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S)
    (hE3 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E3) (a b : V) :
    ∑ x, lcu_F q t (lzd_H0 t x) a b ≤ S * E3 := by
  unfold lcu_F lzd_H0
  have hre : ∑ x, ∑ v, ∑ y, q s(a, v) * t b y * ∑ s, t v s * t s y * t s x * t y x =
      ∑ v, ∑ y, q s(a, v) * t b y * ∑ s, t v s * t s y * ∑ x, t s x * t y x := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
  rw [hre]
  calc ∑ v, ∑ y, q s(a, v) * t b y * ∑ s, t v s * t s y * ∑ x, t s x * t y x
        ≤ ∑ v, ∑ y, q s(a, v) * t b y * ∑ s, t v s * t s y * S := by
          refine sum_le_sum fun v _ => sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hq _) (ht _ _))
          exact sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hS s y) (mul_nonneg (ht _ _) (ht _ _))
    _ = S * ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y := by
          simp only [Finset.mul_sum]
          exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => sum_congr rfl fun s _ => by
            ring
    _ ≤ S * E3 := mul_le_mul_of_nonneg_left (hE3 a b) hS0

omit ht hsym in
/-- `top` through `F`: `top(h)(o) = ∑_{u, z} t(o, u) t(o, z) t(z, u) F_h(u, z)`. -/
theorem lcu_top_eq (h : V → V → ℝ) (o : V) :
    lzd_top q t h o = ∑ u, ∑ z, t o u * t o z * t z u * lcu_F q t h u z := by
  unfold lzd_top lcu_F
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  calc ∑ v, ∑ y, ∑ z, q s(u, v) * (h v y * (t o u * t o z * t z u * t z y))
        = ∑ v, ∑ z, ∑ y, q s(u, v) * (h v y * (t o u * t o z * t z u * t z y)) :=
          sum_congr rfl fun v _ => sum_comm
    _ = ∑ z, ∑ v, ∑ y, q s(u, v) * (h v y * (t o u * t o z * t z u * t z y)) := sum_comm
    _ = _ := sum_congr rfl fun z _ => sum_congr rfl fun v _ => sum_congr rfl fun y _ => by
          ring

/-- **The first copy.** If `∑_x F_{h_x} ≤ M` everywhere (`M ≥ 0`), then
`∑_x top(h_x)(o) ≤ T M`: the first copy is the triangle `o → u → z → o`. -/
theorem lcu_sum_top_le_of {T M : ℝ} (hM0 : 0 ≤ M)
    (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T) (h : V → V → V → ℝ)
    (hM : ∀ u m, ∑ x, lcu_F q t (h x) u m ≤ M) (o : V) :
    ∑ x, lzd_top q t (h x) o ≤ T * M := by
  simp only [lcu_top_eq]
  have hre : ∑ x, ∑ u, ∑ z, t o u * t o z * t z u * lcu_F q t (h x) u z =
      ∑ u, ∑ z, t o u * t o z * t z u * ∑ x, lcu_F q t (h x) u z := by
    simp only [Finset.mul_sum]
    exact (sum_comm).trans (sum_congr rfl fun u _ => sum_comm)
  rw [hre]
  calc ∑ u, ∑ z, t o u * t o z * t z u * ∑ x, lcu_F q t (h x) u z
        ≤ ∑ u, ∑ z, t o u * t o z * t z u * M :=
          sum_le_sum fun u _ => sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hM u z) (by apply_rules [mul_nonneg, add_nonneg])
    _ = M * ∑ u, ∑ z, t o u * t u z * t z o := by
          simp only [Finset.mul_sum]
          exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by
            rw [hsym o z, hsym z u]; ring
    _ ≤ M * T := mul_le_mul_of_nonneg_left (hT o o) hM0
    _ = T * M := mul_comm _ _

/-- **The unweighted closed-loop diagram sums on a finite site set.** With `S`, `T` bounding the
bubble and the triangle and `E₃`, `E₄` the bond followed by a three- or four-line path, uniformly
in the end points,
`∑_x top(H_N^{(x)})(o) ≤ T (S E₃) (2 S E₄ + 2 T E₃)^N` for every `N`. -/
theorem lcu_sum_top_le (hq : ∀ e, 0 ≤ q e) {S T E3 E4 : ℝ} (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hS : ∀ a b, ∑ u, t a u * t b u ≤ S) (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hE3 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E3)
    (hE4 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ E4)
    (o : V) (N : ℕ) :
    ∑ x, lzd_top q t (lcz_H q t x N) o ≤ T * (S * E3) * (2 * S * E4 + 2 * T * E3) ^ N := by
  have hE30 : 0 ≤ E3 := le_trans (sum_nonneg fun v _ => mul_nonneg (hq _) (sum_nonneg
    fun y _ => mul_nonneg (ht _ _) (sum_nonneg fun s _ => mul_nonneg (ht _ _) (ht _ _))))
    (hE3 o o)
  have hE40 : 0 ≤ E4 := le_trans (sum_nonneg fun v _ => mul_nonneg (hq _) (sum_nonneg
    fun y _ => mul_nonneg (ht _ _) (sum_nonneg fun s _ => sum_nonneg fun m _ => by
      apply_rules [mul_nonneg]))) (hE4 o o)
  have hl0 : 0 ≤ 2 * S * E4 + 2 * T * E3 := by positivity
  have key : ∀ n : ℕ, ∀ a b, ∑ x, lcu_F q t (lcz_H q t x n) a b ≤
      S * E3 * (2 * S * E4 + 2 * T * E3) ^ n := by
    intro n
    induction n with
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
  have := lcu_sum_top_le_of ht hsym (by positivity) hT (fun x => lcz_H q t x N) (key N) o
  calc _ ≤ _ := this
    _ = _ := by ring

omit hsym in
/-- **Inserting a line.** If `t(c, c) = 1`, then `t(a, c) ≤ ∑_m t(a, m) t(m, c)`. -/
theorem lcu_insert (hdiag : ∀ a, t a a = 1) (a c : V) : t a c ≤ ∑ m, t a m * t m c := by
  have h := Finset.single_le_sum (f := fun m => t a m * t m c)
    (fun m _ => mul_nonneg (ht _ _) (ht _ _)) (Finset.mem_univ c)
  simpa [hdiag c] using h

/-- The bubble is at most the triangle when `t(c, c) = 1`. -/
theorem lcu_S_of_T (hdiag : ∀ a, t a a = 1) {T : ℝ}
    (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T) (a b : V) :
    ∑ u, t a u * t b u ≤ T := by
  refine le_trans ?_ (hT a b)
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  calc t a u * t b u ≤ (∑ m, t a m * t m u) * t u b := by
        rw [hsym b u]; exact mul_le_mul_of_nonneg_right (lcu_insert ht hdiag a u) (ht _ _)
    _ = ∑ m, t a m * t m u * t u b := by rw [sum_mul]

omit hsym in
/-- The bond and three lines are at most the bond and four lines when `t(c, c) = 1`. -/
theorem lcu_E3_of_E4 (hq : ∀ e, 0 ≤ q e) (hdiag : ∀ a, t a a = 1) {E : ℝ}
    (hE4 : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ E)
    (a b : V) : ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, t v s * t s y ≤ E := by
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (ht _ _)) (hq _)) (hE4 a b)
  calc t v s * t s y ≤ (∑ m, t v m * t m s) * t s y :=
        mul_le_mul_of_nonneg_right (lcu_insert ht hdiag v s) (ht _ _)
    _ = ∑ m, t v m * t m s * t s y := by rw [sum_mul]

/-- **The unweighted closed-loop diagram sums from a triangle and a bond-path bound.** If
`t(c, c) = 1`, `T` bounds the triangle and `E` the bond followed by a four-line path, uniformly
in the end points, then `∑_x top(H_N^{(x)})(o) ≤ (T² E) (4 T E)^N`. -/
theorem lcu_sum_top_le_TE (hq : ∀ e, 0 ≤ q e) (hdiag : ∀ a, t a a = 1) {T E : ℝ}
    (hT : ∀ a b, ∑ m, ∑ u, t a m * t m u * t u b ≤ T)
    (hE : ∀ a b, ∑ v, q s(a, v) * ∑ y, t b y * ∑ s, ∑ m, t v m * t m s * t s y ≤ E)
    (o : V) (N : ℕ) :
    ∑ x, lzd_top q t (lcz_H q t x N) o ≤ T ^ 2 * E * (4 * T * E) ^ N := by
  have hT0 : 0 ≤ T := le_trans (sum_nonneg fun m _ => sum_nonneg fun u _ => by
    apply_rules [mul_nonneg]) (hT o o)
  have h := lcu_sum_top_le ht hsym hq hT0 hT0 (lcu_S_of_T ht hsym hdiag hT) hT
    (lcu_E3_of_E4 ht hq hdiag hE) hE o N
  calc _ ≤ _ := h
    _ = T ^ 2 * E * (4 * T * E) ^ N := by ring

end Bounds

end Finite

/-! ## C. Generic `ℓ²` tools on `ℤ^d` -/

section L2

variable {d : ℕ}

/-- A finite sum along an injective map is at most the `tsum` of a nonnegative summable
function. -/
theorem lcu_sum_le_tsum {ι : Type*} [Fintype ι] {φ : Site d → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ : Summable φ) {α : ι → Site d} (hα : Function.Injective α) :
    ∑ i, φ (α i) ≤ ∑' x, φ x := by
  classical
  have h := Finset.sum_image (s := Finset.univ) (g := α) (f := φ) (fun i _ j _ hij => hα hij)
  rw [← h]
  exact hφ.sum_le_tsum _ fun x _ => hφ0 x

/-- **Cauchy–Schwarz along injective maps.**
`∑_i F(α i) G(β i) ≤ (∑ F²)^{1/2} (∑ G²)^{1/2}`. -/
theorem lcu_cs {ι : Type*} [Fintype ι] {F G : Site d → ℝ} (hF : Summable fun x => F x ^ 2)
    (hG : Summable fun x => G x ^ 2) {α β : ι → Site d} (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    ∑ i, F (α i) * G (β i) ≤ √(∑' x, F x ^ 2) * √(∑' x, G x ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => F (α i)) (fun i => G (β i))
  have h1 := lcu_sum_le_tsum (fun x => sq_nonneg (F x)) hF hα
  have h2 := lcu_sum_le_tsum (fun x => sq_nonneg (G x)) hG hβ
  have hle : (∑ i, F (α i) * G (β i)) ^ 2 ≤ (∑' x, F x ^ 2) * ∑' x, G x ^ 2 :=
    hcs.trans (mul_le_mul h1 h2 (sum_nonneg fun i _ => sq_nonneg _)
      (tsum_nonneg fun x => sq_nonneg _))
  rw [← Real.sqrt_mul (tsum_nonneg fun x => sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hle)

/-- **Cauchy–Schwarz over the `2d` neighbours.** `∑_j F(w - e_j) ≤ (2d)^{1/2} (∑ F²)^{1/2}`. -/
theorem lcu_sum_nb_le {F : Site d → ℝ} (hF : Summable fun x => F x ^ 2) (w : Site d) :
    ∑ j : Fin d × Bool, F (w - lzs_nb j) ≤ √(2 * d) * √(∑' x, F x ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d × Bool => (1 : ℝ))
    (fun j => F (w - lzs_nb j))
  have hinj : Function.Injective fun j : Fin d × Bool => w - lzs_nb j :=
    fun i j h => lwm_nb_injective (sub_right_injective h)
  have h2 := lcu_sum_le_tsum (fun x => sq_nonneg (F x)) hF hinj
  have hcard : ∑ _j : Fin d × Bool, (1 : ℝ) ^ 2 = 2 * d := by
    simp [Fintype.card_prod, Fintype.card_bool]; ring
  rw [hcard] at hcs
  simp only [one_mul] at hcs
  have hle : (∑ j : Fin d × Bool, F (w - lzs_nb j)) ^ 2 ≤ 2 * d * ∑' x, F x ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [← Real.sqrt_mul (by positivity)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hle)

/-- The point mass at the origin. -/
def lcu_delta (x : Site d) : ℝ := if x = 0 then 1 else 0

theorem lcu_delta_nonneg (x : Site d) : 0 ≤ lcu_delta x := by
  unfold lcu_delta; split_ifs <;> norm_num

theorem lcu_summable_delta : Summable (lcu_delta (d := d)) := by
  classical
  exact (hasSum_ite_eq (0 : Site d) (1 : ℝ)).summable

theorem lcu_tsum_delta : ∑' x, lcu_delta (d := d) x = 1 := by
  classical
  exact tsum_ite_eq (0 : Site d) (fun _ => (1 : ℝ))

/-- `∑_j δ(w - e_j) ≤ 1`. -/
theorem lcu_sum_nb_delta_le (w : Site d) :
    ∑ j : Fin d × Bool, lcu_delta (w - lzs_nb j) ≤ 1 := by
  have hinj : Function.Injective fun j : Fin d × Bool => w - lzs_nb j :=
    fun i j h => lwm_nb_injective (sub_right_injective h)
  exact (lcu_sum_le_tsum lcu_delta_nonneg lcu_summable_delta hinj).trans_eq lcu_tsum_delta

end L2

/-! ## D. The bubble function `b = f * f` -/

section Bubble

variable {d : ℕ} (f : Site d → ℝ)

/-- `b(x) = ∑_a f(a) f(x - a)`. -/
def lcu_b (x : Site d) : ℝ := ∑' a, f a * f (x - a)

variable {f} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfs : Summable f)
include hf0 hf1 hfs

omit hf0 hf1 in
theorem lcu_summable_shift (u : Site d) : Summable fun a => f (a - u) :=
  (Equiv.subRight u).summable_iff.mpr hfs

theorem lcu_summable_conv (u x : Site d) : Summable fun a => f (a - u) * f (x - a) :=
  (lcu_summable_shift hfs u).of_nonneg_of_le (fun a => mul_nonneg (hf0 _) (hf0 _))
    fun a => by simpa using mul_le_mul_of_nonneg_left (hf1 (x - a)) (hf0 (a - u))

theorem lcu_summable_b_term (x : Site d) : Summable fun a => f a * f (x - a) := by
  simpa using lcu_summable_conv hf0 hf1 hfs 0 x

omit hf1 hfs in
theorem lcu_b_nonneg (x : Site d) : 0 ≤ lcu_b f x :=
  tsum_nonneg fun _ => mul_nonneg (hf0 _) (hf0 _)

omit hf0 hf1 hfs in
/-- `∑_a f(a - e) f(x - a) = b(x - e)`. -/
theorem lcu_tsum_shift_conv (e x : Site d) :
    ∑' a, f (a - e) * f (x - a) = lcu_b f (x - e) := by
  unfold lcu_b
  rw [← (Equiv.addRight e).tsum_eq]
  refine tsum_congr fun c => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 2; abel

/-- **The bubble below the line and a step.** If `f ≤ δ + p g_f` pointwise
(`g_f(x) = ∑_j f(x - e_j)`, the first bond), then `b ≤ f + p g_b`. -/
theorem lcu_b_le {p : ℝ} (hfb : ∀ x, f x ≤ lcu_delta x + p * lzs_g f x)
    (x : Site d) : lcu_b f x ≤ f x + p * lzs_g (lcu_b f) x := by
  classical
  have hs1 : Summable fun a => lcu_delta a * f (x - a) :=
    lcu_summable_delta.of_nonneg_of_le (fun a => mul_nonneg (lcu_delta_nonneg _) (hf0 _))
      fun a => by simpa using mul_le_mul_of_nonneg_left (hf1 (x - a)) (lcu_delta_nonneg a)
  have hs2 : ∀ j : Fin d × Bool, Summable fun a => f (a - lzs_nb j) * f (x - a) :=
    fun j => lcu_summable_conv hf0 hf1 hfs _ x
  have hs3 : Summable fun a => p * lzs_g f a * f (x - a) := by
    have : Summable fun a => p * ∑ j : Fin d × Bool, f (a - lzs_nb j) * f (x - a) :=
      (summable_sum fun j _ => hs2 j).mul_left p
    refine this.congr fun a => ?_
    simp only [lzs_g, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  calc lcu_b f x = ∑' a, f a * f (x - a) := rfl
    _ ≤ ∑' a, (lcu_delta a * f (x - a) + p * lzs_g f a * f (x - a)) := by
        refine (lcu_summable_b_term hf0 hf1 hfs x).tsum_le_tsum (fun a => ?_) (hs1.add hs3)
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hfb a) (hf0 _)
    _ = f x + p * lzs_g (lcu_b f) x := by
        rw [hs1.tsum_add hs3]
        congr 1
        · rw [tsum_eq_single 0 (fun a ha => by simp [lcu_delta, ha])]
          simp [lcu_delta]
        · have : ∀ a, p * lzs_g f a * f (x - a) =
              p * ∑ j : Fin d × Bool, f (a - lzs_nb j) * f (x - a) := fun a => by
            simp only [lzs_g, Finset.sum_mul, mul_assoc, Finset.mul_sum]
          simp_rw [this]
          rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => hs2 j]
          simp only [lcu_tsum_shift_conv, lzs_g]

/-- `b ≤ δ + p g_f + p g_b`. -/
theorem lcu_b_le_three {p : ℝ} (hfb : ∀ x, f x ≤ lcu_delta x + p * lzs_g f x)
    (x : Site d) :
    lcu_b f x ≤ lcu_delta x + p * lzs_g f x + p * lzs_g (lcu_b f) x := by
  have := lcu_b_le hf0 hf1 hfs hfb x
  have := hfb x
  linarith

omit hf1 in
/-- `b ≤ ∑ f` when `f ≤ 1`. -/
theorem lcu_b_le_tsum (hf1 : ∀ x, f x ≤ 1) (x : Site d) : lcu_b f x ≤ ∑' a, f a :=
  (lcu_summable_b_term hf0 hf1 hfs x).tsum_le_tsum
    (fun a => by simpa using mul_le_mul_of_nonneg_left (hf1 (x - a)) (hf0 a)) hfs

end Bubble

/-! ## E. The box: the triangle and the bond-path bounds -/

section Box

variable {d : ℕ}

theorem lcu_step_eq_nb (e : Fin d × Bool) : lbx_step e = lzs_nb e := by
  obtain ⟨i, b⟩ := e
  cases b <;> simp [lbx_step, lzs_nb, Pi.single_neg]

open Classical in
/-- One row of the box bond weights: `∑_v q{u, v} F(v) = p ∑_e [u + e ∈ Λ_n] F(u + e)`. -/
theorem lcu_boxQ_row (n : ℕ) (p : ℝ) (F : lbc_Box d n → ℝ) (u : lbc_Box d n) :
    ∑ v, lbc_boxQ d n p s(u, v) * F v =
      p * ∑ e : Fin d × Bool, (if h : u.1 + lbx_step e ∈ box d n then F ⟨_, h⟩ else 0) := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun e _ he => (⟨u.1 + lbx_step e, by
    by_contra hc; exact he (by simp [hc])⟩ : lbc_Box d n)) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro e₁ _ _ e₂ _ _ h
    exact lbp_step_injective (add_left_cancel (congrArg Subtype.val h))
  · intro v _ hv
    have hadj : (hypercubicLattice d).Adj u.1 v.1 := by
      by_contra hc
      exact hv (by rw [lbm_boxQ_of_not_mem (by rwa [SimpleGraph.mem_edgeSet]), zero_mul])
    obtain ⟨e, he⟩ := (lbp_adj_iff _ _).1 hadj
    have hm : u.1 + lbx_step e ∈ box d n := he ▸ v.2
    have hv' := hv
    rw [lbm_boxQ_of_mem ((SimpleGraph.mem_edgeSet _).2 hadj)] at hv'
    have hvv : (⟨_, hm⟩ : lbc_Box d n) = v := Subtype.ext he.symm
    refine ⟨e, Finset.mem_univ _, ?_, hvv⟩
    rw [dite_eq_left hm, hvv]; exact hv'
  · intro e _ he
    have hm : u.1 + lbx_step e ∈ box d n := by by_contra hc; exact he (by simp [hc])
    simp only [hm, ↓reduceDIte]
    rw [lbm_boxQ_of_mem ((SimpleGraph.mem_edgeSet _).2
      ((lbp_boxGraph_adj _ _).2 (lbp_adj_add_step u.1 e)))]

theorem lcu_boxQ_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (e : Sym2 (lbc_Box d n)) :
    0 ≤ lbc_boxQ d n p e := by
  unfold lbc_boxQ lei_graphQ; split_ifs <;> simp [hp0]

/-- The bond from a box site, as a step on `ℤ^d`: `∑_v q{a, v} Ψ(v) ≤ p ∑_j Ψ(a + e_j)`. -/
theorem lcu_boxQ_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) {Ψ : Site d → ℝ} (hΨ : ∀ x, 0 ≤ Ψ x)
    (a : lbc_Box d n) :
    ∑ v, lbc_boxQ d n p s(a, v) * Ψ v.1 ≤ p * ∑ j : Fin d × Bool, Ψ (a.1 + lzs_nb j) := by
  classical
  rw [lcu_boxQ_row n p (fun v => Ψ v.1) a]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) hp0
  rw [← lcu_step_eq_nb]
  split_ifs <;> simp [hΨ]

variable {f : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfs : Summable f)
include hf0 hf1 hfs

omit hf0 hf1 hfs in
theorem lcu_val_sub_inj (n : ℕ) (a : Site d) :
    Function.Injective fun u : lbc_Box d n => u.1 - a :=
  fun _ _ h => Subtype.ext (sub_left_injective h)

omit hf0 hf1 hfs in
theorem lcu_sub_val_inj (n : ℕ) (a : Site d) :
    Function.Injective fun u : lbc_Box d n => a - u.1 :=
  fun _ _ h => Subtype.ext (sub_right_injective h)

omit hf1 hfs in
/-- A box sum of `f(u - m) f(c - u)` is at most `b(c - m)`. -/
theorem lcu_box_conv_le (hf1 : ∀ x, f x ≤ 1) (hfs : Summable f) (n : ℕ) (m c : Site d) :
    ∑ u : lbc_Box d n, f (u.1 - m) * f (c - u.1) ≤ lcu_b f (c - m) := by
  have h := lcu_sum_le_tsum (fun a => mul_nonneg (hf0 a) (hf0 (c - m - a)))
    (lcu_summable_b_term hf0 hf1 hfs (c - m)) (lcu_val_sub_inj n m)
  simpa [sub_sub_sub_cancel_right, lcu_b] using h

/-- **The box triangle.** `∑_{m, u ∈ Λ_n} f(m - a) f(u - m) f(c - u) ≤ ‖f‖₂ ‖b‖₂`. -/
theorem lcu_box_T (hf2 : Summable fun x => f x ^ 2) (hb2 : Summable fun x => lcu_b f x ^ 2)
    (n : ℕ) (a c : lbc_Box d n) :
    ∑ m : lbc_Box d n, ∑ u : lbc_Box d n, f (m.1 - a.1) * f (u.1 - m.1) * f (c.1 - u.1) ≤
      √(∑' x, f x ^ 2) * √(∑' x, lcu_b f x ^ 2) := by
  calc ∑ m : lbc_Box d n, ∑ u : lbc_Box d n, f (m.1 - a.1) * f (u.1 - m.1) * f (c.1 - u.1)
        ≤ ∑ m : lbc_Box d n, f (m.1 - a.1) * lcu_b f (c.1 - m.1) := by
          refine sum_le_sum fun m _ => ?_
          simp only [mul_assoc]
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (lcu_box_conv_le hf0 hf1 hfs n m.1 c.1) (hf0 _)
    _ ≤ _ := lcu_cs hf2 hb2 (lcu_val_sub_inj n a.1) (lcu_sub_val_inj n c.1)

/-- `p g_b(w) ≤ p (1 + (2d)^{1/2} (‖p g_f‖₂ + ‖p g_b‖₂))`: the bond step of the bubble. -/
theorem lcu_pgb_le {p : ℝ} (hp0 : 0 ≤ p) (hfb : ∀ x, f x ≤ lcu_delta x + p * lzs_g f x)
    (hgf : Summable fun x => (p * lzs_g f x) ^ 2)
    (hgb : Summable fun x => (p * lzs_g (lcu_b f) x) ^ 2) (w : Site d) :
    p * lzs_g (lcu_b f) w ≤ p * (1 + √(2 * d) * (√(∑' x, (p * lzs_g f x) ^ 2) +
      √(∑' x, (p * lzs_g (lcu_b f) x) ^ 2))) := by
  refine mul_le_mul_of_nonneg_left ?_ hp0
  have h1 := lcu_sum_nb_delta_le w
  have h2 := lcu_sum_nb_le hgf w
  have h3 := lcu_sum_nb_le hgb w
  calc lzs_g (lcu_b f) w = ∑ j : Fin d × Bool, lcu_b f (w - lzs_nb j) := rfl
    _ ≤ ∑ j : Fin d × Bool, (lcu_delta (w - lzs_nb j) + p * lzs_g f (w - lzs_nb j) +
          p * lzs_g (lcu_b f) (w - lzs_nb j)) :=
        sum_le_sum fun j _ => lcu_b_le_three hf0 hf1 hfs hfb _
    _ = (∑ j : Fin d × Bool, lcu_delta (w - lzs_nb j)) +
          (∑ j : Fin d × Bool, p * lzs_g f (w - lzs_nb j)) +
          ∑ j : Fin d × Bool, p * lzs_g (lcu_b f) (w - lzs_nb j) := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ _ := by nlinarith

/-- **The box bond-path bound.** The bond followed by a four-line path, uniformly in the end
points: `∑_v q{a, v} ∑_y f(y - c) ∑_{s, m} f(m - v) f(s - m) f(y - s)
≤ p (1 + (2d)^{1/2} (G_f + G_b)) + G_b (G_f + G_b)` with `G = ‖p g‖₂`. -/
theorem lcu_box_E (heven : ∀ x, f (-x) = f x) {p : ℝ} (hp0 : 0 ≤ p)
    (hfb : ∀ x, f x ≤ lcu_delta x + p * lzs_g f x)
    (hgf : Summable fun x => (p * lzs_g f x) ^ 2)
    (hgb : Summable fun x => (p * lzs_g (lcu_b f) x) ^ 2) (n : ℕ) (a c : lbc_Box d n) :
    ∑ v, lbc_boxQ d n p s(a, v) * ∑ y : lbc_Box d n, f (y.1 - c.1) *
        ∑ s : lbc_Box d n, ∑ m : lbc_Box d n, f (m.1 - v.1) * f (s.1 - m.1) * f (y.1 - s.1) ≤
      p * (1 + √(2 * d) * (√(∑' x, (p * lzs_g f x) ^ 2) +
        √(∑' x, (p * lzs_g (lcu_b f) x) ^ 2))) +
      √(∑' x, (p * lzs_g (lcu_b f) x) ^ 2) *
        (√(∑' x, (p * lzs_g f x) ^ 2) + √(∑' x, (p * lzs_g (lcu_b f) x) ^ 2)) := by
  classical
  set Gf := √(∑' x, (p * lzs_g f x) ^ 2)
  set Gb := √(∑' x, (p * lzs_g (lcu_b f) x) ^ 2)
  set Ψ : Site d → ℝ := fun w => ∑ s : lbc_Box d n, lcu_b f (s.1 - w) * lcu_b f (c.1 - s.1)
  have hb0 := lcu_b_nonneg hf0
  have hΨ0 : ∀ w, 0 ≤ Ψ w := fun w => sum_nonneg fun s _ => mul_nonneg (hb0 _) (hb0 _)
  have hG0 : ∀ w, 0 ≤ p * lzs_g (lcu_b f) w :=
    fun w => mul_nonneg hp0 (sum_nonneg fun j _ => hb0 _)
  -- one copy of the path is at most two bubbles
  have h1 : ∀ v : lbc_Box d n, ∑ y : lbc_Box d n, f (y.1 - c.1) *
      ∑ s : lbc_Box d n, ∑ m : lbc_Box d n, f (m.1 - v.1) * f (s.1 - m.1) * f (y.1 - s.1) ≤
      Ψ v.1 := by
    intro v
    have hev : ∀ y : lbc_Box d n, f (y.1 - c.1) = f (c.1 - y.1) := fun y => by
      rw [← neg_sub, heven]
    calc ∑ y : lbc_Box d n, f (y.1 - c.1) *
          ∑ s : lbc_Box d n, ∑ m : lbc_Box d n, f (m.1 - v.1) * f (s.1 - m.1) * f (y.1 - s.1)
          = ∑ s : lbc_Box d n, (∑ m : lbc_Box d n, f (m.1 - v.1) * f (s.1 - m.1)) *
              ∑ y : lbc_Box d n, f (y.1 - s.1) * f (c.1 - y.1) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine sum_comm.trans ?_
            exact sum_congr rfl fun s _ => sum_congr rfl fun y _ => sum_congr rfl fun m _ => by
              rw [hev y]; ring
      _ ≤ Ψ v.1 := sum_le_sum fun s _ => mul_le_mul
            (lcu_box_conv_le hf0 hf1 hfs n v.1 s.1) (lcu_box_conv_le hf0 hf1 hfs n s.1 c.1)
            (sum_nonneg fun y _ => mul_nonneg (hf0 _) (hf0 _)) (hb0 _)
  -- the bond
  have h2 : ∑ v, lbc_boxQ d n p s(a, v) * ∑ y : lbc_Box d n, f (y.1 - c.1) *
      ∑ s : lbc_Box d n, ∑ m : lbc_Box d n, f (m.1 - v.1) * f (s.1 - m.1) * f (y.1 - s.1) ≤
      ∑ s : lbc_Box d n, p * lzs_g (lcu_b f) (s.1 - a.1) * lcu_b f (c.1 - s.1) := by
    calc ∑ v, lbc_boxQ d n p s(a, v) * ∑ y : lbc_Box d n, f (y.1 - c.1) *
          ∑ s : lbc_Box d n, ∑ m : lbc_Box d n, f (m.1 - v.1) * f (s.1 - m.1) * f (y.1 - s.1)
          ≤ ∑ v, lbc_boxQ d n p s(a, v) * Ψ v.1 :=
            sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (lcu_boxQ_nonneg n hp0 _)
      _ ≤ p * ∑ j : Fin d × Bool, Ψ (a.1 + lzs_nb j) := lcu_boxQ_le n hp0 hΨ0 a
      _ = ∑ s : lbc_Box d n, p * lzs_g (lcu_b f) (s.1 - a.1) * lcu_b f (c.1 - s.1) := by
            simp only [Ψ, lzs_g, Finset.mul_sum, Finset.sum_mul]
            refine sum_comm.trans (sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_)
            rw [sub_add_eq_sub_sub]; ring
  -- split the second bubble
  have hcs1 := lcu_cs hgb hgf (lcu_val_sub_inj n a.1) (lcu_sub_val_inj n c.1)
  have hcs2 := lcu_cs hgb hgb (lcu_val_sub_inj n a.1) (lcu_sub_val_inj n c.1)
  have hδ : ∑ s : lbc_Box d n, p * lzs_g (lcu_b f) (s.1 - a.1) * lcu_delta (c.1 - s.1) =
      p * lzs_g (lcu_b f) (c.1 - a.1) := by
    rw [Finset.sum_eq_single c]
    · simp [lcu_delta]
    · intro s _ hs
      have : c.1 - s.1 ≠ 0 := sub_ne_zero.mpr fun h => hs (Subtype.ext h.symm)
      simp [lcu_delta, this]
    · intro h; exact absurd (Finset.mem_univ c) h
  have h3 : ∑ s : lbc_Box d n, p * lzs_g (lcu_b f) (s.1 - a.1) * lcu_b f (c.1 - s.1) ≤
      p * lzs_g (lcu_b f) (c.1 - a.1) + Gb * Gf + Gb * Gb := by
    calc ∑ s : lbc_Box d n, p * lzs_g (lcu_b f) (s.1 - a.1) * lcu_b f (c.1 - s.1)
        ≤ ∑ s : lbc_Box d n, (p * lzs_g (lcu_b f) (s.1 - a.1) * lcu_delta (c.1 - s.1) +
            p * lzs_g (lcu_b f) (s.1 - a.1) * (p * lzs_g f (c.1 - s.1)) +
            p * lzs_g (lcu_b f) (s.1 - a.1) * (p * lzs_g (lcu_b f) (c.1 - s.1))) :=
          sum_le_sum fun s _ => by
            have := mul_le_mul_of_nonneg_left (lcu_b_le_three hf0 hf1 hfs hfb (c.1 - s.1))
              (hG0 (s.1 - a.1))
            linarith
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, hδ]
      _ ≤ _ := by linarith
  have h4 := lcu_pgb_le hf0 hf1 hfs hp0 hfb hgf hgb (c.1 - a.1)
  have : Gb * Gf + Gb * Gb = Gb * (Gf + Gb) := by ring
  linarith

end Box

/-! ## F. The two-point function: the first-bond facts and the `ℓ²` norms of `τ` -/

section Tau

open MeasureTheory

variable {d : ℕ}

/-- `τ_p(x) = τ_p(0, x)`. -/
def lcu_tau (d : ℕ) (p : ℝ) : Site d → ℝ := tri_conn d p (origin d)

theorem lcu_tau_nonneg (p : ℝ) (x : Site d) : 0 ≤ lcu_tau d p x := tri_conn_nonneg d p _ _

theorem lcu_tau_le_one (p : ℝ) (x : Site d) : lcu_tau d p x ≤ 1 := anT_conn_le_one p _ _

theorem lcu_tau_even (p : ℝ) (x : Site d) : lcu_tau d p (-x) = lcu_tau d p x := htc_conn_neg p x

theorem lcu_tau_zero {p : ℝ} (hp1 : p ≤ 1) : lcu_tau d p 0 = 1 := tri_conn_self hp1 _

/-- **The first bond, with the origin.** `τ ≤ δ + p g_τ`. -/
theorem lcu_tau_fb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Site d) :
    lcu_tau d p x ≤ lcu_delta x + p * lzs_g (lcu_tau d p) x := by
  have hg : 0 ≤ p * lzs_g (lcu_tau d p) x :=
    mul_nonneg hp0 (sum_nonneg fun j _ => lcu_tau_nonneg p _)
  by_cases hx : x = 0
  · subst hx; rw [lcu_tau_zero hp1]; simp [lcu_delta, hg]
  · have := lzs_firstBond_g (lz2_firstBond (d := d)) hp0 hp1 hx
    simp only [lcu_delta, hx, ↓reduceIte, zero_add]
    exact this

theorem lcu_summable_pg {p : ℝ} (hd : 0 < d) (hp0 : 0 ≤ p) (hp : p < pc d) :
    Summable fun x => (p * lzs_g (lcu_tau d p) x) ^ 2 := by
  have h := lzs_summable_g_sq (lcu_tau d p) (lcu_tau_nonneg p) (lcu_tau_le_one p)
    (tri_summable_conn hd hp0 hp)
  simpa [mul_pow] using h.mul_left (p ^ 2)

/-- **`‖p g_τ‖₂² ≤ 256 β_d`** (the open-bubble estimate of P37-G3b, on `ℤ^d`). -/
theorem lcu_Gf_le (hd : 16 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) :
    ∑' x, (p * lzs_g (lcu_tau d p) x) ^ 2 ≤ 256 * lbc_beta d := by
  have hd0 : 0 < d := by omega
  set f := lcu_tau d p
  have hf0 : ∀ x, 0 ≤ f x := lcu_tau_nonneg p
  have hf1 : ∀ x, f x ≤ 1 := lcu_tau_le_one p
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have heven : ∀ x, f (-x) = f x := lcu_tau_even p
  set c : ℝ := ((2 * π) ^ d)⁻¹ with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  set J : ℝ := ∫ k, (htc_tauHat d p k).re ^ 2 * htc_Dhat k ^ 2 ∂htc_torus d with hJdef
  set I2 : ℝ := ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2 ∂htc_torus d
  set I3 : ℝ := ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 3 ∂htc_torus d
  have hg2 : ∑' x, lzs_g f x ^ 2 = c * ((2 * d) ^ 2 * J) := by
    rw [lzs_tsum_g_sq f hf0 hf1 hfs heven hd0, hJdef, ← integral_const_mul ((2 * (d : ℝ)) ^ 2)]
    congr 1
    congr 1
    funext k
    simp only [htc_tauHat, f, lcu_tau]
    ring
  have hJ0 : 0 ≤ J := integral_nonneg fun k => by positivity
  have hJ : J ≤ 64 * I2 := lzs_integral_bubble_le hd hp0 hp h2
  have hI3 : 0 ≤ I3 := integral_nonneg fun k => div_nonneg
    (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (pow_nonneg (ltb_one_sub_Dhat_nonneg hd0 k) _)
  have hbeta : lbc_beta d = c * (I2 + I3) := by
    unfold lbc_beta; rw [hc, div_eq_inv_mul]
  have hf1' : (2 * d * p) ^ 2 ≤ 4 := by
    have h0 : 0 ≤ 2 * d * p := by positivity
    have : 2 * d * p ≤ 2 := h1
    nlinarith
  have hsq : ∑' x, (p * lzs_g f x) ^ 2 = p ^ 2 * ∑' x, lzs_g f x ^ 2 := by
    rw [← tsum_mul_left]; simp [mul_pow]
  rw [hsq, hg2, hbeta]
  calc p ^ 2 * (c * ((2 * d) ^ 2 * J)) = c * ((2 * d * p) ^ 2 * J) := by ring
    _ ≤ c * (4 * J) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hf1' hJ0) hc0.le
    _ ≤ c * (4 * (64 * I2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJ (by norm_num)) hc0.le
    _ ≤ 256 * (c * (I2 + I3)) := by nlinarith

theorem lcu_summable_tau_sq {p : ℝ} (hd : 0 < d) (hp0 : 0 ≤ p) (hp : p < pc d) :
    Summable fun x => lcu_tau d p x ^ 2 :=
  (tri_summable_conn hd hp0 hp).of_nonneg_of_le (fun x => sq_nonneg _) fun x => by
    have h0 := lcu_tau_nonneg (d := d) p x
    have h1 := lcu_tau_le_one (d := d) p x
    change lcu_tau d p x ^ 2 ≤ lcu_tau d p x
    nlinarith

/-- **`‖τ‖₂² ≤ 1 + ‖p g_τ‖₂²`.** -/
theorem lcu_Nf_le {p : ℝ} (hd : 0 < d) (hp0 : 0 ≤ p) (hp : p < pc d) :
    ∑' x, lcu_tau d p x ^ 2 ≤ 1 + ∑' x, (p * lzs_g (lcu_tau d p) x) ^ 2 := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  rw [← lcu_tsum_delta (d := d)]
  rw [← lcu_summable_delta.tsum_add (lcu_summable_pg hd hp0 hp)]
  refine (lcu_summable_tau_sq hd hp0 hp).tsum_le_tsum (fun x => ?_)
    (lcu_summable_delta.add (lcu_summable_pg hd hp0 hp))
  have hg : 0 ≤ p * lzs_g (lcu_tau d p) x :=
    mul_nonneg hp0 (sum_nonneg fun j _ => lcu_tau_nonneg p _)
  by_cases hx : x = 0
  · subst hx
    rw [lcu_tau_zero hp1]
    have := sq_nonneg (p * lzs_g (lcu_tau d p) 0)
    simp only [lcu_delta, ↓reduceIte, one_pow]
    linarith
  · have := lzs_firstBond_g (lz2_firstBond (d := d)) hp0 hp1 hx
    simp only [lcu_delta, hx, ↓reduceIte, zero_add]
    exact pow_le_pow_left₀ (lcu_tau_nonneg p x) this 2

end Tau

/-! ## G. The bubble function in Fourier: `b̂ = f̂²` -/

section BubbleFourier

open MeasureTheory

variable {d : ℕ} {f : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfs : Summable f)
  (heven : ∀ x, f (-x) = f x)

/-- `(x, a) ↦ (a, x - a)`. -/
def lcu_eqv (d : ℕ) : Site d × Site d ≃ Site d × Site d where
  toFun w := (w.2, w.1 - w.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv w := by simp
  right_inv z := by simp

include hf0 hfs in
theorem lcu_summable_F : Summable fun w : Site d × Site d => f w.2 * f (w.1 - w.2) := by
  have h := htc_summable_prod2 f hf0 hfs
  rw [← (lcu_eqv d).summable_iff] at h
  exact h

include hf0 hfs in
theorem lcu_summable_b : Summable (lcu_b f) := (lcu_summable_F hf0 hfs).prod

include heven in
theorem lcu_b_even (x : Site d) : lcu_b f (-x) = lcu_b f x := by
  unfold lcu_b
  rw [← (Equiv.neg (Site d)).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Equiv.neg_apply]
  rw [heven, show -x - -a = -(x - a) by abel, heven]

include hf0 hfs in
/-- **`b̂ = f̂²`.** -/
theorem lcu_ft_b (k : Fin d → ℝ) : htc_ft (lcu_b f) k = htc_ft f k ^ 2 := by
  rw [lzs_ft_sq f hf0 hfs k]
  set H : Site d × Site d → ℂ := fun w => ((f w.2 * f (w.1 - w.2) : ℝ) : ℂ) * htc_e k w.1
  have hH : Summable H := by
    refine Summable.of_norm ((lcu_summable_F hf0 hfs).congr fun w => ?_)
    simp only [H, norm_mul, htc_norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hf0 _) (hf0 _))]
  have h1 : htc_ft (lcu_b f) k = ∑' x, ∑' a, H (x, a) := by
    unfold htc_ft lcu_b
    refine tsum_congr fun x => ?_
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
  rw [h1, ← hH.tsum_prod, ← (lcu_eqv d).symm.tsum_eq]
  refine tsum_congr fun z => ?_
  simp [H, lcu_eqv]

include hf0 hfs heven in
/-- **Parseval for `b`.** `∑_x b(x)² = (2π)^{-d} ∫ (Re f̂)⁴`. -/
theorem lcu_tsum_b_sq :
    ∑' x, lcu_b f x ^ 2 = ((2 * π) ^ d)⁻¹ * ∫ k, (htc_ft f k).re ^ 4 ∂htc_torus d := by
  have h := lzs_tsum_mul_shift (lcu_b f) (lcu_b_nonneg hf0) (lcu_summable_b hf0 hfs)
    (lcu_b_even heven) 0
  simp only [add_zero] at h
  have hpt : ∀ k, htc_ft (lcu_b f) k ^ 2 * htc_e k 0 = (((htc_ft f k).re ^ 4 : ℝ) : ℂ) := by
    intro k
    rw [lcu_ft_b hf0 hfs, lwm_ft_eq_re f hf0 hfs heven k]
    simp [htc_e, htc_dot]
    ring
  simp_rw [hpt] at h
  rw [integral_complex_ofReal, Complex.ofReal_re] at h
  simpa [sq] using h

include hf0 hf1 hfs heven in
/-- **`‖g_b‖₂²` in Fourier.** `∑_x g_b(x)² = (2π)^{-d} ∫ (Re f̂)⁴ (2d D̂)²` (`f ≤ 1` and
`∑ f > 0`; `lzs_tsum_g_sq` applied to `b / ∑ f ≤ 1`). -/
theorem lcu_tsum_gb_sq (hd : 0 < d) (hB : 0 < ∑' a, f a) :
    ∑' x, lzs_g (lcu_b f) x ^ 2 =
      ((2 * π) ^ d)⁻¹ * ∫ k, (htc_ft f k).re ^ 4 * (2 * d * htc_Dhat k) ^ 2 ∂htc_torus d := by
  set B := ∑' a, f a
  set b' : Site d → ℝ := fun x => lcu_b f x / B
  have hb'0 : ∀ x, 0 ≤ b' x := fun x => div_nonneg (lcu_b_nonneg hf0 x) hB.le
  have hb'1 : ∀ x, b' x ≤ 1 := fun x =>
    (div_le_one hB).2 (lcu_b_le_tsum hf0 hfs hf1 x)
  have hb's : Summable b' := (lcu_summable_b hf0 hfs).div_const B
  have hb'e : ∀ x, b' (-x) = b' x := fun x => by simp only [b', lcu_b_even heven]
  have h := lzs_tsum_g_sq b' hb'0 hb'1 hb's hb'e hd
  have e1 : ∀ x, lzs_g b' x ^ 2 = lzs_g (lcu_b f) x ^ 2 / B ^ 2 := fun x => by
    simp only [lzs_g, b', ← Finset.sum_div, div_pow]
  have hft : ∀ k, htc_ft b' k = htc_ft (lcu_b f) k * ((B⁻¹ : ℝ) : ℂ) := fun k => by
    unfold htc_ft
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    simp only [b', div_eq_mul_inv]; push_cast; ring
  have e2 : ∀ k, (htc_ft b' k).re ^ 2 * (2 * d * htc_Dhat k) ^ 2 =
      (htc_ft f k).re ^ 4 * (2 * d * htc_Dhat k) ^ 2 / B ^ 2 := fun k => by
    rw [hft, lcu_ft_b hf0 hfs, lwm_ft_eq_re f hf0 hfs heven k]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  simp_rw [e1, e2] at h
  rw [tsum_div_const, integral_div] at h
  have hB2 : 0 < B ^ 2 := by positivity
  rw [div_eq_iff hB2.ne'] at h
  rw [h, mul_assoc, div_mul_cancel₀ _ hB2.ne']

include hf0 hf1 hfs in
theorem lcu_summable_b_sq : Summable fun x => lcu_b f x ^ 2 :=
  ((lcu_summable_b hf0 hfs).mul_left (∑' a, f a)).of_nonneg_of_le (fun x => sq_nonneg _)
    fun x => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (lcu_b_le_tsum hf0 hfs hf1 x) (lcu_b_nonneg hf0 x)

include hf0 hf1 hfs in
theorem lcu_summable_gb_sq (hB : 0 < ∑' a, f a) (p : ℝ) :
    Summable fun x => (p * lzs_g (lcu_b f) x) ^ 2 := by
  set B := ∑' a, f a
  set b' : Site d → ℝ := fun x => lcu_b f x / B
  have hb'0 : ∀ x, 0 ≤ b' x := fun x => div_nonneg (lcu_b_nonneg hf0 x) hB.le
  have hb'1 : ∀ x, b' x ≤ 1 := fun x =>
    (div_le_one hB).2 (lcu_b_le_tsum hf0 hfs hf1 x)
  have hb's : Summable b' := (lcu_summable_b hf0 hfs).div_const B
  have h := (lzs_summable_g_sq b' hb'0 hb'1 hb's).mul_left (p ^ 2 * B ^ 2)
  refine h.congr fun x => ?_
  have e1 : lzs_g b' x = lzs_g (lcu_b f) x / B := by
    simp only [lzs_g, b', ← Finset.sum_div]
  rw [e1]
  field_simp

end BubbleFourier

/-! ## H. The `ℓ²` norms of `b` and `p g_b` for `τ_p` -/

section TauBubble

open MeasureTheory

variable {d : ℕ}

/-- **The fourth-power Fourier integrals.** Under `f₂^{abs}(p) ≤ 8` and `d ≥ 32`,
`∫ (Re τ̂)⁴ D̂^{2r} ≤ 4096 ∫ D̂^{2r} / (1 - D̂)⁴`. -/
theorem lcu_integral_re4_le (hd : 32 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h2 : lsb_f2_abs d p ≤ 8) (r : ℕ) :
    ∫ k, (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * r) ∂htc_torus d ≤
      4096 * ∫ k, htc_Dhat k ^ (2 * r) / (1 - htc_Dhat k) ^ 4 ∂htc_torus d := by
  have hd0 : 0 < d := by omega
  obtain ⟨hI, -⟩ := lsb_integral_Dhat_pow_div_le hd0 r 4 (by omega)
  set f := tri_conn d p (origin d)
  have hf0 : ∀ x, 0 ≤ f x := tri_conn_nonneg d p _
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have hcont : Continuous fun k => (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * r) :=
    ((Complex.continuous_re.comp (htc_continuous_ft f hf0 hfs)).pow 4).mul
      (lsb_continuous_Dhat.pow _)
  have hint : Integrable (fun k => (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * r))
      (htc_torus d) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (tri_chi d p ^ 4)
      (Filter.Eventually.of_forall fun k => ?_)
    have hR := lsb_abs_tauHat_re_le hd0 hp0 hp k
    have hD := lsb_abs_Dhat_le hd0 k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have hR4 : |(htc_tauHat d p k).re| ^ 4 ≤ tri_chi d p ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) hR 4
    have hD4 : |htc_Dhat k| ^ (2 * r) ≤ 1 := pow_le_one₀ (abs_nonneg _) hD
    calc _ ≤ tri_chi d p ^ 4 * 1 := mul_le_mul hR4 hD4 (by positivity) (by positivity)
      _ = _ := mul_one _
  rw [← integral_const_mul]
  refine integral_mono_ae hint (hI.const_mul 4096) ?_
  filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with k hk
  have hg : |(htc_tauHat d p k).re| * (1 - htc_Dhat k) ≤ 8 :=
    (ltb_absG_le_f2_abs hd0 hp0 hp k).trans h2
  have hg0 : 0 ≤ |(htc_tauHat d p k).re| * (1 - htc_Dhat k) := mul_nonneg (abs_nonneg _) hk.le
  have h4 : (htc_tauHat d p k).re ^ 4 * (1 - htc_Dhat k) ^ 4 ≤ 4096 := by
    have := pow_le_pow_left₀ hg0 hg 4
    rw [mul_pow, show |(htc_tauHat d p k).re| ^ 4 = (htc_tauHat d p k).re ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]] at this
    linarith
  have hu : 0 < (1 - htc_Dhat k) ^ 4 := by positivity
  have hD0 : 0 ≤ htc_Dhat k ^ (2 * r) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  change (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * r) ≤
    4096 * (htc_Dhat k ^ (2 * r) / (1 - htc_Dhat k) ^ 4)
  rw [mul_div_assoc', le_div_iff₀ hu]
  calc (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * r) * (1 - htc_Dhat k) ^ 4 =
        ((htc_tauHat d p k).re ^ 4 * (1 - htc_Dhat k) ^ 4) * htc_Dhat k ^ (2 * r) := by ring
    _ ≤ 4096 * htc_Dhat k ^ (2 * r) := mul_le_mul_of_nonneg_right h4 hD0

theorem lcu_tsum_tau_pos {p : ℝ} (hd : 0 < d) (hp0 : 0 ≤ p) (hp : p < pc d) :
    0 < ∑' a, lcu_tau d p a := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have h := (tri_summable_conn hd hp0 hp).le_tsum 0 (fun j _ => lcu_tau_nonneg (d := d) p j)
  have h0 : lcu_tau d p 0 = 1 := lcu_tau_zero hp1
  change lcu_tau d p 0 ≤ ∑' a, lcu_tau d p a at h
  linarith

/-- **`‖b‖₂² ≤ 4096 C_{0,4}`** for `τ_p` under `f₂^{abs} ≤ 8`, `d ≥ 32`. -/
theorem lcu_Nb_le (hd : 32 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h2 : lsb_f2_abs d p ≤ 8) :
    ∑' x, lcu_b (lcu_tau d p) x ^ 2 ≤ 4096 * lsb_C 0 4 := by
  have hd0 : 0 < d := by omega
  rw [lcu_tsum_b_sq (lcu_tau_nonneg p) (tri_summable_conn hd0 hp0 hp) (lcu_tau_even p)]
  have hI := lcu_integral_re4_le hd hp0 hp h2 0
  have hA := lsb_avg_Dhat_pow_div_le hd0 0 4 (by omega)
  simp only [mul_zero, pow_zero, mul_one] at hI hA
  have hc : 0 ≤ ((2 * π) ^ d)⁻¹ := by have := Real.pi_pos; positivity
  calc ((2 * π) ^ d)⁻¹ * ∫ k, (htc_ft (lcu_tau d p) k).re ^ 4 ∂htc_torus d
      ≤ ((2 * π) ^ d)⁻¹ * (4096 * ∫ k, 1 / (1 - htc_Dhat k) ^ 4 ∂htc_torus d) :=
        mul_le_mul_of_nonneg_left hI hc
    _ = 4096 * (((2 * π) ^ d)⁻¹ * ∫ k, 1 / (1 - htc_Dhat k) ^ 4 ∂htc_torus d) := by ring
    _ ≤ 4096 * lsb_C 0 4 := by
        refine mul_le_mul_of_nonneg_left (hA.trans_eq ?_) (by norm_num)
        simp

/-- **`‖p g_b‖₂² ≤ 16384 C_{1,4} / d`** for `τ_p` under `2dp ≤ 2`, `f₂^{abs} ≤ 8`, `d ≥ 32`. -/
theorem lcu_Gb_le (hd : 32 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) :
    ∑' x, (p * lzs_g (lcu_b (lcu_tau d p)) x) ^ 2 ≤ 16384 * lsb_C 1 4 / d := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hsq : ∑' x, (p * lzs_g (lcu_b (lcu_tau d p)) x) ^ 2 =
      p ^ 2 * ∑' x, lzs_g (lcu_b (lcu_tau d p)) x ^ 2 := by
    rw [← tsum_mul_left]; simp [mul_pow]
  rw [hsq, lcu_tsum_gb_sq (lcu_tau_nonneg p) (lcu_tau_le_one p) (tri_summable_conn hd0 hp0 hp)
    (lcu_tau_even p) hd0 (lcu_tsum_tau_pos hd0 hp0 hp)]
  have hI := lcu_integral_re4_le hd hp0 hp h2 1
  have hA := lsb_avg_Dhat_pow_div_le hd0 1 4 (by omega)
  have hc : 0 ≤ ((2 * π) ^ d)⁻¹ := by have := Real.pi_pos; positivity
  have hre : ∫ k, (htc_ft (lcu_tau d p) k).re ^ 4 * (2 * d * htc_Dhat k) ^ 2 ∂htc_torus d =
      (2 * d) ^ 2 * ∫ k, (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * 1) ∂htc_torus d := by
    rw [← integral_const_mul]
    congr 1; funext k; simp only [htc_tauHat, lcu_tau]; ring
  rw [hre]
  have hf1' : (2 * d * p) ^ 2 ≤ 4 := by
    have h0 : 0 ≤ 2 * d * p := by positivity
    have : 2 * d * p ≤ 2 := h1
    nlinarith
  have hJ0 : 0 ≤ ∫ k, (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * 1) ∂htc_torus d :=
    integral_nonneg fun k => mul_nonneg (by positivity) (by rw [pow_mul]; positivity)
  calc p ^ 2 * (((2 * π) ^ d)⁻¹ *
        ((2 * d) ^ 2 * ∫ k, (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * 1) ∂htc_torus d))
      = (2 * d * p) ^ 2 * (((2 * π) ^ d)⁻¹ *
          ∫ k, (htc_tauHat d p k).re ^ 4 * htc_Dhat k ^ (2 * 1) ∂htc_torus d) := by ring
    _ ≤ 4 * (((2 * π) ^ d)⁻¹ * (4096 *
          ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 4 ∂htc_torus d)) :=
        mul_le_mul hf1' (mul_le_mul_of_nonneg_left hI hc) (mul_nonneg hc hJ0) (by norm_num)
    _ = 16384 * (((2 * π) ^ d)⁻¹ *
          ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 4 ∂htc_torus d) := by ring
    _ ≤ 16384 * (lsb_C 1 4 / (d : ℝ) ^ 1) := mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = 16384 * lsb_C 1 4 / d := by rw [pow_one, mul_div_assoc]

end TauBubble

/-! ## I. Conjunct (1) of `lcz_DiagramSumsNMu` -/

section Main

variable {d : ℕ}

/-- The triangle constant `c_T = (1 + 256 (C_{1,2} + C_{1,3}))^{1/2} (4096 C_{0,4})^{1/2}`. -/
def lcu_cT : ℝ := √(1 + 256 * (lsb_C 1 2 + lsb_C 1 3)) * √(4096 * lsb_C 0 4)

/-- `c_b = (131072 C_{1,4})^{1/2}`: `‖p g_b‖₂ ≤ c_b β_d^{1/2}`. -/
def lcu_cb : ℝ := √(131072 * lsb_C 1 4)

/-- `κ = 8 + 4 (16 + c_b) + c_b (16 + c_b)`: the bond-path bound is `≤ κ β_d`. -/
def lcu_kappa : ℝ := 8 + 4 * (16 + lcu_cb) + lcu_cb * (16 + lcu_cb)

/-- **The constant of the unweighted closed-loop diagram sums**:
`A₀ = max(c_T² κ, 4 c_T κ)`. -/
def lcu_A0 : ℝ := max (lcu_cT ^ 2 * lcu_kappa) (4 * lcu_cT * lcu_kappa)

theorem lcu_cT_nonneg : 0 ≤ lcu_cT := by unfold lcu_cT; positivity

theorem lcu_cb_nonneg : 0 ≤ lcu_cb := by unfold lcu_cb; positivity

theorem lcu_kappa_nonneg : 0 ≤ lcu_kappa := by
  unfold lcu_kappa; have := lcu_cb_nonneg; positivity

/-- `β_d ≤ C_{1,2} + C_{1,3}` for `d ≥ 24`. -/
theorem lcu_beta_le (hd : 24 ≤ d) : lbc_beta d ≤ lsb_C 1 2 + lsb_C 1 3 := by
  have hd0 : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have h2 := lsb_avg_Dhat_pow_div_le hd0 1 2 (by omega)
  have h3 := lsb_avg_Dhat_pow_div_le hd0 1 3 (by omega)
  have hC2 : lsb_C 1 2 / (d : ℝ) ^ 1 ≤ lsb_C 1 2 := by
    rw [pow_one]; exact div_le_self (lsb_C_pos 1 2).le hdR
  have hC3 : lsb_C 1 3 / (d : ℝ) ^ 1 ≤ lsb_C 1 3 := by
    rw [pow_one]; exact div_le_self (lsb_C_pos 1 3).le hdR
  unfold lbc_beta
  rw [div_eq_inv_mul, mul_add]
  linarith

/-- The bond-path bound in terms of `s = β^{1/2}`. -/
theorem lcu_E_le_kappa {s p r gF gB : ℝ} (hs : 0 ≤ s) (hp : p ≤ 8 * s ^ 2)
    (hpr : p * r ≤ 4 * s) (hF0 : 0 ≤ gF) (hF : gF ≤ 16 * s) (hB0 : 0 ≤ gB)
    (hB : gB ≤ lcu_cb * s) :
    p * (1 + r * (gF + gB)) + gB * (gF + gB) ≤ lcu_kappa * s ^ 2 := by
  have hcb := lcu_cb_nonneg
  have h1 : p * r * (gF + gB) ≤ 4 * s * (16 * s + lcu_cb * s) :=
    mul_le_mul hpr (add_le_add hF hB) (add_nonneg hF0 hB0) (by positivity)
  have h2 : gB * (gF + gB) ≤ lcu_cb * s * (16 * s + lcu_cb * s) :=
    mul_le_mul hB (add_le_add hF hB) (add_nonneg hF0 hB0) (by positivity)
  have h3 : lcu_kappa * s ^ 2 =
      8 * s ^ 2 + 4 * s * (16 * s + lcu_cb * s) + lcu_cb * s * (16 * s + lcu_cb * s) := by
    unfold lcu_kappa; ring
  nlinarith

/-- **The unweighted closed-loop diagram sums on the box**, at one `p`: for `d ≥ 32`,
`0 ≤ p < p_c`, `2dp ≤ 2` and `f₂^{abs}(p) ≤ 8`, every box `Λ_n` and every `N`,
`∑_x top(H_N^{(x)})(0) ≤ (A β_d)^{N+1}` for `A ≥ lcu_A0`. -/
theorem lcu_boxDiagramSums (hd : 32 ≤ d) {A : ℝ} (hA : lcu_A0 ≤ A) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) (n N : ℕ) :
    ∑ x : lbc_Box d n,
        lzd_top (lbc_boxQ d n p) (lzd_t d p n)
          (lcz_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
      (A * lbc_beta d) ^ (N + 1) := by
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
  have hmain := lcu_sum_top_le_TE (lzd_t_nonneg p n) (fun a c => htc_conn_comm p a.1 c.1)
    (lcu_boxQ_nonneg n hp0) (fun a => tri_conn_self hp1 a.1) hT hE (lzd_o d n) N
  refine hmain.trans ?_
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
  have hT0 : 0 ≤ T := by positivity
  have hEn : 0 ≤ E := by positivity
  have hcT := lcu_cT_nonneg
  have hk := lcu_kappa_nonneg
  have hA1 : lcu_cT ^ 2 * lcu_kappa ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : 4 * lcu_cT * lcu_kappa ≤ A := le_trans (le_max_right _ _) hA
  have hx1 : T ^ 2 * E ≤ A * β := by
    calc T ^ 2 * E ≤ lcu_cT ^ 2 * (lcu_kappa * β) :=
          mul_le_mul (pow_le_pow_left₀ hT0 hTc 2) hE0 hEn (by positivity)
      _ = (lcu_cT ^ 2 * lcu_kappa) * β := by ring
      _ ≤ A * β := mul_le_mul_of_nonneg_right hA1 hβ0
  have hx2 : 4 * T * E ≤ A * β := by
    calc 4 * T * E ≤ 4 * lcu_cT * (lcu_kappa * β) :=
          mul_le_mul (by linarith) hE0 hEn (by positivity)
      _ = (4 * lcu_cT * lcu_kappa) * β := by ring
      _ ≤ A * β := mul_le_mul_of_nonneg_right hA2 hβ0
  calc T ^ 2 * E * (4 * T * E) ^ N ≤ (A * β) * (A * β) ^ N :=
        mul_le_mul hx1 (pow_le_pow_left₀ (by positivity) hx2 N) (by positivity)
          ((by positivity : (0 : ℝ) ≤ T ^ 2 * E).trans hx1)
    _ = (A * β) ^ (N + 1) := (pow_succ' _ _).symm

/-- **Named `Prop`: the weighted half of `lcz_DiagramSumsNMu` (P37-H3).** Conjunct (2) of
`lcz_DiagramSumsNMu`, alone: for every box and `N`,
`∑_x (1 - cos k·x) top(H_N^{(x)})(0) ≤ (A β_d)^{max(N,1)} (1 - μ_p D̂(k))`. Not proved here. -/
def lcu_WeightedDiagramSumsNMu (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ n N : ℕ, ∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
        lzd_top (lbc_boxQ d n p) (lzd_t d p n)
          (lcz_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
      (A * lbc_beta d) ^ max N 1 * (1 - lsb_mu d p * htc_Dhat k)

/-- **`lcz_DiagramSumsNMu` from its weighted half**: for `d ≥ 32` and `A ≥ lcu_A0` the
unweighted half holds (`lcu_boxDiagramSums`). -/
theorem lcu_diagramSumsNMu_of_weighted {K A : ℝ} (hd : 32 ≤ d) (hA : lcu_A0 ≤ A)
    (hW : lcu_WeightedDiagramSumsNMu d K A) : lcz_DiagramSumsNMu d K A :=
  fun p hp0 hp h1 h2 h3 n N =>
    ⟨lcu_boxDiagramSums hd hA hp0 hp h1 h2 n N, hW p hp0 hp h1 h2 h3 n N⟩

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from the
weighted closed-loop diagram sums alone** (re-wired `lcz_highDimPercolation_of_diagramSums`):
the unweighted half is proved, so the only hypothesis left is `lcu_WeightedDiagramSumsNMu`. -/
theorem lcu_highDimPercolation_of_weighted {K A : ℝ} (hK : 8000 ≤ K)
    (hA : 288 + 256 * K * lwm_Q ≤ A) (hA0 : lcu_A0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lcu_WeightedDiagramSumsNMu d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lcz_highDimPercolation_of_diagramSums hK hA (d₀ := max d₀ 32) fun d hd =>
    lcu_diagramSumsNMu_of_weighted (le_trans (le_max_right _ _) hd) hA0
      (h d (le_trans (le_max_left _ _) hd))

end Main

end StatMech.Percolation
