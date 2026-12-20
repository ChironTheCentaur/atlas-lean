/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GridTri

/-!
# A kernel-checkable certificate format for the grid test `TriGridCheck`

`TriGridCheck` (Jaswal, Section D.6, "Bounds on 𝓕") quantifies over every choice of grid cells
`pp, X, Y, X', Y', Z` of width `1/D` with `Y` compatible with `(pp, X)` and `Y'` with `(pp, X')`.
At `D = 8000` that is far too many cases to enumerate in the kernel. This file reduces the test to
a Boolean check `TriCert.check` of polynomial size, proved sound once (`TriCert.check_sound`):

* the end values `cellVal` are given by integer functions `cv` (a polynomial in `i`, divided by
  a fixed denominator), and their lower bounds over ranges of cells are read off a binary tree of
  minima (`MinTree`), validated once against `cv`;
* the cells of `p` are covered by blocks `[p₀, p₁]`, and for each block the cells of `x` are
  covered by leaves `[x₀, x₁]`; on a leaf, an integer enclosure `[y₀, y₁]` of every cell `y`
  compatible with some `(pp, X)` of the block and leaf is checked by the two exclusion tests of
  `Compat`, evaluated at bounds of `qMin`, `qMax` and `radT` over the whole box;
* on each leaf the tree minima give `lowA(X) + lowA(Y) ≥ t_A` (and the same for `C`), and on each
  block `lowA(pp) + (m − 1) t_A + n t_C ≥ need`.

The data (blocks, leaves, trees, `need`) are produced by a program from the deposit's
certificate files; nothing about them is trusted.
-/

@[expose] public section

namespace D4Packing.Bridge.TriCert
open Polynomial Finset

/-! ### Exact evaluation of the residual polynomials -/

/-- `U_k(r)` by the three-term recurrence, over `ℚ`. -/
def Uq : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, r => 2 * r
  | k + 2, r => 2 * r * Uq (k + 1) r - Uq k r

/-- `T_k(r)` by the three-term recurrence, over `ℚ`. -/
def Tq : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, r => r
  | k + 2, r => 2 * r * Tq (k + 1) r - Tq k r

theorem U_eval_eq (r : ℚ) : ∀ k : ℕ, (Chebyshev.U ℚ (k : ℤ)).eval r = Uq k r
  | 0 => by simp [Uq]
  | 1 => by simp [Uq]
  | k + 2 => by
    have e : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have e1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Chebyshev.U_add_two, e1, eval_sub, eval_mul, eval_mul, U_eval_eq r (k + 1),
      U_eval_eq r k]
    simp [Uq]

theorem T_eval_eq (r : ℚ) : ∀ k : ℕ, (Chebyshev.T ℚ (k : ℤ)).eval r = Tq k r
  | 0 => by simp [Tq]
  | 1 => by simp [Tq]
  | k + 2 => by
    have e : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have e1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Chebyshev.T_add_two, e1, eval_sub, eval_mul, eval_mul, T_eval_eq r (k + 1),
      T_eval_eq r k]
    simp [Tq]

theorem mixP_eval_q (T : ℕ) (kk : Fin T → ℕ) (ww cc : Fin T → ℚ) (r : ℚ) :
    (mixP T kk ww cc).eval r = 4096 / 81 * ((r + 1) * (r + 1 / 2) * r * (r - 1 / 2)) ^ 2
      - 2 * ∑ s, ww s * cc s / ((kk s : ℚ) + 1) * Uq (kk s) r := by
  unfold mixP hP
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_finsetSum,
    U_eval_eq]
  norm_num

/-- A polynomial given by its monomial coefficients. -/
noncomputable def monoP {n : ℕ} (c : Fin n → ℚ) : ℚ[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ)

theorem monoP_eval {n : ℕ} (c : Fin n → ℚ) (r : ℚ) :
    (monoP c).eval r = ∑ j : Fin n, c j * r ^ (j : ℕ) := by
  simp [monoP, eval_finsetSum]

theorem monoP_dd_eval {n : ℕ} (c : Fin n → ℚ) (r : ℚ) :
    (derivative (derivative (monoP c))).eval r
      = ∑ j : Fin n, c j * ((j : ℕ) : ℚ) * (((j : ℕ) - 1 : ℕ) : ℚ) * r ^ ((j : ℕ) - 1 - 1) := by
  simp only [monoP, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X]

/-- A Chebyshev bound from the monomial coefficients of `g` and the Chebyshev coefficients of
`g″`, compared by evaluation. -/
theorem chebBound_of {n N : ℕ} {g : ℚ[X]} (c : Fin n → ℚ) (a : Fin N → ℚ) (M : ℚ)
    (hg : ∀ r : ℚ, g.eval r = ∑ j : Fin n, c j * r ^ (j : ℕ))
    (hdd : ∀ r : ℚ, ∑ j : Fin n, c j * ((j : ℕ) : ℚ) * (((j : ℕ) - 1 : ℕ) : ℚ)
        * r ^ ((j : ℕ) - 1 - 1) = ∑ k : Fin N, a k * Tq k r)
    (hM : ∑ k, |a k| = M) : ChebBound g M := by
  have hgP : g = monoP c := Polynomial.funext fun r => by rw [hg, monoP_eval]
  refine ⟨N, a, ?_, hM⟩
  refine Polynomial.funext fun r => ?_
  rw [hgP, monoP_dd_eval, hdd, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, T_eval_eq]

/-- The end values `cellVal` from an integer formula: if
`(g(i/D) − M/(8D²))·10⁹ = N(i)/den` for every `i`, then `cellVal g M D i = N(i)/den`. -/
theorem cellVal_eq_of {g : ℚ[X]} {M : ℚ} {D : ℤ} (N : ℤ → ℤ) (den : ℕ)
    (h : ∀ i : ℤ, (g.eval ((i : ℚ) / D) - M / (8 * (D : ℚ) ^ 2)) * 10 ^ 9 = (N i : ℚ) / den)
    (i : ℤ) : cellVal g M D i = N i / (den : ℤ) := by
  unfold cellVal
  rw [h, Rat.floor_intCast_div_natCast]

/-! ### Closed forms of `Uq` and `Tq` up to degree 12 -/

theorem Uq_2 (r : ℚ) : Uq 2 r = 2 * r * Uq 1 r - Uq 0 r := rfl
theorem Uq_3 (r : ℚ) : Uq 3 r = 2 * r * Uq 2 r - Uq 1 r := rfl
theorem Uq_4 (r : ℚ) : Uq 4 r = 2 * r * Uq 3 r - Uq 2 r := rfl
theorem Uq_5 (r : ℚ) : Uq 5 r = 2 * r * Uq 4 r - Uq 3 r := rfl
theorem Uq_6 (r : ℚ) : Uq 6 r = 2 * r * Uq 5 r - Uq 4 r := rfl
theorem Uq_7 (r : ℚ) : Uq 7 r = 2 * r * Uq 6 r - Uq 5 r := rfl
theorem Uq_8 (r : ℚ) : Uq 8 r = 2 * r * Uq 7 r - Uq 6 r := rfl
theorem Uq_9 (r : ℚ) : Uq 9 r = 2 * r * Uq 8 r - Uq 7 r := rfl
theorem Uq_10 (r : ℚ) : Uq 10 r = 2 * r * Uq 9 r - Uq 8 r := rfl
theorem Uq_11 (r : ℚ) : Uq 11 r = 2 * r * Uq 10 r - Uq 9 r := rfl
theorem Uq_12 (r : ℚ) : Uq 12 r = 2 * r * Uq 11 r - Uq 10 r := rfl

theorem Uq_zero (r : ℚ) : Uq 0 r = 1 := rfl
theorem Uq_one (r : ℚ) : Uq 1 r = 2 * r := rfl

theorem Uq_eq_2 (r : ℚ) : Uq 2 r = -1 + 4 * r ^ 2 := by
  rw [Uq_2, Uq_one, Uq_zero]; ring

theorem Uq_eq_3 (r : ℚ) : Uq 3 r = -4 * r + 8 * r ^ 3 := by
  rw [Uq_3, Uq_eq_2, Uq_one]; ring

theorem Uq_eq_4 (r : ℚ) : Uq 4 r = 1 - 12 * r ^ 2 + 16 * r ^ 4 := by
  rw [Uq_4, Uq_eq_3, Uq_eq_2]; ring

theorem Uq_eq_5 (r : ℚ) : Uq 5 r = 6 * r - 32 * r ^ 3 + 32 * r ^ 5 := by
  rw [Uq_5, Uq_eq_4, Uq_eq_3]; ring

theorem Uq_eq_6 (r : ℚ) : Uq 6 r = -1 + 24 * r ^ 2 - 80 * r ^ 4 + 64 * r ^ 6 := by
  rw [Uq_6, Uq_eq_5, Uq_eq_4]; ring

theorem Uq_eq_7 (r : ℚ) : Uq 7 r = -8 * r + 80 * r ^ 3 - 192 * r ^ 5 + 128 * r ^ 7 := by
  rw [Uq_7, Uq_eq_6, Uq_eq_5]; ring

theorem Uq_eq_8 (r : ℚ) : Uq 8 r = 1 - 40 * r ^ 2 + 240 * r ^ 4 - 448 * r ^ 6 + 256 * r ^ 8 := by
  rw [Uq_8, Uq_eq_7, Uq_eq_6]; ring

theorem Uq_eq_9 (r : ℚ) : Uq 9 r = 10 * r - 160 * r ^ 3 + 672 * r ^ 5 - 1024 * r ^ 7 + 512 * r ^ 9
    := by
  rw [Uq_9, Uq_eq_8, Uq_eq_7]; ring

theorem Uq_eq_10 (r : ℚ) : Uq 10 r = -1 + 60 * r ^ 2 - 560 * r ^ 4 + 1792 * r ^ 6 - 2304 * r ^ 8 +
    1024 * r ^ 10 := by
  rw [Uq_10, Uq_eq_9, Uq_eq_8]; ring

theorem Uq_eq_11 (r : ℚ) : Uq 11 r = -12 * r + 280 * r ^ 3 - 1792 * r ^ 5 + 4608 * r ^ 7 - 5120 * r
    ^ 9 + 2048 * r ^ 11 := by
  rw [Uq_11, Uq_eq_10, Uq_eq_9]; ring

theorem Uq_eq_12 (r : ℚ) : Uq 12 r = 1 - 84 * r ^ 2 + 1120 * r ^ 4 - 5376 * r ^ 6 + 11520 * r ^ 8 -
    11264 * r ^ 10 + 4096 * r ^ 12 := by
  rw [Uq_12, Uq_eq_11, Uq_eq_10]; ring

theorem Tq_2 (r : ℚ) : Tq 2 r = 2 * r * Tq 1 r - Tq 0 r := rfl
theorem Tq_3 (r : ℚ) : Tq 3 r = 2 * r * Tq 2 r - Tq 1 r := rfl
theorem Tq_4 (r : ℚ) : Tq 4 r = 2 * r * Tq 3 r - Tq 2 r := rfl
theorem Tq_5 (r : ℚ) : Tq 5 r = 2 * r * Tq 4 r - Tq 3 r := rfl
theorem Tq_6 (r : ℚ) : Tq 6 r = 2 * r * Tq 5 r - Tq 4 r := rfl
theorem Tq_7 (r : ℚ) : Tq 7 r = 2 * r * Tq 6 r - Tq 5 r := rfl
theorem Tq_8 (r : ℚ) : Tq 8 r = 2 * r * Tq 7 r - Tq 6 r := rfl
theorem Tq_9 (r : ℚ) : Tq 9 r = 2 * r * Tq 8 r - Tq 7 r := rfl
theorem Tq_10 (r : ℚ) : Tq 10 r = 2 * r * Tq 9 r - Tq 8 r := rfl
theorem Tq_11 (r : ℚ) : Tq 11 r = 2 * r * Tq 10 r - Tq 9 r := rfl
theorem Tq_12 (r : ℚ) : Tq 12 r = 2 * r * Tq 11 r - Tq 10 r := rfl

theorem Tq_zero (r : ℚ) : Tq 0 r = 1 := rfl
theorem Tq_one (r : ℚ) : Tq 1 r = r := rfl

theorem Tq_eq_2 (r : ℚ) : Tq 2 r = -1 + 2 * r ^ 2 := by
  rw [Tq_2, Tq_one, Tq_zero]; ring

theorem Tq_eq_3 (r : ℚ) : Tq 3 r = -3 * r + 4 * r ^ 3 := by
  rw [Tq_3, Tq_eq_2, Tq_one]; ring

theorem Tq_eq_4 (r : ℚ) : Tq 4 r = 1 - 8 * r ^ 2 + 8 * r ^ 4 := by
  rw [Tq_4, Tq_eq_3, Tq_eq_2]; ring

theorem Tq_eq_5 (r : ℚ) : Tq 5 r = 5 * r - 20 * r ^ 3 + 16 * r ^ 5 := by
  rw [Tq_5, Tq_eq_4, Tq_eq_3]; ring

theorem Tq_eq_6 (r : ℚ) : Tq 6 r = -1 + 18 * r ^ 2 - 48 * r ^ 4 + 32 * r ^ 6 := by
  rw [Tq_6, Tq_eq_5, Tq_eq_4]; ring

theorem Tq_eq_7 (r : ℚ) : Tq 7 r = -7 * r + 56 * r ^ 3 - 112 * r ^ 5 + 64 * r ^ 7 := by
  rw [Tq_7, Tq_eq_6, Tq_eq_5]; ring

theorem Tq_eq_8 (r : ℚ) : Tq 8 r = 1 - 32 * r ^ 2 + 160 * r ^ 4 - 256 * r ^ 6 + 128 * r ^ 8 := by
  rw [Tq_8, Tq_eq_7, Tq_eq_6]; ring

theorem Tq_eq_9 (r : ℚ) : Tq 9 r = 9 * r - 120 * r ^ 3 + 432 * r ^ 5 - 576 * r ^ 7 + 256 * r ^ 9 :=
    by
  rw [Tq_9, Tq_eq_8, Tq_eq_7]; ring

theorem Tq_eq_10 (r : ℚ) : Tq 10 r = -1 + 50 * r ^ 2 - 400 * r ^ 4 + 1120 * r ^ 6 - 1280 * r ^ 8 +
    512 * r ^ 10 := by
  rw [Tq_10, Tq_eq_9, Tq_eq_8]; ring

theorem Tq_eq_11 (r : ℚ) : Tq 11 r = -11 * r + 220 * r ^ 3 - 1232 * r ^ 5 + 2816 * r ^ 7 - 2816 * r
    ^ 9 + 1024 * r ^ 11 := by
  rw [Tq_11, Tq_eq_10, Tq_eq_9]; ring

theorem Tq_eq_12 (r : ℚ) : Tq 12 r = 1 - 72 * r ^ 2 + 840 * r ^ 4 - 3584 * r ^ 6 + 6912 * r ^ 8 -
    6144 * r ^ 10 + 2048 * r ^ 12 := by
  rw [Tq_12, Tq_eq_11, Tq_eq_10]; ring

/-! ### Trees of minima -/

/-- A binary tree of lower bounds of an integer function on a range of integers: the range
`[lo, hi]` of a node is split at `(lo + hi)/2`. -/
inductive MinTree
  | leaf (v : ℤ)
  | node (v : ℤ) (l r : MinTree)

/-- The value at the root. -/
def MinTree.val : MinTree → ℤ
  | leaf v => v
  | node v _ _ => v

/-- The tree is a tree of lower bounds of `f` on `[lo, hi]`. -/
def MinTree.valid (f : ℤ → ℤ) : MinTree → ℤ → ℤ → Bool
  | leaf v, lo, hi => decide (lo = hi) && decide (v ≤ f lo)
  | node v l r, lo, hi => decide (lo < hi) && decide (v ≤ l.val) && decide (v ≤ r.val)
      && l.valid f lo ((lo + hi) / 2) && r.valid f ((lo + hi) / 2 + 1) hi

theorem MinTree.valid_sound (f : ℤ → ℤ) :
    ∀ (t : MinTree) (lo hi : ℤ), t.valid f lo hi = true → ∀ i, lo ≤ i → i ≤ hi → t.val ≤ f i
  | leaf v, lo, hi, h, i, h1, h2 => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hv⟩ := h
    have : i = lo := le_antisymm h2 h1
    subst this; exact hv
  | node v l r, lo, hi, h, i, h1, h2 => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, hl⟩, hr⟩, hvl⟩, hvr⟩ := h
    change v ≤ f i
    rcases le_or_gt i ((lo + hi) / 2) with hi' | hi'
    · exact hl.trans (valid_sound f l _ _ hvl i h1 hi')
    · exact hr.trans (valid_sound f r _ _ hvr i (by omega) h2)

/-- A value above every lower bound used here, for ranges that miss a subtree. -/
def big : ℤ := 2 ^ 200

/-- A lower bound of `f` on `[a, b] ∩ [lo, hi]` read off the tree. -/
def MinTree.query (a b : ℤ) : MinTree → ℤ → ℤ → ℤ
  | leaf v, lo, hi => if b < lo ∨ hi < a then big else v
  | node v l r, lo, hi =>
    if b < lo ∨ hi < a then big
    else if a ≤ lo ∧ hi ≤ b then v
    else min (l.query a b lo ((lo + hi) / 2)) (r.query a b ((lo + hi) / 2 + 1) hi)

theorem MinTree.query_sound (f : ℤ → ℤ) (a b : ℤ) :
    ∀ (t : MinTree) (lo hi : ℤ), t.valid f lo hi = true → ∀ i, a ≤ i → i ≤ b → lo ≤ i →
      i ≤ hi → t.query a b lo hi ≤ f i
  | leaf v, lo, hi, h, i, ha, hb, h1, h2 => by
    simp only [query]
    split_ifs with c1
    · omega
    · exact valid_sound f (leaf v) lo hi h i h1 h2
  | node v l r, lo, hi, h, i, ha, hb, h1, h2 => by
    have hv := valid_sound f (node v l r) lo hi h i h1 h2
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hvl⟩, hvr⟩ := h
    simp only [query]
    split_ifs with c1 c2
    · omega
    · exact hv
    · rcases le_or_gt i ((lo + hi) / 2) with hi' | hi'
      · exact (min_le_left _ _).trans (query_sound f a b l _ _ hvl i ha hb h1 hi')
      · exact (min_le_right _ _).trans (query_sound f a b r _ _ hvr i ha hb (by omega) h2)

/-! ### Covers of ranges -/

/-- `bs` covers `[s, e]` by consecutive intervals `[lo b, hi b]`, each passing `P`. -/
def covers {α : Type} (lo hi : α → ℤ) (P : α → Bool) : ℤ → ℤ → List α → Bool
  | s, e, [] => decide (s = e + 1)
  | s, e, b :: bs =>
    decide (lo b = s) && decide (lo b ≤ hi b) && P b && covers lo hi P (hi b + 1) e bs

theorem covers_le {α : Type} (lo hi : α → ℤ) (P : α → Bool) :
    ∀ (bs : List α) (s e : ℤ), covers lo hi P s e bs = true → s ≤ e + 1
  | [], s, e, h => by
    simp only [covers, decide_eq_true_eq] at h
    omega
  | b :: bs, s, e, h => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, hb⟩, _⟩, hr⟩ := h
    have := covers_le lo hi P bs _ e hr
    omega

theorem covers_sound {α : Type} (lo hi : α → ℤ) (P : α → Bool) :
    ∀ (bs : List α) (s e : ℤ), covers lo hi P s e bs = true → ∀ x, s ≤ x → x ≤ e →
      ∃ b ∈ bs, s ≤ lo b ∧ hi b ≤ e ∧ lo b ≤ x ∧ x ≤ hi b ∧ P b = true
  | [], s, e, h, x, h1, h2 => by
    simp only [covers, decide_eq_true_eq] at h
    omega
  | b :: bs, s, e, h, x, h1, h2 => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, hb⟩, hP⟩, hr⟩ := h
    have he := covers_le lo hi P bs _ e hr
    rcases le_or_gt x (hi b) with hx | hx
    · exact ⟨b, List.mem_cons_self .., by omega, by omega, by omega, hx, hP⟩
    · obtain ⟨c, hc, h⟩ := covers_sound lo hi P bs _ e hr x (by omega) h2
      exact ⟨c, List.mem_cons_of_mem _ hc, by omega, h.2⟩

/-! ### Enclosure of the compatible cells -/

/-- The least of the four products of the corners of `[a₀, a₁] × [b₀, b₁]`. -/
def min4 (a0 a1 b0 b1 : ℤ) : ℤ := min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1))

/-- The largest of the four products of the corners of `[a₀, a₁] × [b₀, b₁]`. -/
def max4 (a0 a1 b0 b1 : ℤ) : ℤ := max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1))

theorem min4_le {a0 a1 b0 b1 a b : ℤ} (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hb0 : b0 ≤ b)
    (hb1 : b ≤ b1) : min4 a0 a1 b0 b1 ≤ a * b := by
  unfold min4
  have h1 : min (a0 * b) (a1 * b) ≤ a * b := by
    rcases le_total 0 b with hb | hb
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have h2 : min (a0 * b0) (a0 * b1) ≤ a0 * b := by
    rcases le_total 0 a0 with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have h3 : min (a1 * b0) (a1 * b1) ≤ a1 * b := by
    rcases le_total 0 a1 with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  refine le_trans ?_ h1
  exact le_min ((min_le_left _ _).trans h2) ((min_le_right _ _).trans h3)

theorem le_max4 {a0 a1 b0 b1 a b : ℤ} (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hb0 : b0 ≤ b)
    (hb1 : b ≤ b1) : a * b ≤ max4 a0 a1 b0 b1 := by
  unfold max4
  have h1 : a * b ≤ max (a0 * b) (a1 * b) := by
    rcases le_total 0 b with hb | hb
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have h2 : a0 * b ≤ max (a0 * b0) (a0 * b1) := by
    rcases le_total 0 a0 with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have h3 : a1 * b ≤ max (a1 * b0) (a1 * b1) := by
    rcases le_total 0 a1 with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  exact h1.trans (max_le (h2.trans (le_max_left _ _)) (h3.trans (le_max_right _ _)))

/-- A lower bound of `qCell X` for `X ∈ [x₀, x₁]`. -/
def qLow (x0 x1 : ℤ) : ℤ := if 1 ≤ x0 then x0 ^ 2 else if x1 + 1 ≤ -1 then (x1 + 1) ^ 2 else 0

theorem qLow_le {x0 x1 X : ℤ} (h0 : x0 ≤ X) (h1 : X ≤ x1) : qLow x0 x1 ≤ qCell X := by
  unfold qLow qCell
  split_ifs with a b c d e <;> first
    | omega
    | nlinarith [min_le_left (X ^ 2) ((X + 1) ^ 2), min_le_right (X ^ 2) ((X + 1) ^ 2),
        le_min (show x0 ^ 2 ≤ X ^ 2 by nlinarith) (show x0 ^ 2 ≤ (X + 1) ^ 2 by nlinarith)]
    | nlinarith [le_min (show (x1 + 1) ^ 2 ≤ X ^ 2 by nlinarith)
        (show (x1 + 1) ^ 2 ≤ (X + 1) ^ 2 by nlinarith)]
    | exact le_min (sq_nonneg _) (sq_nonneg _)

theorem qCell_le_D2 {D X : ℤ} (h1 : -D ≤ X) (h2 : X + 1 ≤ D) : qCell X ≤ D ^ 2 := by
  unfold qCell
  split_ifs
  · positivity
  · exact (min_le_left _ _).trans (by nlinarith)

/-- An upper bound of `radT D pp X` for `pp ∈ [p₀, p₁]` and `X ∈ [x₀, x₁]`. -/
def radHi (D p1 x0 x1 : ℤ) : ℤ := (D ^ 2 - (p1 + 1) ^ 2) * (D ^ 2 - qLow x0 x1)

theorem radT_le {D p0 p1 x0 x1 pp X : ℤ} (hp0 : -D ≤ p0) (hp : p0 ≤ pp) (hp1 : pp ≤ p1)
    (hp1' : p1 + 1 ≤ 0) (hx0 : x0 ≤ X) (hx1 : X ≤ x1) (hX0 : -D ≤ X) (hX1 : X + 1 ≤ D) :
    radT D pp X ≤ radHi D p1 x0 x1 := by
  unfold radT radHi
  have hq := qLow_le hx0 hx1
  have hqD := qCell_le_D2 hX0 hX1
  have hA0 : 0 ≤ D ^ 2 - (pp + 1) ^ 2 := by nlinarith
  have hA : D ^ 2 - (pp + 1) ^ 2 ≤ D ^ 2 - (p1 + 1) ^ 2 := by nlinarith
  have hB0 : 0 ≤ D ^ 2 - qLow x0 x1 := by linarith
  calc (D ^ 2 - (pp + 1) ^ 2) * (D ^ 2 - qCell X)
      ≤ (D ^ 2 - (pp + 1) ^ 2) * (D ^ 2 - qLow x0 x1) :=
        mul_le_mul_of_nonneg_left (by linarith) hA0
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hB0

/-- The first exclusion of `Compat` at the cell `Y` with `qMin ≥ Q` and `radT ≤ R`. -/
def exclLo (D Q R Y : ℤ) : Bool :=
  decide (0 ≤ Q - (Y + 1) * D) && decide (R ≤ (Q - (Y + 1) * D) ^ 2)

/-- The second exclusion of `Compat` at the cell `Y` with `qMax ≤ Q` and `radT ≤ R`. -/
def exclHi (D Q R Y : ℤ) : Bool := decide (0 < Y * D - Q) && decide (R < (Y * D - Q) ^ 2)

theorem compat_ge {D pp X Y Q R Y0 : ℤ} (hD : 0 < D) (hQ : Q ≤ qMin pp X)
    (hR : radT D pp X ≤ R) (he : exclLo D Q R Y0 = true) (hc : Compat D pp X Y) : Y0 < Y := by
  simp only [exclLo, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨h1, h2⟩ := he
  by_contra hY
  replace hY := not_lt.mp hY
  apply hc.1
  have hm : Q - (Y0 + 1) * D ≤ qMin pp X - (Y + 1) * D := by nlinarith
  refine ⟨by linarith, ?_⟩
  calc radT D pp X ≤ R := hR
    _ ≤ (Q - (Y0 + 1) * D) ^ 2 := h2
    _ ≤ _ := pow_le_pow_left₀ h1 hm 2

theorem compat_le {D pp X Y Q R Y1 : ℤ} (hD : 0 < D) (hQ : qMax pp X ≤ Q)
    (hR : radT D pp X ≤ R) (he : exclHi D Q R Y1 = true) (hc : Compat D pp X Y) : Y < Y1 := by
  simp only [exclHi, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨h1, h2⟩ := he
  by_contra hY
  replace hY := not_lt.mp hY
  apply hc.2
  have hm : Y1 * D - Q ≤ Y * D - qMax pp X := by nlinarith
  refine ⟨by linarith, ?_⟩
  calc radT D pp X ≤ R := hR
    _ < (Y1 * D - Q) ^ 2 := h2
    _ ≤ _ := pow_le_pow_left₀ h1.le hm 2

/-! ### The certificate -/

/-- A leaf: the cells `x ∈ [x₀, x₁]`, and an enclosure `[y₀, y₁]` of the compatible cells `y`. -/
structure Leaf where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ

/-- A block of cells `p ∈ [p₀, p₁]` with its targets and its covers of the cells of `x`. -/
structure Block where
  p0 : ℤ
  p1 : ℤ
  tA : ℤ
  tC : ℤ
  la : List Leaf
  lc : List Leaf

/-- The test of one leaf for the block `[p₀, p₁]`: the enclosure `[y₀, y₁]` is right, and
`lowX + lowY ≥ t` on it, read off the tree `tr` of the end values on `[lo, hi]`. -/
def leafOK (D pd ad lo hi : ℤ) (tr : MinTree) (p0 p1 t : ℤ) (l : Leaf) : Bool :=
  (decide (l.y0 ≤ pd) ||
      exclLo D (min4 p0 (p1 + 1) (l.x0 + 1) (l.x1 + 1)) (radHi D p1 l.x0 l.x1) (l.y0 - 1))
    && (decide (ad - 1 ≤ l.y1) ||
      exclHi D (max4 p0 (p1 + 1) l.x0 l.x1) (radHi D p1 l.x0 l.x1) (l.y1 + 1))
    && (decide (l.y1 < l.y0) ||
      decide (t ≤ tr.query l.x0 (l.x1 + 1) lo hi + tr.query l.y0 (l.y1 + 1) lo hi))

/-- The test of one block. -/
def blockOK (D pd ad : ℤ) (m n : ℕ) (need : ℤ) (trA trC : MinTree) (loA loC : ℤ) (b : Block) :
    Bool :=
  covers Leaf.x0 Leaf.x1 (leafOK D pd ad loA ad trA b.p0 b.p1 b.tA) pd (ad - 1) b.la
    && covers Leaf.x0 Leaf.x1 (leafOK D pd ad loC ad trC b.p0 b.p1 b.tC) pd (ad - 1) b.lc
    && decide (need ≤ trA.query b.p0 (b.p1 + 1) loA ad + ((m : ℤ) - 1) * b.tA + (n : ℤ) * b.tC)

/-- The whole certificate: the trees are trees of lower bounds of the end values `cvA` on
`[−D, ad]` and `cvC`, `cvD` on `[pd, ad]`, and the blocks cover the cells `[−D, pd − 1]` of `p`. -/
def check (D pd ad : ℤ) (m n : ℕ) (need : ℤ) (cvA cvC cvD : ℤ → ℤ) (trA trC trD : MinTree)
    (bs : List Block) : Bool :=
  trA.valid cvA (-D) ad && trC.valid cvC pd ad && trD.valid cvD pd ad
    && covers Block.p0 Block.p1 (blockOK D pd ad m n need trA trC (-D) pd) (-D) (pd - 1) bs

theorem cellLow_ge {g : ℚ[X]} {M : ℚ} {D : ℤ} {cv : ℤ → ℤ} (hcv : ∀ i, cellVal g M D i = cv i)
    {tr : MinTree} {lo hi : ℤ} (htr : tr.valid cv lo hi = true) {a b i : ℤ} (ha : a ≤ i)
    (hb : i ≤ b) (hlo : lo ≤ i) (hhi : i + 1 ≤ hi) :
    tr.query a (b + 1) lo hi ≤ cellLow g M D i := by
  unfold cellLow
  rw [hcv, hcv]
  exact le_min (MinTree.query_sound cv _ _ tr lo hi htr i ha (by omega) hlo (by omega))
    (MinTree.query_sound cv _ _ tr lo hi htr (i + 1) (by omega) (by omega) (by omega) hhi)

/-- On a leaf that passes `leafOK`, every compatible pair of cells has lower values summing to
at least the target. -/
theorem leaf_sound {g : ℚ[X]} {M : ℚ} {D pd ad lo : ℤ} {cv : ℤ → ℤ}
    (hcv : ∀ i, cellVal g M D i = cv i) {tr : MinTree} (htr : tr.valid cv lo ad = true)
    (hD : 0 < D) (hlo : lo ≤ pd) (hadD : ad ≤ D) (hpdD : -D ≤ pd)
    {p0 p1 t : ℤ} {l : Leaf} (hl : leafOK D pd ad lo ad tr p0 p1 t l = true)
    (hp0 : -D ≤ p0) (hp1 : p1 + 1 ≤ 0) (hx0 : pd ≤ l.x0) (hx1 : l.x1 < ad)
    {pp X Y : ℤ} (hpp0 : p0 ≤ pp) (hpp1 : pp ≤ p1) (hX0 : l.x0 ≤ X) (hX1 : X ≤ l.x1)
    (hY0 : pd ≤ Y) (hY1 : Y < ad) (hc : Compat D pp X Y) :
    t ≤ cellLow g M D X + cellLow g M D Y := by
  simp only [leafOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨hlow, hhigh⟩, hval⟩ := hl
  have hR := radT_le (D := D) hp0 hpp0 hpp1 hp1 hX0 hX1 (by omega) (by omega)
  have hQlo : min4 p0 (p1 + 1) (l.x0 + 1) (l.x1 + 1) ≤ qMin pp X := by
    unfold qMin
    exact le_min (min4_le hpp0 (by omega) (by omega) (by omega))
      (min4_le (by omega) (by omega) (by omega) (by omega))
  have hQhi : qMax pp X ≤ max4 p0 (p1 + 1) l.x0 l.x1 := by
    unfold qMax
    exact max_le (le_max4 hpp0 (by omega) hX0 hX1) (le_max4 (by omega) (by omega) hX0 hX1)
  have hYlo : l.y0 ≤ Y := by
    rcases hlow with h | h
    · omega
    · have := compat_ge hD hQlo hR h hc; omega
  have hYhi : Y ≤ l.y1 := by
    rcases hhigh with h | h
    · omega
    · have := compat_le hD hQhi hR h hc; omega
  rcases hval with h | h
  · omega
  · refine h.trans (add_le_add ?_ ?_)
    · exact cellLow_ge hcv htr hX0 hX1 (by omega) (by omega)
    · exact cellLow_ge hcv htr hYlo hYhi (by omega) (by omega)

/-- The certificate is sound: if `check` passes and the final rational inequality holds, the grid
test `TriGridCheck` holds. -/
theorem check_sound {T : ℕ} {kk : Fin T → ℕ} {vv ww : Fin T → ℚ} {m n : ℕ} {D pd ad : ℤ} {B : ℚ}
    {MA MC MD : ℚ} (hm : 1 ≤ m) (hD : 0 < D) (hpd0 : pd ≤ 0) (hpdD : -D < pd) (hadD : ad ≤ D)
    (hA : ChebBound (mixP T kk ww fun _ => 1) MA) (hC : ChebBound (mixP T kk ww vv) MC)
    (hDD : ChebBound (mixP T kk ww fun s => vv s ^ 2) MD) {cvA cvC cvD : ℤ → ℤ}
    (hcvA : ∀ i, cellVal (mixP T kk ww fun _ => 1) MA D i = cvA i)
    (hcvC : ∀ i, cellVal (mixP T kk ww vv) MC D i = cvC i)
    (hcvD : ∀ i, cellVal (mixP T kk ww fun s => vv s ^ 2) MD D i = cvD i)
    {need : ℤ} {trA trC trD : MinTree} {bs : List Block}
    (hchk : check D pd ad m n need cvA cvC cvD trA trC trD bs = true)
    (hB : B ≤ -(∑ s, ww s * (2 * (m : ℚ) + (n : ℚ) * vv s ^ 2))
      + ((m : ℚ) * need + (n : ℚ) * ((n : ℚ) - 1) / 2 * trD.val) / 10 ^ 9) :
    TriGridCheck T kk vv ww m n D pd ad B := by
  simp only [check, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hvA, hvC⟩, hvD⟩, hcov⟩ := hchk
  refine ⟨MA, MC, MD, hA, hC, hDD, ?_⟩
  intro pp X Y X' Y' Z hpp1 hpp2 hX1 hX2 hY1 hY2 hX'1 hX'2 hY'1 hY'2 hZ1 hZ2 c1 c2
  obtain ⟨b, -, hb0, hb1, hbp0, hbp1, hbok⟩ :=
    covers_sound _ _ _ bs _ _ hcov pp hpp1 (by omega)
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at hbok
  obtain ⟨⟨hla, hlc⟩, hneed⟩ := hbok
  obtain ⟨la, -, hla0, hla1, hXa0, hXa1, hlaok⟩ := covers_sound _ _ _ _ _ _ hla X hX1 (by omega)
  obtain ⟨lc, -, hlc0, hlc1, hXc0, hXc1, hlcok⟩ :=
    covers_sound _ _ _ _ _ _ hlc X' hX'1 (by omega)
  have hAB := leaf_sound hcvA hvA hD (by omega) hadD (by omega) hlaok hb0 (by omega) hla0
    (by omega) hbp0 hbp1 hXa0 hXa1 hY1 hY2 c1
  have hCC := leaf_sound hcvC hvC hD le_rfl hadD (by omega) hlcok hb0 (by omega) hlc0
    (by omega) hbp0 hbp1 hXc0 hXc1 hY'1 hY'2 c2
  have hP := cellLow_ge hcvA hvA hbp0 hbp1 (by omega) (by omega) (a := b.p0) (b := b.p1)
  have hZ : trD.val ≤ cellLow (mixP T kk ww fun s => vv s ^ 2) MD D Z := by
    unfold cellLow
    rw [hcvD, hcvD]
    exact le_min (MinTree.valid_sound _ _ _ _ hvD Z hZ1 (by omega))
      (MinTree.valid_sound _ _ _ _ hvD (Z + 1) (by omega) (by omega))
  set LA := fun i => cellLow (mixP T kk ww fun _ => 1) MA D i
  set LC := fun i => cellLow (mixP T kk ww vv) MC D i
  set LD := cellLow (mixP T kk ww fun s => vv s ^ 2) MD D Z
  have hm1 : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hsum : need ≤ LA pp + ((m : ℤ) - 1) * (LA X + LA Y) + (n : ℤ) * (LC X' + LC Y') := by
    have h1 := mul_le_mul_of_nonneg_left hAB hm1
    have h2 := mul_le_mul_of_nonneg_left hCC (Int.natCast_nonneg n)
    simp only [LA, LC] at *
    linarith
  have hsumQ : ((need : ℤ) : ℚ) ≤ ((LA pp + ((m : ℤ) - 1) * (LA X + LA Y)
      + (n : ℤ) * (LC X' + LC Y') : ℤ) : ℚ) := by exact_mod_cast hsum
  have hZQ : ((trD.val : ℤ) : ℚ) ≤ ((LD : ℤ) : ℚ) := by exact_mod_cast hZ
  have hn2 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℚ) ≤ n := by exact_mod_cast h
      positivity
  have hmQ : (0 : ℚ) ≤ (m : ℚ) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hsumQ hmQ
  have k2 := mul_le_mul_of_nonneg_left hZQ hn2
  push_cast at k1 k2 ⊢
  simp only [LA, LC, LD] at k1 k2
  have : (m : ℚ) * need + (n : ℚ) * ((n : ℚ) - 1) / 2 * trD.val
      ≤ (m : ℚ) * ((cellLow (mixP T kk ww fun _ => 1) MA D pp : ℚ)
          + ((m : ℚ) - 1) * ((cellLow (mixP T kk ww fun _ => 1) MA D X : ℚ)
            + (cellLow (mixP T kk ww fun _ => 1) MA D Y : ℚ))
          + (n : ℚ) * ((cellLow (mixP T kk ww vv) MC D X' : ℚ)
            + (cellLow (mixP T kk ww vv) MC D Y' : ℚ)))
        + (n : ℚ) * ((n : ℚ) - 1) / 2
          * (cellLow (mixP T kk ww fun s => vv s ^ 2) MD D Z : ℚ) := by
    linarith
  have h10 : (0 : ℚ) < 10 ^ 9 := by norm_num
  have := div_le_div_of_nonneg_right this h10.le
  linarith

end D4Packing.Bridge.TriCert
