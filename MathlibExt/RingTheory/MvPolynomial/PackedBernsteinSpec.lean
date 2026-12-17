/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinSound
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Bitwise

/-!
# The decode contract of the packed Bernstein engine
-/

@[expose] public section

namespace PackedBernstein

open Finset

/-! ### Fields of a natural number -/

/-- Field `i` of width `w` of `x`. -/
def fld (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

/-- The number whose fields of width `w` are `f 0, …, f (n - 1)`. -/
def pk (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (w * i)

theorem testBit_fld (w x i r : ℕ) :
    (fld w x i).testBit r = (decide (r < w) && x.testBit (w * i + r)) := by
  simp [fld, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm r]

theorem fld_lt {w : ℕ} (x i : ℕ) : fld w x i < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem eq_of_fld {w x y : ℕ} (hw : 0 < w) (h : ∀ i, fld w x i = fld w y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro b
  have := congrArg (fun v => Nat.testBit v (b % w)) (h (b / w))
  simp only [testBit_fld, Nat.mod_lt _ hw, decide_true, Bool.true_and] at this
  rwa [Nat.div_add_mod] at this

theorem fld_shiftRight (w x s i : ℕ) : fld w (x >>> (w * s)) i = fld w x (i + s) := by
  simp only [fld, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show w * s + w * i = w * (i + s) by ring]

theorem fld_land (w x y i : ℕ) : fld w (x &&& y) i = fld w x i &&& fld w y i := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [testBit_fld, Nat.testBit_land]
  cases decide (r < w) <;> simp

theorem fld_shiftRight_small {w k : ℕ} (hk : k ≤ w) (x i : ℕ) :
    fld w (x >>> k) i &&& (2 ^ (w - k) - 1) = fld w x i / 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [Nat.testBit_land, testBit_fld, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h : r + k < w
  · simp [show r < w by omega, show r < w - k by omega, h,
      show k + (w * i + r) = w * i + (r + k) by ring]
  · simp [show ¬ r < w - k by omega, h]

theorem fld_add_pow {w a : ℕ} (ha : a < 2 ^ w) (P i : ℕ) :
    fld w (a + 2 ^ w * P) (i + 1) = fld w P i := by
  have : (a + 2 ^ w * P) / 2 ^ w = P := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  simp only [fld, show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul, this]

theorem fld_add_pow_zero {w a : ℕ} (ha : a < 2 ^ w) (P : ℕ) : fld w (a + 2 ^ w * P) 0 = a := by
  simp [fld, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem pk_succ' (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pk w f (n + 1) = f 0 + 2 ^ w * pk w (fun i => f (i + 1)) n := by
  simp only [pk, sum_range_succ', mul_sum, mul_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem pk_lt {w : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) : pk w f n < 2 ^ (w * n) := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ']
    have h1 := ih (f := fun i => f (i + 1)) fun i hi => hf (i + 1) (by omega)
    have h2 : f 0 + 1 ≤ 2 ^ w := hf 0 (by omega)
    calc f 0 + 2 ^ w * pk w (fun i => f (i + 1)) n
        < 2 ^ w + 2 ^ w * pk w (fun i => f (i + 1)) n := by omega
      _ = 2 ^ w * (pk w (fun i => f (i + 1)) n + 1) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (w * (n + 1)) := by ring

theorem fld_pk {w : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (i : ℕ) :
    fld w (pk w f n) i = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp [pk, fld]
  | succ n ih =>
    rw [pk_succ']
    rcases i with _ | i
    · simp [fld_add_pow_zero (hf 0 (by omega))]
    · rw [fld_add_pow (hf 0 (by omega)), ih fun j hj => hf (j + 1) (by omega)]
      simp

theorem fld_eq_zero {w x n : ℕ} (hx : x < 2 ^ (w * n)) {i : ℕ} (hi : n ≤ i) : fld w x i = 0 := by
  have : x / 2 ^ (w * i) = 0 :=
    Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hi)))
  simp [fld, this]

theorem eq_pk {w x n : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n)) : x = pk w (fld w x) n := by
  refine eq_of_fld hw fun i => ?_
  rw [fld_pk (fun i _ => fld_lt x i)]
  split_ifs with h
  · rfl
  · exact fld_eq_zero hx (by omega)

theorem lt_of_fld {w x n : ℕ} (hw : 0 < w) (h : ∀ i, n ≤ i → fld w x i = 0) :
    x < 2 ^ (w * n) := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  have := congrArg (fun v => Nat.testBit v (b % w)) (h (b / w) ((Nat.le_div_iff_mul_le hw).2
    (by rw [mul_comm]; exact hb)))
  simp only [testBit_fld, Nat.mod_lt _ hw, decide_true, Bool.true_and, Nat.div_add_mod,
    Nat.zero_testBit] at this
  exact this

theorem pk_add (w : ℕ) (f g : ℕ → ℕ) (n : ℕ) : pk w f n + pk w g n = pk w (fun i => f i + g i) n := by
  simp only [pk, ← sum_add_distrib, add_mul]

theorem mul_pk (w v : ℕ) (f : ℕ → ℕ) (n : ℕ) : v * pk w f n = pk w (fun i => v * f i) n := by
  simp only [pk, mul_sum, mul_assoc]

theorem rep_eq_pk {w : ℕ} (hw : 0 < w) (n : ℕ) : rep n w = pk w (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  simp only [rep, pk, one_mul, pow_mul, Nat.geomSum_eq h2]

/-- Adding two packed numbers without carries between fields. -/
theorem fld_add {w x y n : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n)) (hy : y < 2 ^ (w * n))
    (h : ∀ i < n, fld w x i + fld w y i < 2 ^ w) :
    (∀ i, fld w (x + y) i = fld w x i + fld w y i) ∧ x + y < 2 ^ (w * n) := by
  have e : x + y = pk w (fun i => fld w x i + fld w y i) n := by
    rw [← pk_add, ← eq_pk hw hx, ← eq_pk hw hy]
  refine ⟨fun i => ?_, by rw [e]; exact pk_lt h⟩
  rw [e, fld_pk h]
  split_ifs with hi
  · rfl
  · rw [fld_eq_zero hx (by omega), fld_eq_zero hy (by omega)]

theorem fld_shiftLeft (w x s i : ℕ) :
    fld w (x <<< (w * s)) i = if s ≤ i then fld w x (i - s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [testBit_fld, Nat.testBit_shiftLeft]
  split_ifs with h
  · simp only [testBit_fld]
    by_cases hr : r < w
    · simp only [hr, decide_true, Bool.true_and]
      have hi : w * i = w * (i - s) + w * s := by rw [← mul_add, Nat.sub_add_cancel h]
      rw [show w * i + r - w * s = w * (i - s) + r by omega]
      simp [show w * s ≤ w * i + r from (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)]
    · simp [hr]
  · simp only [Nat.zero_testBit]
    by_cases hr : r < w
    · have : w * i + r < w * s := by
        calc w * i + r < w * (i + 1) := by rw [mul_add, mul_one]; omega
          _ ≤ w * s := Nat.mul_le_mul_left _ (by omega)
      simp [hr, show ¬ w * i + r ≥ w * s by omega]
    · simp [hr]

/-- Fields of width `w` read through fields of width `w * L`. -/
theorem fld_coarse {w L : ℕ} (hL : 0 < L) (x i : ℕ) :
    fld w x i = fld w (fld (w * L) x (i / L)) (i % L) := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [testBit_fld]
  by_cases hr : r < w
  · have h1 : w * (i % L) + r < w * L := by
      calc w * (i % L) + r < w * (i % L + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ w * L := Nat.mul_le_mul_left _ (Nat.mod_lt _ hL)
    have h2 : w * L * (i / L) + (w * (i % L) + r) = w * i + r := by
      conv_rhs => rw [← Nat.div_add_mod i L]
      ring
    simp [hr, h1, h2]
  · simp [hr]

theorem shiftRight_lt {w x n : ℕ} (hx : x < 2 ^ (w * n)) (s : ℕ) : x >>> s < 2 ^ (w * n) :=
  lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) hx

/-! ### Sums of shifted copies -/

/-- The integer de Casteljau sums: `dcs g j = 2 ^ j` times the depth-`j` value at `1 / 2`. -/
def dcs (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | j + 1 => dcs g j + dcs (fun m => g (m + 1)) j

theorem dcs_add (g h : ℕ → ℕ) (j : ℕ) :
    dcs (fun m => g m + h m) j = dcs g j + dcs h j := by
  induction j generalizing g h with
  | zero => rfl
  | succ j ih => simp only [dcs, ih]; ring

theorem dcs_le {g : ℕ → ℕ} {M : ℕ} (hg : ∀ m, g m ≤ M) (j : ℕ) : dcs g j ≤ 2 ^ j * M := by
  induction j generalizing g with
  | zero => simpa [dcs] using hg 0
  | succ j ih =>
    simp only [dcs, pow_succ]
    have := ih hg
    have := ih (g := fun m => g (m + 1)) fun m => hg _
    nlinarith

theorem dcs_cast (g : ℕ → ℕ) (j : ℕ) :
    (dcs g j : ℝ) = 2 ^ j * bernsteinPolynomial.deCasteljau (1 / 2) (fun m => (g m : ℝ)) j := by
  induction j generalizing g with
  | zero => simp [dcs, bernsteinPolynomial.deCasteljau]
  | succ j ih =>
    simp only [dcs, bernsteinPolynomial.deCasteljau, Nat.cast_add, ih, pow_succ]
    ring

/-- One packed pairwise-sum step. -/
def step (s x : ℕ) : ℕ := x + (x >>> s)

theorem fld_step_iterate {w n st : ℕ} (hw : 0 < w) :
    ∀ (j x M : ℕ), x < 2 ^ (w * n) → (∀ i, fld w x i ≤ M) → 2 ^ j * M < 2 ^ w →
      (step (w * st))^[j] x < 2 ^ (w * n) ∧
      ∀ i, fld w ((step (w * st))^[j] x) i = dcs (fun m => fld w x (i + st * m)) j
  | 0, x, M, hx, _, _ => ⟨hx, fun i => by simp [dcs]⟩
  | j + 1, x, M, hx, hM, hj => by
    have hM2 : 2 * M < 2 ^ w := by
      have : 2 * M ≤ 2 ^ (j + 1) * M := Nat.mul_le_mul_right _ (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    obtain ⟨hf, hlt⟩ := fld_add (n := n) hw hx (shiftRight_lt hx _) fun i _ => by
      rw [fld_shiftRight]; linarith [hM i, hM (i + st)]
    have hf' : ∀ i, fld w (step (w * st) x) i = fld w x i + fld w x (i + st) := fun i => by
      rw [step, hf, fld_shiftRight]
    obtain ⟨h1, h2⟩ := fld_step_iterate hw j (step (w * st) x) (2 * M) hlt
      (fun i => by rw [hf']; linarith [hM i, hM (i + st)])
      (by rw [pow_succ] at hj; linarith)
    refine ⟨by rw [Function.iterate_succ_apply]; exact h1, fun i => ?_⟩
    rw [Function.iterate_succ_apply, h2]
    simp only [hf']
    rw [dcs_add]
    simp only [dcs]
    congr 2
    funext m
    rw [show i + st * m + st = i + st * (m + 1) by ring]

theorem getD_sums (s : ℕ) : ∀ (d x j : ℕ), j ≤ d → (sums s x d).getD j 0 = (step s)^[j] x
  | 0, x, j, hj => by obtain rfl : j = 0 := by omega
                      rfl
  | d + 1, x, 0, _ => rfl
  | d + 1, x, j + 1, hj => by
    rw [sums, List.getD_cons_succ, getD_sums s d _ j (by omega), Function.iterate_succ_apply]
    rfl

theorem foldl_range_add (g : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc j => acc + g j) 0 = ∑ j ∈ range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; rfl

/-- Fields of a finite sum without carries. -/
theorem fld_sum {w n : ℕ} (hw : 0 < w) (g : ℕ → ℕ) :
    ∀ (m : ℕ), (∀ j < m, g j < 2 ^ (w * n)) →
      (∀ i < n, ∑ j ∈ range m, fld w (g j) i < 2 ^ w) →
      (∀ i, fld w (∑ j ∈ range m, g j) i = ∑ j ∈ range m, fld w (g j) i) ∧
        ∑ j ∈ range m, g j < 2 ^ (w * n)
  | 0, _, _ => ⟨fun i => by simp [fld], by simp⟩
  | m + 1, hg, hs => by
    obtain ⟨h1, h2⟩ := fld_sum hw g m (fun j hj => hg j (by omega)) fun i hi =>
      lt_of_le_of_lt (by rw [sum_range_succ]; omega) (hs i hi)
    obtain ⟨h3, h4⟩ := fld_add hw h2 (hg m (by omega)) fun i hi => by
      rw [h1]; simpa [sum_range_succ] using hs i hi
    exact ⟨fun i => by rw [sum_range_succ, h3, h1, sum_range_succ], by rw [sum_range_succ]; exact h4⟩

end PackedBernstein
