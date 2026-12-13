/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Mixed Admissible Pair Realizability in Descartes' Rule of Signs

We refute Conjecture 7 of Shapiro's polynomial problem list (Forsgård–Kostov–Shapiro,
`AMR-021-0012`), which asked whether every sign pattern `σ` and every Descartes-admissible pair
`(pos, neg)` with `pos > 0` and `neg > 0` is realizable by a real polynomial with simple real roots.

Following Gati–Kostov–Tarchi (*Comptes Rendus Mathématique* 362 (2024), 863–881, Theorem 8,
extending Kostov 2019 and Cheriha–Gati–Kostov 2019), we show that the palindromic degree-11 sign
pattern `Σ_{1, 5, 5, 1} = (+, -, -, -, -, -, +, +, +, +, +, -)` (from leading to constant term)
is not realizable with the admissible pair `(pos, neg) = (1, 8)`.

## Proof outline
1. Any realizing polynomial `q` of degree 11 with 1 simple positive root `r > 0` and 8 simple
   negative roots `-x_i < 0` rescales via `X ↦ r X` to a monic degree-11 polynomial
   `Q = (X - 1)(X² - u X + v) ∏_{i : Fin 8} (X + y_i)` with `y_i > 0`, `u² < 4 v`, and the same
   coefficient sign pattern `Σ_{1, 5, 5, 1}`.
2. By reciprocal reversal (`y'_i = y_i⁻¹`, `u' = u / v`, `v' = v⁻¹`), which preserves the
   palindromic sign pattern `Σ_{1, 5, 5, 1}` and swaps `e₁ = ∑ y_i` with `E₁ = ∑ y_i⁻¹` while
   `e₁ E₁ ≥ 64`, we may assume `e₁ ≥ 8`.
3. From `Q.coeff 10 < 0` (`u > e₁ - 1`), `Q.coeff 1 > 0` (`(E₁ - 1) v < u`), and `u² < 4 v`, we
   obtain `(E₁ - 1)(e₁ - 1) < 4` whenever `E₁ > 1`. This immediately contradicts `e₁ E₁ ≥ 64` for
   `8 ≤ e₁ ≤ 50`, and contradicts `E₁ > 1 + 49 / e₁` when `e₁ > 50` and some `y_i ≤ 1`.
4. When `e₁ > 50` and all `y_i > 1`, the inequality `Q.coeff 7 < 0` together with `u² < 4 v` forces
   `h(u) := (e₂ - e₁) u² - 4 (e₃ - e₂) u + 4 (e₄ - e₃) < 0`. Since `2 e₂ ≥ 7 e₁` and `e₁ e₂ ≥ 3 e₃`,
   `h` is strictly increasing on `[e₁ - 1, ∞)`, so `h(e₁ - 1) < 0`. Yet an exact cubic polynomial
   identity shows `h(e₁ - 1)` increases in each variable `y_i ≥ 1`, so
   `h(e₁ - 1) ≥ Φ(1, …, 1) = 252 > 0`, contradiction.
-/

namespace MathlibExt.Algebra.DescartesSignPatternRefutation

open Polynomial Finset

/-- The palindromic degree-11 sign pattern `Σ_{1, 5, 5, 1}` (indexed from `x⁰` to `x¹¹`):
`- + + + + + - - - - - +`. -/
@[expose] public def sigma11 : Fin 12 → Bool := fun k =>
  if k.1 = 0 then false
  else if k.1 ≤ 5 then true
  else if k.1 ≤ 10 then false
  else true

/-- Product `∏ i ∈ s, (X + C (y i))` of linear factors. -/
private noncomputable def linProd {ι : Type*} (s : Finset ι) (y : ι → ℝ) : Polynomial ℝ :=
  ∏ i ∈ s, (X + C (y i))

private lemma linProd_monic {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (linProd s y).Monic :=
  Polynomial.monic_prod_of_monic s _ fun i _ => Polynomial.monic_X_add_C (y i)

private lemma linProd_natDegree {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (linProd s y).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linProd]
  | @insert a s ha ih =>
    rw [linProd, Finset.prod_insert ha, ← linProd]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C (y a)).ne_zero
      (linProd_monic s y).ne_zero, Polynomial.natDegree_X_add_C, ih,
      Finset.card_insert_of_notMem ha]
    omega

private lemma linProd_coeff_card {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (linProd s y).coeff s.card = 1 := by
  rw [← linProd_natDegree s y]
  exact (linProd_monic s y).leadingCoeff

private lemma linProd_coeff_gt {ι : Type*} (s : Finset ι) (y : ι → ℝ) {k : ℕ} (hk : s.card < k) :
    (linProd s y).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [linProd_natDegree]; exact hk)

private lemma coeff_X_add_C_mul (a : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    ((X + C a) * p).coeff k = (if k = 0 then 0 else p.coeff (k - 1)) + a * p.coeff k := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul]

/-- The `k`-th elementary symmetric polynomial of `{y i | i ∈ s}` read from `linProd s y`. -/
private noncomputable def esymm {ι : Type*} (s : Finset ι) (y : ι → ℝ) (k : ℕ) : ℝ :=
  if k ≤ s.card then (linProd s y).coeff (s.card - k) else 0

private lemma esymm_zero {ι : Type*} (s : Finset ι) (y : ι → ℝ) : esymm s y 0 = 1 := by
  simp [esymm, linProd_coeff_card]

private lemma esymm_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (y : ι → ℝ) (k : ℕ) :
    esymm (insert a s) y (k + 1) = esymm s y (k + 1) + y a * esymm s y k := by
  have hprod : linProd (insert a s) y = (X + C (y a)) * linProd s y := by
    simp only [linProd, Finset.prod_insert ha]
  have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
  by_cases hk : k + 1 ≤ s.card
  · have hk1 : k + 1 ≤ s.card + 1 := by omega
    have hk0 : k ≤ s.card := by omega
    simp only [esymm, hprod, hcard, hk1, hk, hk0, ↓reduceIte]
    rw [coeff_X_add_C_mul]
    have hsub2 : s.card + 1 - (k + 1) = s.card - k := by omega
    have hne : s.card - k ≠ 0 := by omega
    have hsub1 : s.card - k - 1 = s.card - (k + 1) := by omega
    rw [hsub2]
    simp only [hne, ↓reduceIte, hsub1]
  · by_cases hk0 : k = s.card
    · subst hk0
      simp only [esymm, hprod, hcard, hk, le_refl, ↓reduceIte, Nat.sub_self]
      rw [coeff_X_add_C_mul]
      simp
    · have hk1 : ¬ k + 1 ≤ s.card + 1 := by omega
      have hk2 : ¬ k ≤ s.card := by omega
      simp [esymm, hcard, hk1, hk, hk2]

private lemma esymm_one {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    esymm s y 1 = ∑ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [esymm]
  | @insert a s ha ih =>
    rw [esymm_insert ha y 0, ih, esymm_zero, mul_one, Finset.sum_insert ha, add_comm]

private lemma esymm_sq_sub_two_esymm_two {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (esymm s y 1) ^ 2 - 2 * esymm s y 2 = ∑ i ∈ s, (y i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [esymm]
  | @insert a s ha ih =>
    rw [esymm_insert ha y 0, esymm_insert ha y 1, esymm_zero, mul_one, Finset.sum_insert ha]
    linarith [ih]

private lemma esymm_nonneg {ι : Type*} (s : Finset ι) {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i)
    (k : ℕ) : 0 ≤ esymm s y k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [esymm_zero]
    | succ k => simp [esymm]
  | @insert a s ha ih =>
    cases k with
    | zero => simp [esymm_zero]
    | succ k =>
      rw [esymm_insert ha]
      have ha0 : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
      exact add_nonneg (ih hs0 (k + 1)) (mul_nonneg ha0 (ih hs0 k))

private lemma two_esymm_two_ge {ι : Type*} (s : Finset ι) {y : ι → ℝ} (hy : ∀ i ∈ s, 1 ≤ y i) :
    ((s.card : ℝ) - 1) * esymm s y 1 ≤ 2 * esymm s y 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [esymm]
  | @insert a s ha ih =>
    have ha1 : 1 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hs1 : ∀ i ∈ s, 1 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs1
    have he1_ge : (s.card : ℝ) ≤ esymm s y 1 := by
      rw [esymm_one]
      calc
        (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ s, y i := Finset.sum_le_sum fun i hi => hs1 i hi
    rw [esymm_insert ha y 0, esymm_insert ha y 1, esymm_zero, mul_one,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma three_esymm_three_le {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    3 * esymm s y 3 ≤ esymm s y 1 * esymm s y 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [esymm]
  | @insert a s ha ih =>
    have ha0 : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs0
    have hsq : 0 ≤ (esymm s y 1) ^ 2 - 2 * esymm s y 2 := by
      rw [esymm_sq_sub_two_esymm_two]
      exact Finset.sum_nonneg fun i _ => sq_nonneg (y i)
    have he1 : 0 ≤ esymm s y 1 := esymm_nonneg s hs0 1
    rw [esymm_insert ha y 0, esymm_insert ha y 1, esymm_insert ha y 2, esymm_zero, mul_one]
    norm_num
    nlinarith [mul_nonneg (sq_nonneg (y a)) he1]

private lemma linProd_coeff_zero {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (linProd s y).coeff 0 = ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linProd]
  | @insert a s ha ih =>
    rw [linProd, Finset.prod_insert ha, ← linProd, coeff_X_add_C_mul, Finset.prod_insert ha, ih]
    simp

private lemma linProd_coeff_one {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, y i ≠ 0) :
    (linProd s y).coeff 1 = (∏ i ∈ s, y i) * ∑ i ∈ s, (y i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linProd, Polynomial.coeff_one]
  | @insert a s ha ih =>
    have ha0 : y a ≠ 0 := hy a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, y i ≠ 0 := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    rw [linProd, Finset.prod_insert ha, ← linProd, coeff_X_add_C_mul]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, linProd_coeff_zero, ih hs0,
      Finset.prod_insert ha, Finset.sum_insert ha]
    field_simp

/-- Cauchy–Schwarz / AM–HM lower bound `(∑ y_i) (∑ y_i⁻¹) ≥ |s|²` for positive reals. -/
private lemma sum_mul_sum_inv_ge {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 < y i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, y i) * ∑ i ∈ s, (y i)⁻¹ := by
  have hdiff : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (y i - y j) ^ 2 / (y i * y j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      div_nonneg (sq_nonneg _) (mul_pos (hy i hi) (hy j hj)).le
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (y i - y j) ^ 2 / (y i * y j) =
      2 * ((∑ i ∈ s, y i) * ∑ i ∈ s, (y i)⁻¹ - (s.card : ℝ) ^ 2) := by
    have hterm : ∀ i ∈ s, ∀ j ∈ s,
        (y i - y j) ^ 2 / (y i * y j) = y i * (y j)⁻¹ + y j * (y i)⁻¹ - 2 := fun i hi j hj => by
      have hi0 : y i ≠ 0 := (hy i hi).ne'
      have hj0 : y j ≠ 0 := (hy j hj).ne'
      field_simp
      ring
    calc
      ∑ i ∈ s, ∑ j ∈ s, (y i - y j) ^ 2 / (y i * y j)
        = ∑ i ∈ s, ∑ j ∈ s, (y i * (y j)⁻¹ + y j * (y i)⁻¹ - 2) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
      _ = (∑ i ∈ s, ∑ j ∈ s, y i * (y j)⁻¹) + (∑ i ∈ s, ∑ j ∈ s, y j * (y i)⁻¹) -
            ∑ i ∈ s, ∑ j ∈ s, (2 : ℝ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ s, y i) * (∑ j ∈ s, (y j)⁻¹) + (∑ j ∈ s, y j) * (∑ i ∈ s, (y i)⁻¹) -
            2 * (s.card : ℝ) ^ 2 := by
            congr 1
            · congr 1
              · rw [Finset.sum_mul_sum]
              · rw [Finset.sum_comm, Finset.sum_mul_sum]
            · simp [sq, mul_comm, mul_assoc]
      _ = 2 * ((∑ i ∈ s, y i) * ∑ i ∈ s, (y i)⁻¹ - (s.card : ℝ) ^ 2) := by ring
  linarith

/-- The Gati–Kostov–Tarchi discriminant expression `Φ(y) = h(e₁ - 1)` for 8 positive variables. -/
private noncomputable def phi (y : Fin 8 → ℝ) : ℝ :=
  (esymm Finset.univ y 2 - esymm Finset.univ y 1) * (esymm Finset.univ y 1 - 1) ^ 2 -
    4 * (esymm Finset.univ y 3 - esymm Finset.univ y 2) * (esymm Finset.univ y 1 - 1) +
    4 * (esymm Finset.univ y 4 - esymm Finset.univ y 3)

/-- Replacing a single coordinate `y k ≥ 1` by `1` does not increase `phi y`. -/
private lemma phi_update_one_le (y : Fin 8 → ℝ) (k : Fin 8) (hy : ∀ i, 1 ≤ y i) :
    phi (Function.update y k 1) ≤ phi y := by
  let s : Finset (Fin 8) := Finset.univ.erase k
  have hk_not : k ∉ s := Finset.notMem_erase k Finset.univ
  have hins : insert k s = Finset.univ := Finset.insert_erase (Finset.mem_univ k)
  let f1 := esymm s y 1
  let f2 := esymm s y 2
  let f3 := esymm s y 3
  let f4 := esymm s y 4
  have hup_eq : ∀ j, esymm s (Function.update y k 1) j = esymm s y j := fun j => by
    simp only [esymm, linProd]
    have hprod : ∏ i ∈ s, (X + C (Function.update y k 1 i)) = ∏ i ∈ s, (X + C (y i)) :=
      Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod]
  have he_y : ∀ j,
      esymm Finset.univ y (j + 1) = esymm s y (j + 1) + y k * esymm s y j := fun j => by
    rw [← hins, esymm_insert hk_not]
  have he_1 : ∀ j, esymm Finset.univ (Function.update y k 1) (j + 1) =
      esymm s y (j + 1) + esymm s y j := fun j => by
    rw [← hins, esymm_insert hk_not, Function.update_self, one_mul, hup_eq, hup_eq]
  have h1y : esymm Finset.univ y 1 = f1 + y k := by simpa [f1, esymm_zero] using he_y 0
  have h2y : esymm Finset.univ y 2 = f2 + y k * f1 := by simpa [f1, f2] using he_y 1
  have h3y : esymm Finset.univ y 3 = f3 + y k * f2 := by simpa [f2, f3] using he_y 2
  have h4y : esymm Finset.univ y 4 = f4 + y k * f3 := by simpa [f3, f4] using he_y 3
  have h1u : esymm Finset.univ (Function.update y k 1) 1 = f1 + 1 := by
    simpa [f1, esymm_zero] using he_1 0
  have h2u : esymm Finset.univ (Function.update y k 1) 2 = f2 + f1 := by
    simpa [f1, f2] using he_1 1
  have h3u : esymm Finset.univ (Function.update y k 1) 3 = f3 + f2 := by
    simpa [f2, f3] using he_1 2
  have h4u : esymm Finset.univ (Function.update y k 1) 4 = f4 + f3 := by
    simpa [f3, f4] using he_1 3
  let d : ℝ := y k - 1
  let A : ℝ := f1 - 1
  let B : ℝ := f1 ^ 2 - 2 * f2 + 1
  have hdiff : phi y - phi (Function.update y k 1) =
      (A + 3) * (A + B) * d + (A ^ 2 + 6 * A + 3 * B) / 2 * d ^ 2 + A * d ^ 3 := by
    dsimp only [phi, A, B, d]
    rw [h1y, h2y, h3y, h4y, h1u, h2u, h3u, h4u]
    ring
  have hd : 0 ≤ d := sub_nonneg.mpr (hy k)
  have hf1 : 7 ≤ f1 := by
    dsimp only [f1]
    rw [esymm_one]
    have hcard : s.card = 7 := by
      simp [s]
    calc
      (7 : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ i ∈ s, y i := Finset.sum_le_sum fun i _ => hy i
  have hA : 6 ≤ A := by dsimp only [A]; linarith
  have hB : 1 ≤ B := by
    dsimp only [B, f1, f2]
    have hsq : 0 ≤ (esymm s y 1) ^ 2 - 2 * esymm s y 2 := by
      rw [esymm_sq_sub_two_esymm_two]
      exact Finset.sum_nonneg fun i _ => sq_nonneg (y i)
    linarith
  have h1 : 0 ≤ (A + 3) * (A + B) * d := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hd
  have h2 : 0 ≤ (A ^ 2 + 6 * A + 3 * B) / 2 * d ^ 2 := by nlinarith [sq_nonneg d]
  have h3 : 0 ≤ A * d ^ 3 := by positivity
  linarith

private lemma phi_ones : phi (fun _ : Fin 8 => (1 : ℝ)) = 252 := by
  have hprod : linProd (Finset.univ : Finset (Fin 8)) (fun _ => (1 : ℝ)) = (X + 1) ^ 8 := by
    simp [linProd]
  have he : ∀ k ≤ 8, esymm (Finset.univ : Finset (Fin 8)) (fun _ => (1 : ℝ)) k =
      ((X + 1 : Polynomial ℝ) ^ 8).coeff (8 - k) := fun k hk => by
    simp [esymm, hk, hprod]
  have hexp : (X + 1 : Polynomial ℝ) ^ 8 =
      X ^ 8 + 8 * X ^ 7 + 28 * X ^ 6 + 56 * X ^ 5 + 70 * X ^ 4 +
        56 * X ^ 3 + 28 * X ^ 2 + 8 * X + 1 := by ring
  have hc : ∀ k ≤ 8, esymm (Finset.univ : Finset (Fin 8)) (fun _ => (1 : ℝ)) k =
      (X ^ 8 + 8 * X ^ 7 + 28 * X ^ 6 + 56 * X ^ 5 + 70 * X ^ 4 +
        56 * X ^ 3 + 28 * X ^ 2 + 8 * X + 1 : Polynomial ℝ).coeff (8 - k) := fun k hk => by
    rw [he k hk, hexp]
  have h1 : esymm (Finset.univ : Finset (Fin 8)) (fun _ => (1 : ℝ)) 1 = 8 := by
    rw [hc 1 (by decide)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h2 : esymm (Finset.univ : Finset (Fin 8)) (fun _ => (1 : ℝ)) 2 = 28 := by
    rw [hc 2 (by decide)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h3 : esymm (Finset.univ : Finset (Fin 8)) (fun _ => (1 : ℝ)) 3 = 56 := by
    rw [hc 3 (by decide)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h4 : esymm (Finset.univ : Finset (Fin 8)) (fun _ => (1 : ℝ)) 4 = 70 := by
    rw [hc 4 (by decide)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  dsimp only [phi]
  rw [h1, h2, h3, h4]
  norm_num

private lemma phi_pos_of_ge_one (y : Fin 8 → ℝ) (hy : ∀ i, 1 ≤ y i) : 0 < phi y := by
  let step : ℕ → (Fin 8 → ℝ) := fun m i => if i.1 < m then 1 else y i
  have hstep_ge : ∀ m i, 1 ≤ step m i := fun m i => by
    dsimp only [step]
    split_ifs
    · exact le_rfl
    · exact hy i
  have hstep_le : ∀ m : ℕ, m ≤ 8 → phi (step m) ≤ phi y := by
    intro m hm
    induction m with
    | zero =>
      have h0 : step 0 = y := by funext i; simp [step]
      rw [h0]
    | succ m ih =>
      have hm8 : m < 8 := by omega
      have hupd : step (m + 1) = Function.update (step m) ⟨m, hm8⟩ 1 := by
        funext i
        by_cases hi : i = ⟨m, hm8⟩
        · subst hi; simp [step]
        · rw [Function.update_of_ne hi]
          dsimp only [step]
          have hne : i.1 ≠ m := fun h => hi (Fin.ext h)
          have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
          simp [hiff]
      rw [hupd]
      exact le_trans (phi_update_one_le (step m) ⟨m, hm8⟩ (hstep_ge m)) (ih (by omega))
  have h8 : step 8 = fun _ => 1 := by
    funext i
    simp [step, i.2]
  have hle := hstep_le 8 le_rfl
  rw [h8, phi_ones] at hle
  linarith

/-- Coefficient reversal of degree `n`: `(revPoly n p).coeff k = p.coeff (n - k)` for `k ≤ n`. -/
private noncomputable def revPoly (n : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), C (p.coeff (n - k)) * X ^ k

private lemma revPoly_coeff (n : ℕ) (p : Polynomial ℝ) (k : ℕ) :
    (revPoly n p).coeff k = if k ≤ n then p.coeff (n - k) else 0 := by
  have hsum : (revPoly n p).coeff k =
      ∑ j ∈ Finset.range (n + 1), (C (p.coeff (n - j)) * X ^ j).coeff k := by
    simp [revPoly]
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      have hne : k ≠ b := hb.symm
      simp [hne]
    · intro h; exact absurd hmem h
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_le : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : k ≠ b := by omega
    simp [hne]

private lemma revPoly_mul {m n : ℕ} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    revPoly (m + n) (p * q) = revPoly m p * revPoly n q := by
  ext k
  rw [revPoly_coeff]
  by_cases hk : k ≤ m + n
  · simp only [hk, ↓reduceIte, Polynomial.coeff_mul]
    let A := (Finset.antidiagonal (m + n - k)).filter fun x => x.1 ≤ m ∧ x.2 ≤ n
    let B := (Finset.antidiagonal k).filter fun x => x.1 ≤ m ∧ x.2 ≤ n
    have hA : ∑ x ∈ Finset.antidiagonal (m + n - k), p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ A, p.coeff x.1 * q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      by_cases h1 : x.1 ≤ m
      · have h2 : n < x.2 := hnot hx h1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
      · have h1' : m < x.1 := Nat.lt_of_not_le h1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1'), zero_mul]
    have hB : ∑ x ∈ Finset.antidiagonal k, (revPoly m p).coeff x.1 * (revPoly n q).coeff x.2 =
        ∑ x ∈ B, p.coeff (m - x.1) * q.coeff (n - x.2) := by
      have hsub : ∑ x ∈ Finset.antidiagonal k,
            (revPoly m p).coeff x.1 * (revPoly n q).coeff x.2 =
          ∑ x ∈ B, (revPoly m p).coeff x.1 * (revPoly n q).coeff x.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        by_cases h1 : x.1 ≤ m
        · have h2 : ¬ x.2 ≤ n := Nat.not_le_of_lt (hnot hx h1)
          rw [revPoly_coeff n q x.2]; simp [h2]
        · rw [revPoly_coeff m p x.1]; simp [h1]
      rw [hsub]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h12 := (Finset.mem_filter.mp hx).2
      rw [revPoly_coeff m p x.1, revPoly_coeff n q x.2]
      simp [h12.1, h12.2]
    rw [hA, hB]
    refine Finset.sum_bij (fun x _ => (m - x.1, n - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hsum, h1, h2⟩
      rw [Finset.mem_antidiagonal] at hsum
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have he1 : m - x₁.1 = m - x₂.1 := congrArg Prod.fst heq
      have he2 : n - x₁.2 = n - x₂.2 := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hsum, h1, h2⟩
      rw [Finset.mem_antidiagonal] at hsum
      refine ⟨(m - y.1, n - y.2), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega),
        by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩
    · intro x hx
      have h12 := (Finset.mem_filter.mp hx).2
      have hm : m - (m - x.1) = x.1 := by omega
      have hn : n - (n - x.2) = x.2 := by omega
      simp [hm, hn]
  · simp only [hk, ↓reduceIte, Polynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    by_cases h1 : x.1 ≤ m
    · have h2 : ¬ x.2 ≤ n := by omega
      rw [revPoly_coeff n q x.2]; simp [h2]
    · rw [revPoly_coeff m p x.1]; simp [h1]

private lemma revPoly_linProd {ι : Type*} (s : Finset ι) {y : ι → ℝ} (hy : ∀ i ∈ s, y i ≠ 0) :
    revPoly s.card (linProd s y) = C (∏ i ∈ s, y i) * linProd s (fun i => (y i)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    rw [revPoly_coeff]
    cases k with
    | zero => simp [linProd]
    | succ k => simp [linProd, Polynomial.coeff_one]
  | @insert a s ha ih =>
    have ha0 : y a ≠ 0 := hy a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, y i ≠ 0 := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have h1 : revPoly 1 (X + C (y a)) = C (y a) * (X + C (y a)⁻¹) := by
      ext k
      rw [revPoly_coeff]
      match k with
      | 0 => simp [ha0]
      | 1 => simp
      | k + 2 => simp [Polynomial.coeff_X]
    have hprod_inv : linProd (insert a s) (fun i => (y i)⁻¹) =
        (X + C (y a)⁻¹) * linProd s (fun i => (y i)⁻¹) := by
      simp only [linProd, Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha, add_comm, linProd, Finset.prod_insert ha, ← linProd,
      revPoly_mul (by rw [Polynomial.natDegree_X_add_C]) (by rw [linProd_natDegree]),
      h1, ih hs0, Finset.prod_insert ha, map_mul, hprod_inv]
    ring

/-- Core algebraic impossibility assuming `e₁ ≥ 8`. -/
private lemma no_realization_ge_eight {y : Fin 8 → ℝ} {u v : ℝ}
    (hy_pos : ∀ i, 0 < y i) (hdisc : u ^ 2 < 4 * v)
    (he1_ge : 8 ≤ ∑ i : Fin 8, y i)
    (ha10 : (esymm Finset.univ y 1 - 1) - u < 0)
    (ha7 : (esymm Finset.univ y 4 - esymm Finset.univ y 3) -
      (esymm Finset.univ y 3 - esymm Finset.univ y 2) * u +
      (esymm Finset.univ y 2 - esymm Finset.univ y 1) * v < 0)
    (ha1 : 0 < u + (1 - ∑ i : Fin 8, (y i)⁻¹) * v) : False := by
  let e1 := esymm Finset.univ y 1
  let e2 := esymm Finset.univ y 2
  let e3 := esymm Finset.univ y 3
  let e4 := esymm Finset.univ y 4
  let E1 := ∑ i : Fin 8, (y i)⁻¹
  have he1_eq : e1 = ∑ i : Fin 8, y i := esymm_one Finset.univ y
  have he1_8 : 8 ≤ e1 := by rwa [he1_eq]
  have hu_gt : e1 - 1 < u := by linarith
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by nlinarith
  have hprod64 : 64 ≤ e1 * E1 := by
    have h := sum_mul_sum_inv_ge (Finset.univ : Finset (Fin 8)) (fun i _ => hy_pos i)
    have hc : ((Finset.univ : Finset (Fin 8)).card : ℝ) = 8 := by simp
    rw [hc, ← he1_eq] at h
    linarith
  have hE1_bound : 1 < E1 → (E1 - 1) * (e1 - 1) < 4 := by
    intro hE1
    have h1 : (E1 - 1) * v < u := by linarith
    have h2 : (E1 - 1) * u ^ 2 < 4 * u := by nlinarith
    have h3 : (E1 - 1) * u < 4 := by nlinarith
    nlinarith
  by_cases h50 : e1 ≤ 50
  · have hE1_gt : 1 < E1 := by nlinarith
    have h4 := hE1_bound hE1_gt
    nlinarith
  · push Not at h50
    by_cases hall : ∀ i : Fin 8, 1 ≤ y i
    · have h2e2 : 7 * e1 ≤ 2 * e2 := by
        have h := two_esymm_two_ge (Finset.univ : Finset (Fin 8)) (fun i _ => hall i)
        have hc : ((Finset.univ : Finset (Fin 8)).card : ℝ) = 8 := by simp
        rw [hc] at h
        linarith
      have h3e3 : 3 * e3 ≤ e1 * e2 :=
        three_esymm_three_le (Finset.univ : Finset (Fin 8)) (fun i _ => (hy_pos i).le)
      have he2_gt_e1 : e1 < e2 := by linarith
      have hslope : 2 * (e3 - e2) < (e2 - e1) * (e1 - 1) := by nlinarith
      have hphi_pos : 0 < phi y := phi_pos_of_ge_one y hall
      have hquad_neg : (e2 - e1) * u ^ 2 - 4 * (e3 - e2) * u + 4 * (e4 - e3) < 0 := by
        nlinarith
      let t : ℝ := u - (e1 - 1)
      have ht_pos : 0 < t := by dsimp only [t]; linarith
      have hquad_exp : (e2 - e1) * u ^ 2 - 4 * (e3 - e2) * u + 4 * (e4 - e3) =
          phi y + 2 * t * ((e2 - e1) * (e1 - 1) - 2 * (e3 - e2)) + (e2 - e1) * t ^ 2 := by
        dsimp only [phi, e1, e2, e3, e4, t]
        ring
      have hterm1 : 0 < 2 * t * ((e2 - e1) * (e1 - 1) - 2 * (e3 - e2)) := by nlinarith
      have hterm2 : 0 < (e2 - e1) * t ^ 2 := by nlinarith [sq_pos_of_pos ht_pos]
      linarith
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      let s : Finset (Fin 8) := Finset.univ.erase i₀
      have hi₀_mem : i₀ ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ i₀
      have hcard7 : (s.card : ℝ) = 7 := by simp [s]
      have hsum_s_lt : ∑ i ∈ s, y i < e1 := by
        rw [he1_eq, ← Finset.add_sum_erase _ _ hi₀_mem]
        linarith [hy_pos i₀]
      have hsum_s_pos : 0 < ∑ i ∈ s, y i :=
        Finset.sum_pos (fun i _ => hy_pos i) ⟨⟨(i₀.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_erase.mpr ⟨by
            intro h
            have hval := congrArg Fin.val h
            dsimp at hval
            omega, Finset.mem_univ _⟩⟩
      have h49 : 49 ≤ (∑ i ∈ s, y i) * ∑ i ∈ s, (y i)⁻¹ := by
        have h := sum_mul_sum_inv_ge s (fun i _ => hy_pos i)
        rw [hcard7] at h
        linarith
      have hinv_s : 49 / e1 < ∑ i ∈ s, (y i)⁻¹ := by
        rw [div_lt_iff₀ (by linarith)]
        have hpos_inv : 0 < ∑ i ∈ s, (y i)⁻¹ := by nlinarith
        nlinarith
      have hinv_i0 : 1 < (y i₀)⁻¹ := one_lt_inv_iff₀.mpr ⟨hy_pos i₀, hi₀⟩
      have hE1_split : E1 = (y i₀)⁻¹ + ∑ i ∈ s, (y i)⁻¹ :=
        (Finset.add_sum_erase _ (fun i => (y i)⁻¹) hi₀_mem).symm
      have hE1_lb : 1 + 49 / e1 < E1 := by linarith
      have hE1_gt : 1 < E1 := by
        have : 0 < 49 / e1 := by positivity
        linarith
      have h4 := hE1_bound hE1_gt
      have h49_bound : 49 / e1 * (e1 - 1) < 4 := by nlinarith
      have h49_clear : 49 * (e1 - 1) < 4 * e1 := by
        have hmul := mul_lt_mul_of_pos_right h49_bound (show 0 < e1 by linarith)
        have hsimp : 49 / e1 * (e1 - 1) * e1 = 49 * (e1 - 1) := by field_simp
        linarith
      linarith

/-- Coefficient formulas for `Q = (X - 1)(X² - u X + v) ∏ (X + y_i)`. -/
private lemma factored_coeffs (y : Fin 8 → ℝ) (u v : ℝ) :
    let Q := (X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y
    Q.coeff 10 = (esymm Finset.univ y 1 - 1) - u ∧
    Q.coeff 7 = (esymm Finset.univ y 4 - esymm Finset.univ y 3) -
      (esymm Finset.univ y 3 - esymm Finset.univ y 2) * u +
      (esymm Finset.univ y 2 - esymm Finset.univ y 1) * v ∧
    Q.coeff 1 = (linProd Finset.univ y).coeff 0 * (u + v) -
      (linProd Finset.univ y).coeff 1 * v := by
  intro Q
  let P := linProd Finset.univ y
  have hcubic : (X - 1) * (X ^ 2 - C u * X + C v) =
      X ^ 3 - C (u + 1) * X ^ 2 + C (v + u) * X - C v := by
    simp only [map_add, map_one]
    ring
  have hQ : Q = X ^ 3 * P - C (u + 1) * (X ^ 2 * P) + C (v + u) * (X * P) - C v * P := by
    dsimp only [Q, P]
    rw [hcubic]
    ring
  have hcP : ∀ k ≤ 8, P.coeff (8 - k) = esymm Finset.univ y k := fun k hk => by
    simp [esymm, P, hk]
  have hc8 : P.coeff 8 = 1 := by simpa [P] using linProd_coeff_card (Finset.univ : Finset (Fin 8)) y
  have hc9 : P.coeff 9 = 0 := linProd_coeff_gt Finset.univ y (by simp)
  have hc10 : P.coeff 10 = 0 := linProd_coeff_gt Finset.univ y (by simp)
  have hXpow : ∀ (m k : ℕ), (X ^ m * P).coeff k = if m ≤ k then P.coeff (k - m) else 0 :=
    fun m k => Polynomial.coeff_X_pow_mul' P m k
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, hXpow]
    have h7 : P.coeff 7 = esymm Finset.univ y 1 := hcP 1 (by decide)
    simp [hc8, hc9, hc10, h7]
    ring
  · rw [hQ]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, hXpow]
    have h4 : P.coeff 4 = esymm Finset.univ y 4 := hcP 4 (by decide)
    have h5 : P.coeff 5 = esymm Finset.univ y 3 := hcP 3 (by decide)
    have h6 : P.coeff 6 = esymm Finset.univ y 2 := hcP 2 (by decide)
    have h7 : P.coeff 7 = esymm Finset.univ y 1 := hcP 1 (by decide)
    simp [h4, h5, h6, h7]
    ring
  · rw [hQ]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, hXpow]
    simp
    ring

/-- Impossibility for any factored polynomial `(X - 1)(X² - u X + v) ∏ (X + y_i)` with
palindromic sign pattern `Σ_{1, 5, 5, 1}`. -/
private lemma no_factored_realization {y : Fin 8 → ℝ} {u v : ℝ}
    (hy_pos : ∀ i, 0 < y i) (hdisc : u ^ 2 < 4 * v)
    (hsign : ∀ k : Fin 12,
      0 < ((X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y).coeff k ↔
        sigma11 k = true)
    (hnz : ∀ k : Fin 12,
      ((X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y).coeff k ≠ 0) : False := by
  have hQ_neg : ∀ k : Fin 12, sigma11 k = false →
      ((X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y).coeff k < 0 := fun k hk => by
    have hnot : ¬ 0 < ((X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y).coeff k := by
      rw [hsign k, hk]; decide
    exact lt_of_le_of_ne (not_lt.mp hnot) (hnz k)
  have hQ_pos : ∀ k : Fin 12, sigma11 k = true →
      0 < ((X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y).coeff k := fun k hk =>
    (hsign k).mpr hk
  by_cases he1 : 8 ≤ ∑ i : Fin 8, y i
  · obtain ⟨hc10, hc7, hc1⟩ := factored_coeffs y u v
    have h10 : (esymm Finset.univ y 1 - 1) - u < 0 := by
      rw [← hc10]; exact hQ_neg ⟨10, by decide⟩ (by decide)
    have h7 : (esymm Finset.univ y 4 - esymm Finset.univ y 3) -
        (esymm Finset.univ y 3 - esymm Finset.univ y 2) * u +
        (esymm Finset.univ y 2 - esymm Finset.univ y 1) * v < 0 := by
      rw [← hc7]; exact hQ_neg ⟨7, by decide⟩ (by decide)
    have h1_raw : 0 < (linProd Finset.univ y).coeff 0 * (u + v) -
        (linProd Finset.univ y).coeff 1 * v := by
      rw [← hc1]; exact hQ_pos ⟨1, by decide⟩ (by decide)
    rw [linProd_coeff_zero, linProd_coeff_one Finset.univ (fun i _ => (hy_pos i).ne')] at h1_raw
    have hprod_pos : 0 < ∏ i : Fin 8, y i := Finset.prod_pos fun i _ => hy_pos i
    have h1 : 0 < u + (1 - ∑ i : Fin 8, (y i)⁻¹) * v := by nlinarith
    exact no_realization_ge_eight hy_pos hdisc he1 h10 h7 h1
  · push Not at he1
    have hv_pos : 0 < v := by nlinarith
    let y' : Fin 8 → ℝ := fun i => (y i)⁻¹
    let u' : ℝ := u / v
    let v' : ℝ := v⁻¹
    have hy'_pos : ∀ i, 0 < y' i := fun i => inv_pos.mpr (hy_pos i)
    have hdisc' : u' ^ 2 < 4 * v' := by
      dsimp only [u', v']
      have h1 : (u / v) ^ 2 = u ^ 2 / v ^ 2 := div_pow u v 2
      rw [h1, div_lt_iff₀ (sq_pos_of_pos hv_pos)]
      have h2 : 4 * v⁻¹ * v ^ 2 = 4 * v := by field_simp
      linarith
    have he1'_ge : 8 ≤ ∑ i : Fin 8, y' i := by
      have h := sum_mul_sum_inv_ge (Finset.univ : Finset (Fin 8)) (fun i _ => hy_pos i)
      have hc : ((Finset.univ : Finset (Fin 8)).card : ℝ) = 8 := by simp
      rw [hc] at h
      have hsum_pos : 0 < ∑ i : Fin 8, y i :=
        Finset.sum_pos (fun i _ => hy_pos i) Finset.univ_nonempty
      dsimp only [y']
      nlinarith
    let Q := (X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y
    let Q' := (X - 1) * (X ^ 2 - C u' * X + C v') * linProd Finset.univ y'
    have hdeg1 : (X - 1 : Polynomial ℝ).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℝ) |>.le
    have hdeg2 : (X ^ 2 - C u * X + C v : Polynomial ℝ).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · simp
    have hdeg3 : ((X - 1) * (X ^ 2 - C u * X + C v) : Polynomial ℝ).natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_mul_le) (by omega)
    have hrev1 : revPoly 1 (X - 1 : Polynomial ℝ) = -(X - 1) := by
      ext k
      rw [revPoly_coeff]
      match k with
      | 0 => simp [Polynomial.coeff_one]
      | 1 => simp [Polynomial.coeff_one]
      | k + 2 => simp [Polynomial.coeff_one, Polynomial.coeff_X]
    have hrev2 : revPoly 2 (X ^ 2 - C u * X + C v : Polynomial ℝ) =
        C v * (X ^ 2 - C u' * X + C v') := by
      ext k
      rw [revPoly_coeff]
      match k with
      | 0 => simp [v', hv_pos.ne']
      | 1 =>
        simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, Polynomial.coeff_add,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X_one, Polynomial.coeff_C_succ, u']
        norm_num
        field_simp
      | 2 =>
        simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_add,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C_succ]
        norm_num
      | k + 3 =>
        have hk : ¬ k + 3 ≤ 2 := by omega
        simp only [hk, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_add,
          Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_C_succ]
        have h1 : k + 3 ≠ 2 := by omega
        simp [h1]
    have hrevP : revPoly 8 (linProd Finset.univ y) =
        C (∏ i : Fin 8, y i) * linProd Finset.univ y' := by
      simpa [y'] using revPoly_linProd (Finset.univ : Finset (Fin 8)) fun i _ => (hy_pos i).ne'
    have hrevQ : revPoly 11 Q = C (-(v * ∏ i : Fin 8, y i)) * Q' := by
      have h11 : (11 : ℕ) = (1 + 2) + 8 := rfl
      dsimp only [Q, Q']
      rw [h11, revPoly_mul hdeg3 (by rw [linProd_natDegree]; simp),
        revPoly_mul hdeg1 hdeg2, hrev1, hrev2, hrevP, map_neg, map_mul]
      ring
    have hcoeff_rel : ∀ k ≤ 11, Q.coeff (11 - k) = -(v * ∏ i : Fin 8, y i) * Q'.coeff k := by
      intro k hk
      have h := congrArg (fun p : Polynomial ℝ => p.coeff k) hrevQ
      rw [revPoly_coeff, Polynomial.coeff_C_mul] at h
      simpa [hk] using h
    have hscale_pos : 0 < v * ∏ i : Fin 8, y i :=
      mul_pos hv_pos (Finset.prod_pos fun i _ => hy_pos i)
    obtain ⟨hc10, hc7, hc1⟩ := factored_coeffs y' u' v'
    have h10' : Q'.coeff 10 < 0 := by
      have h := hcoeff_rel 10 (by decide)
      have hpos : 0 < Q.coeff 1 := hQ_pos ⟨1, by decide⟩ (by decide)
      nlinarith
    have h7' : Q'.coeff 7 < 0 := by
      have h := hcoeff_rel 7 (by decide)
      have hpos : 0 < Q.coeff 4 := hQ_pos ⟨4, by decide⟩ (by decide)
      nlinarith
    have h1' : 0 < Q'.coeff 1 := by
      have h := hcoeff_rel 1 (by decide)
      have hneg : Q.coeff 10 < 0 := hQ_neg ⟨10, by decide⟩ (by decide)
      nlinarith
    have h10 : (esymm Finset.univ y' 1 - 1) - u' < 0 := by rwa [← hc10]
    have h7 : (esymm Finset.univ y' 4 - esymm Finset.univ y' 3) -
        (esymm Finset.univ y' 3 - esymm Finset.univ y' 2) * u' +
        (esymm Finset.univ y' 2 - esymm Finset.univ y' 1) * v' < 0 := by rwa [← hc7]
    have h1_raw : 0 < (linProd Finset.univ y').coeff 0 * (u' + v') -
        (linProd Finset.univ y').coeff 1 * v' := by rwa [← hc1]
    rw [linProd_coeff_zero, linProd_coeff_one Finset.univ (fun i _ => (hy'_pos i).ne')] at h1_raw
    have hprod'_pos : 0 < ∏ i : Fin 8, y' i := Finset.prod_pos fun i _ => hy'_pos i
    have h1 : 0 < u' + (1 - ∑ i : Fin 8, (y' i)⁻¹) * v' := by nlinarith
    exact no_realization_ge_eight hy'_pos hdisc' he1'_ge h10 h7 h1

private lemma coeff_comp_C_mul_X (q : Polynomial ℝ) (r : ℝ) (k : ℕ) :
    (q.comp (C r * X)).coeff k = q.coeff k * r ^ k := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma linProd_dvd_of_roots {ι : Type*} (s : Finset ι) {y : ι → ℝ} {Q : Polynomial ℝ}
    (hinj : ∀ i ∈ s, ∀ j ∈ s, y i = y j → i = j)
    (hroot : ∀ i ∈ s, Q.IsRoot (-y i)) :
    linProd s y ∣ Q := by
  classical
  have hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (X + C (y i)) (X + C (y j)) :=
    fun i hi j hj hne => by
      have hyn : y i ≠ y j := fun heq => hne (hinj i hi j hj heq)
      have hsub : IsUnit (C (y i - y j) : Polynomial ℝ) :=
        Polynomial.isUnit_C.mpr (sub_ne_zero.mpr hyn).isUnit
      obtain ⟨c, hc⟩ := hsub.exists_right_inv
      refine ⟨c, -c, ?_⟩
      calc
        c * (X + C (y i)) + -c * (X + C (y j)) = (C (y i - y j)) * c := by
          rw [map_sub]; ring
        _ = 1 := hc
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hne => hcop i hi j hj hne) fun i hi => ?_
  have hdvd : X - C (-y i) ∣ Q := Polynomial.dvd_iff_isRoot.mpr (hroot i hi)
  simpa [sub_neg_eq_add] using hdvd

@[expose] public section

/-- **Non-realizability of `(Σ_{1, 5, 5, 1}, (1, 8))` (Gati–Kostov–Tarchi 2024, Theorem 8;
Kostov 2019).** No real degree-11 polynomial with sign pattern `sigma11` has exactly 1 simple
positive root and 8 simple negative roots. -/
public theorem not_realizable_sigma11 :
    ¬ ∃ q : Polynomial ℝ, q.natDegree = 11 ∧
      (∀ k : Fin 12, q.coeff k ≠ 0 ∧ (0 < q.coeff k ↔ sigma11 k = true)) ∧
      q.roots.Nodup ∧
      (q.roots.filter fun x => 0 < x).card = 1 ∧
      (q.roots.filter fun x => x < 0).card = 8 := by
  rintro ⟨q, hq_deg, hq_coeff, hq_nodup, hq_pos, hq_neg⟩
  have hq11_pos : 0 < q.coeff 11 := (hq_coeff ⟨11, by decide⟩).2.mpr (by decide)
  have hq0_ne : q.coeff 0 ≠ 0 := (hq_coeff ⟨0, by decide⟩).1
  have hq_ne : q ≠ 0 := fun h0 => by simp [h0] at hq0_ne
  obtain ⟨r, hr_eq⟩ := Multiset.card_eq_one.mp hq_pos
  have hr_mem_f : r ∈ q.roots.filter (fun x => 0 < x) := by rw [hr_eq]; simp
  rw [Multiset.mem_filter] at hr_mem_f
  obtain ⟨hr_root, hr_pos⟩ := hr_mem_f
  have hr_unique : ∀ t ∈ q.roots, 0 < t → t = r := fun t ht hpos => by
    have hmem : t ∈ q.roots.filter (fun x => 0 < x) := Multiset.mem_filter.mpr ⟨ht, hpos⟩
    rw [hr_eq] at hmem
    exact Multiset.mem_singleton.mp hmem
  let negList := (q.roots.filter fun x => x < 0).toList
  have hlen : negList.length = 8 := by
    simp [negList, hq_neg]
  let x : Fin 8 → ℝ := fun i => -(negList.get ⟨i.1, by omega⟩)
  have hx_mem : ∀ i : Fin 8, -x i ∈ q.roots ∧ -x i < 0 := fun i => by
    have h1 : negList.get ⟨i.1, by omega⟩ ∈ negList := List.get_mem _ _
    have h2 : negList.get ⟨i.1, by omega⟩ ∈ q.roots.filter (fun z => z < 0) :=
      Multiset.mem_toList.mp h1
    rw [Multiset.mem_filter] at h2
    simpa [x] using h2
  have hx_pos : ∀ i : Fin 8, 0 < x i := fun i => by linarith [(hx_mem i).2]
  have hneg_nodup : negList.Nodup :=
    Multiset.coe_nodup.mp (by
      simpa [negList] using Multiset.Nodup.filter (fun z : ℝ => z < 0) hq_nodup)
  have hx_inj : Function.Injective x := fun i j heq => by
    have hget : negList.get ⟨i.1, by omega⟩ = negList.get ⟨j.1, by omega⟩ := by
      dsimp only [x] at heq; linarith
    have hidx := (List.Nodup.get_inj_iff hneg_nodup).mp hget
    exact Fin.ext (congrArg (fun idx : Fin negList.length => idx.1) hidx)
  have hx_surj : ∀ t ∈ q.roots, t < 0 → ∃ i : Fin 8, t = -x i := fun t ht hneg => by
    have hmem : t ∈ negList := Multiset.mem_toList.mpr (Multiset.mem_filter.mpr ⟨ht, hneg⟩)
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hmem
    exact ⟨⟨idx.1, by omega⟩, by simp [x]⟩
  let y : Fin 8 → ℝ := fun i => x i / r
  have hy_pos : ∀ i : Fin 8, 0 < y i := fun i => div_pos (hx_pos i) hr_pos
  have hy_inj : Function.Injective y := fun i j heq =>
    hx_inj ((div_left_inj₀ hr_pos.ne').mp heq)
  let scale : ℝ := (q.coeff 11 * r ^ 11)⁻¹
  have hscale_pos : 0 < scale := inv_pos.mpr (mul_pos hq11_pos (pow_pos hr_pos 11))
  let Q : Polynomial ℝ := C scale * q.comp (C r * X)
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = scale * (q.coeff k * r ^ k) := fun k => by
    simp only [Q, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
  have hQ_sign : ∀ k : Fin 12, 0 < Q.coeff k ↔ sigma11 k = true := fun k => by
    rw [hQ_coeff]
    have hrk : 0 < r ^ k.1 := pow_pos hr_pos k.1
    constructor
    · intro h
      have h1 : 0 < q.coeff k * r ^ k.1 := pos_of_mul_pos_right h hscale_pos.le
      have hqk : 0 < q.coeff k := pos_of_mul_pos_left h1 hrk.le
      exact (hq_coeff k).2.mp hqk
    · intro h
      have hqk : 0 < q.coeff k := (hq_coeff k).2.mpr h
      exact mul_pos hscale_pos (mul_pos hqk hrk)
  have hQ_nz : ∀ k : Fin 12, Q.coeff k ≠ 0 := fun k => by
    rw [hQ_coeff]
    exact mul_ne_zero hscale_pos.ne' (mul_ne_zero (hq_coeff k).1 (pow_ne_zero _ hr_pos.ne'))
  have hQ_c11 : Q.coeff 11 = 1 := by
    rw [hQ_coeff]
    dsimp only [scale]
    exact inv_mul_cancel₀ (mul_pos hq11_pos (pow_pos hr_pos 11)).ne'
  have hQ_deg : Q.natDegree = 11 := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans Polynomial.natDegree_comp_le ?_
      have h1 : (C r * X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hr_pos.ne', Polynomial.natDegree_X]
      rw [hq_deg, h1, mul_one]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQ_c11]; exact one_ne_zero)
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_c11]
  have hQ_eval : ∀ t : ℝ, Q.eval t = scale * q.eval (r * t) := fun t => by
    simp [Q, Polynomial.eval_comp]
  have hQ_root_1 : Q.IsRoot 1 := by
    rw [Polynomial.IsRoot, hQ_eval, mul_one, (Polynomial.mem_roots hq_ne).mp hr_root, mul_zero]
  have hQ_root_y : ∀ i : Fin 8, Q.IsRoot (-y i) := fun i => by
    rw [Polynomial.IsRoot, hQ_eval]
    have hmul : r * (-y i) = -x i := by dsimp only [y]; field_simp
    rw [hmul, (Polynomial.mem_roots hq_ne).mp (hx_mem i).1, mul_zero]
  let P : Polynomial ℝ := linProd Finset.univ y
  have hP_dvd : P ∣ Q :=
    linProd_dvd_of_roots Finset.univ (fun i _ j _ h => hy_inj h) (fun i _ => hQ_root_y i)
  have h1_dvd : X - 1 ∣ Q := by
    simpa using Polynomial.dvd_iff_isRoot.mpr hQ_root_1
  have hcop1P : IsCoprime (X - 1 : Polynomial ℝ) P := by
    refine IsCoprime.prod_right fun i _ => ?_
    have hpos : (1 : ℝ) + y i ≠ 0 := by linarith [hy_pos i]
    obtain ⟨c, hc⟩ := (Polynomial.isUnit_C.mpr hpos.isUnit).exists_right_inv
    refine ⟨-c, c, ?_⟩
    calc
      -c * (X - 1) + c * (X + C (y i)) = C (1 + y i) * c := by rw [map_add, map_one]; ring
      _ = 1 := hc
  have hP0_dvd : (X - 1) * P ∣ Q := hcop1P.mul_dvd h1_dvd hP_dvd
  obtain ⟨R, hQR⟩ := hP0_dvd
  have hX1_monic : (X - 1 : Polynomial ℝ).Monic := by simpa using Polynomial.monic_X_sub_C (1 : ℝ)
  have hX1_deg : (X - 1 : Polynomial ℝ).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
  have hP0_monic : ((X - 1) * P).Monic := hX1_monic.mul (linProd_monic _ _)
  have hP0_deg : ((X - 1) * P).natDegree = 9 := by
    rw [Polynomial.natDegree_mul hX1_monic.ne_zero (linProd_monic _ _).ne_zero,
      hX1_deg, linProd_natDegree]
    simp
  have hR_ne : R ≠ 0 := fun h0 => hQ_monic.ne_zero (by simp [hQR, h0])
  have hR_deg : R.natDegree = 2 := by
    have hmul := Polynomial.natDegree_mul hP0_monic.ne_zero hR_ne
    rw [← hQR, hQ_deg, hP0_deg] at hmul
    omega
  have hR_monic : R.Monic := by
    have hlc : Q.leadingCoeff = ((X - 1) * P).leadingCoeff * R.leadingCoeff := by
      rw [hQR, Polynomial.leadingCoeff_mul]
    rw [hQ_monic.leadingCoeff, hP0_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  let u : ℝ := -R.coeff 1
  let v : ℝ := R.coeff 0
  have hR_eq : R = X ^ 2 - C u * X + C v := by
    ext k
    match k with
    | 0 => simp [v]
    | 1 => simp [u]
    | 2 =>
      have h2 : R.coeff 2 = 1 := by rw [← hR_deg]; exact hR_monic.leadingCoeff
      simp [h2]
    | k + 3 =>
      have h0 : R.coeff (k + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [h0, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_succ]
      have h1 : k + 3 ≠ 2 := by omega
      simp [h1]
  have hR_no_root : ∀ t : ℝ, R.eval t ≠ 0 := by
    intro t ht
    have hQt : Q.eval t = 0 := by rw [hQR, Polynomial.eval_mul, ht, mul_zero]
    have hqrt : q.eval (r * t) = 0 := by
      rw [hQ_eval] at hQt
      exact (mul_eq_zero.mp hQt).resolve_left hscale_pos.ne'
    have hrt_mem : r * t ∈ q.roots := (Polynomial.mem_roots hq_ne).mpr hqrt
    have hrt_ne : r * t ≠ 0 := fun h0 => by
      rw [h0, ← Polynomial.coeff_zero_eq_eval_zero] at hqrt
      exact hq0_ne hqrt
    have ht_dvd_P0 : X - C t ∣ (X - 1) * P := by
      rcases lt_or_gt_of_ne hrt_ne with hneg | hpos
      · obtain ⟨i, hi⟩ := hx_surj (r * t) hrt_mem hneg
        have hty : t = -y i := by
          dsimp only [y]
          field_simp [hr_pos.ne']
          linarith
        rw [hty, map_neg, sub_neg_eq_add]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      · have htr : r * t = r := hr_unique (r * t) hrt_mem hpos
        have ht1 : t = 1 := by nlinarith
        rw [ht1, map_one]
        exact dvd_mul_right _ _
    have ht_dvd_R : X - C t ∣ R := Polynomial.dvd_iff_isRoot.mpr ht
    have hsq_dvd_Q : (X - C t) ^ 2 ∣ Q := by
      rw [hQR, sq]
      exact mul_dvd_mul ht_dvd_P0 ht_dvd_R
    obtain ⟨H, hQH⟩ := hsq_dvd_Q
    have hq_from_Q : q = C scale⁻¹ * Q.comp (C r⁻¹ * X) := by
      have hcomp : Q.comp (C r⁻¹ * X) = C scale * q := by
        dsimp only [Q]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
        have hlin : (C r * X).comp (C r⁻¹ * X) = X := by
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ hr_pos.ne', map_one, one_mul]
        rw [hlin, Polynomial.comp_X]
      rw [hcomp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hscale_pos.ne', map_one, one_mul]
    have hsq_dvd_q : (X - C (r * t)) ^ 2 ∣ q := by
      refine ⟨C (scale⁻¹ * (r⁻¹) ^ 2) * H.comp (C r⁻¹ * X), ?_⟩
      rw [hq_from_Q, hQH, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      have hfac : C r⁻¹ * X - C t = C r⁻¹ * (X - C (r * t)) := by
        rw [mul_sub, ← map_mul, inv_mul_cancel_left₀ hr_pos.ne']
      rw [hfac, mul_pow, ← map_pow]
      simp only [map_mul]
      ring
    have hmult : 2 ≤ q.rootMultiplicity (r * t) :=
      (Polynomial.le_rootMultiplicity_iff hq_ne).mpr hsq_dvd_q
    have hcnt : q.roots.count (r * t) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hq_nodup (r * t)
    rw [Polynomial.count_roots] at hcnt
    omega
  have hdisc : u ^ 2 < 4 * v := by
    by_contra hle
    push Not at hle
    let s := Real.sqrt (u ^ 2 - 4 * v)
    have hs2 : s ^ 2 = u ^ 2 - 4 * v := Real.sq_sqrt (by linarith)
    let t := (u + s) / 2
    have hev : R.eval t = 0 := by
      rw [hR_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      dsimp only [t]
      nlinarith
    exact hR_no_root t hev
  have hQ_eq : Q = (X - 1) * (X ^ 2 - C u * X + C v) * linProd Finset.univ y := by
    rw [hQR, hR_eq]
    dsimp only [P]
    ring
  rw [hQ_eq] at hQ_sign hQ_nz
  exact no_factored_realization hy_pos hdisc hQ_sign hQ_nz

end

end MathlibExt.Algebra.DescartesSignPatternRefutation
