/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.RadialChecks
public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinBind
import Mathlib.Tactic.FieldSimp

/-!
# The near certificates of Jaswal (2026): cap credits and the tests of Lemma 3.4 from integer data

A certificate of Proposition 3.5 (`certificates/near/row_m*_R*.json` of Jaswal's deposit) is a list
`[q, 2, [M₀, A₁, …, A_p], hs, [β₀, β₁]]` of integers. Besides the radial data of
`RadialTerms`, it carries the polynomial `H(a) = Σᵢ (hsᵢ / q) (a/E)ⁱ (1 - a/E)^(n-i)`,
`E = R² - 1` (`hPoly`), and Lemma 3.4's pair test then has the cap credits
`½(H(a)𝒢_c(k - 1, t) + H(d)𝒢_c(h - 1, t))` on its right side.

* `capTerms u`: the credits as a sum of products of one-variable integer polynomials, with
  `f_M(t + D(k - 1))` expanded binomially in `t` (`ev_capTerms`), and `pairTerms`, the kernel with
  both credits, `ev_pairTerms`.
* `fM_nonpos`: Musin's polynomial is `≤ 0` on `[-r₀, 0]` (four kernel-checked Bernstein tests), so
  `f_M(t + D(x)) / 6.1 ≤ 𝒢_c(x, t)` wherever `t + D(x) ≤ 0` (`fM_le_Gc`); on the deposit's pieces
  `t ≤ -r₀`, `x ≤ 0.265` this always holds (`D_le`).
* `nearRC`: the right side of a one-point test with `H(a)` and `g(h)`, as an integer polynomial.
* `radialCapTests_of`: the hypotheses of Lemma 3.4 (`RadialCapTests`) from kernel-checked tests: the
  pair test on the deposit checker's three cosine pieces and the two one-point tests.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction

open Real Finset PackedBernstein D4Packing.PackingBounds

/-! ### Musin's polynomial and the cap weight -/

/-- `500 f_M` as an integer coefficient list. -/
def mList : List ℤ := [-8, -217, -2064, -4916, 8192, 35280, 0, -53760, 0, 26880]

theorem ev_mList (s : ℝ) : IPoly.ev mList s = 500 * fM s := by
  simp only [mList, IPoly.ev_cons, IPoly.ev_nil, fM]
  push_cast
  ring

/-- `10 D(k - 1)` as a polynomial in `k`. -/
def dList : List ℤ := [27, -65, 38]

theorem ev_dList (k : ℝ) : IPoly.ev dList k = 10 * D (k - 1) := by
  simp only [dList, IPoly.ev_cons, IPoly.ev_nil, D]
  push_cast
  ring

/-- The four Bernstein tests of `-500 f_M ≥ 0` on `[-0.607, 0]`. -/
theorem fM_tests : ∀ i ∈ List.range 4,
    oneOK (IPoly.smul (-1) mList) ([-607000 + 151750 * i, 151750], 1000000, 9) = true := by
  decide +kernel

/-- **Lemma 3.2 (i).** Musin's polynomial is `≤ 0` on `[-r₀, 0]`. -/
theorem fM_nonpos {s : ℝ} (h1 : -607 / 1000 ≤ s) (h2 : s ≤ 0) : fM s ≤ 0 := by
  have key : ∀ i ∈ List.range 4, (-607000 + 151750 * i : ℝ) / 1000000 ≤ s →
      s ≤ (-607000 + 151750 * i + 151750 : ℝ) / 1000000 → fM s ≤ 0 := by
    intro i hi l u
    have := oneOK_spec (fM_tests i hi) (x := s) (by
      simp only [Axis.lo, Axis.hi, List.getD_cons_zero, List.getD_cons_succ]
      push_cast
      exact ⟨l, u⟩)
    rw [IPoly.ev_smul, ev_mList] at this
    push_cast at this
    linarith
  by_cases a : s ≤ -455250 / 1000000
  · exact key 0 (by simp) (by norm_num; linarith) (by norm_num; linarith)
  by_cases b : s ≤ -303500 / 1000000
  · exact key 1 (by simp) (by norm_num; linarith) (by norm_num; linarith)
  by_cases c : s ≤ -151750 / 1000000
  · exact key 2 (by simp) (by norm_num; linarith) (by norm_num; linarith)
  · exact key 3 (by simp) (by norm_num; linarith) (by norm_num; linarith)

/-- A copy of `D4Packing.Reduction.Gc_nonneg` (port, `…/Reduction/Radial.lean`), primed so that
both modules can be imported together. -/
theorem Gc_nonneg' (x t : ℝ) : 0 ≤ Gc x t := by
  unfold Gc
  split_ifs
  · positivity
  · exact le_refl 0

/-- The cap credit's lower bound (the deposit checker's `credit_ok`): where `t + D(x) ≤ 0`,
`f_M(t + D(x)) / 6.1 ≤ 𝒢_c(x, t)`. -/
theorem fM_le_Gc {x t : ℝ} (h : t + D x ≤ 0) : fM (t + D x) / 6.1 ≤ Gc x t := by
  unfold Gc
  by_cases hr : r0 ≤ -t - D x
  · simp only [hr, ↓reduceIte]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
  · simp only [hr, ↓reduceIte]
    have : fM (t + D x) ≤ 0 := fM_nonpos (by unfold r0 at hr; linarith) h
    exact div_nonpos_of_nonpos_of_nonneg this (by norm_num)

theorem D_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 53 / 200) : D x ≤ 607 / 1000 := by
  unfold D
  nlinarith

/-! ### The polynomial `H` -/

/-- `H(a) = Σᵢ (hsᵢ / q) (a/E)ⁱ (1 - a/E)^(n-i)` with `E = En / Ed` and `n + 1` coefficients (the
deposit checker's `bernstein_poly`). -/
noncomputable def hPoly (hs : List ℤ) (q : ℕ) (En Ed : ℤ) : Polynomial ℝ :=
  ∑ i ∈ range hs.length, Polynomial.C ((hs.getD i 0 : ℝ) / q) *
    (Polynomial.C ((Ed : ℝ) / En) * Polynomial.X) ^ i *
      (1 - Polynomial.C ((Ed : ℝ) / En) * Polynomial.X) ^ (hs.length - 1 - i)

theorem eval_hPoly (hs : List ℤ) (q : ℕ) (En Ed : ℤ) (a : ℝ) :
    (hPoly hs q En Ed).eval a = ∑ i ∈ range hs.length, (hs.getD i 0 : ℝ) / q *
      ((Ed : ℝ) / En * a) ^ i * (1 - (Ed : ℝ) / En * a) ^ (hs.length - 1 - i) := by
  simp [hPoly, Polynomial.eval_finsetSum]

theorem hPoly_nonneg {hs : List ℤ} (hhs : hs.all (fun v => decide (0 ≤ v)) = true) (q : ℕ)
    {En Ed : ℤ} (hEn : 0 < En) (hEd : 0 < Ed) {a : ℝ} (ha0 : 0 ≤ a) (ha : Ed * a ≤ En) :
    0 ≤ (hPoly hs q En Ed).eval a := by
  rw [eval_hPoly]
  have hEn' : (0 : ℝ) < En := by exact_mod_cast hEn
  have hEd' : (0 : ℝ) < Ed := by exact_mod_cast hEd
  have h1 : (Ed : ℝ) / En * a ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hEn']; exact ha
  refine sum_nonneg fun i hi => mul_nonneg (mul_nonneg (div_nonneg ?_ (Nat.cast_nonneg _))
    (pow_nonneg (by positivity) _)) (pow_nonneg (by linarith) _)
  have hl := mem_range.1 hi
  simp only [List.all_eq_true, decide_eq_true_eq] at hhs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact_mod_cast hhs _ (List.getElem_mem hl)

/-- `Σᵢ hsᵢ (Ed a)ⁱ (En - Ed a)^(n-i)` at `a = h² - 1`, as an integer polynomial in `h`: it is
`q En^n H(h² - 1)` (`ev_haList`). -/
def haList (hs : List ℤ) (En Ed : ℤ) : List ℤ :=
  (List.range hs.length).foldr (fun i acc => IPoly.add (IPoly.smul (hs.getD i 0)
    (IPoly.mul (IPoly.pow (IPoly.smul Ed [-1, 0, 1]) i)
      (IPoly.pow (IPoly.add [En] (IPoly.smul (-Ed) [-1, 0, 1])) (hs.length - 1 - i)))) acc) []

theorem ev_haList (hs : List ℤ) (q : ℕ) (hq : 0 < q) {En : ℤ} (hEn : 0 < En) (Ed : ℤ) (h : ℝ) :
    IPoly.ev (haList hs En Ed) h =
      q * (En : ℝ) ^ (hs.length - 1) * (hPoly hs q En Ed).eval (h ^ 2 - 1) := by
  have hEn' : (En : ℝ) ≠ 0 := by exact_mod_cast hEn.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [haList, IPoly.ev_foldr_add, IPoly.sum_map_range, eval_hPoly, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hpow : (En : ℝ) ^ (hs.length - 1) = En ^ i * En ^ (hs.length - 1 - i) := by
    rw [← pow_add]; congr 1; have := mem_range.1 hi; omega
  simp only [IPoly.ev_smul, IPoly.ev_mul, IPoly.ev_pow, IPoly.ev_add, IPoly.ev_cons, IPoly.ev_nil]
  have e1 : (1 - (Ed : ℝ) / En * (h ^ 2 - 1)) = (En - Ed * (h ^ 2 - 1)) / En := by
    field_simp
  have e2 : (Ed : ℝ) / En * (h ^ 2 - 1) = Ed * (h ^ 2 - 1) / En := div_mul_eq_mul_div _ _ _
  rw [e1, e2, hpow, div_pow, div_pow]
  field_simp
  push_cast
  ring

/-! ### The cap credits as a sum of products -/

/-- The coefficient of `tⁱ` in `10⁹ · 500 f_M(t + D(k - 1))`, a polynomial in `k`. -/
def capQ (i : ℕ) : List ℤ :=
  (List.range 10).foldr (fun j acc => IPoly.add (IPoly.smul
    (mList.getD j 0 * (j.choose i : ℤ) * 10 ^ (9 - (j - i))) (IPoly.pow dList (j - i))) acc) []

/-- The terms of `10⁹ · u(h) h⁴ k⁴ · 500 f_M(t + D(k - 1))`, one per power of `t`. -/
def capY (u : List ℤ) : List Term :=
  (List.range 10).map fun i =>
    (1, IPoly.mul u [0, 0, 0, 0, 1], IPoly.mul [0, 0, 0, 0, 1] (capQ i), IPoly.pow [0, 1] i)

/-- The terms of `10⁹ · u(k) h⁴ k⁴ · 500 f_M(t + D(h - 1))`. -/
def capX (u : List ℤ) : List Term :=
  (List.range 10).map fun i =>
    (1, IPoly.mul [0, 0, 0, 0, 1] (capQ i), IPoly.mul u [0, 0, 0, 0, 1], IPoly.pow [0, 1] i)

/-- Both credits. -/
def capTerms (u : List ℤ) : List Term := capY u ++ capX u

theorem Terms.ev_append (T T' : List Term) (z : Fin 3 → ℝ) :
    Terms.ev (T ++ T') z = Terms.ev T z + Terms.ev T' z := by
  simp [Terms.ev]

/-- A sum of products times an integer. -/
def Terms.smul (c : ℤ) (T : List Term) : List Term := T.map fun t => (c * t.1, t.2)

theorem Terms.ev_smul (c : ℤ) (T : List Term) (z : Fin 3 → ℝ) :
    Terms.ev (Terms.smul c T) z = c * Terms.ev T z := by
  induction T with
  | nil => simp [Terms.ev, Terms.smul]
  | cons t T ih =>
    simp only [Terms.ev, Terms.smul, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Term.ev, Term.ev, Term.fac, Term.fac]
    push_cast
    ring

/-- The binomial expansion behind `capQ`. -/
theorem sum_shift (t d : ℝ) :
    ∑ j ∈ range 10, ∑ i ∈ range (j + 1),
      ((mList.getD j 0 * (j.choose i : ℤ) * 10 ^ (9 - (j - i)) : ℤ) : ℝ) * d ^ (j - i) * t ^ i =
      10 ^ 9 * IPoly.ev mList (t + d / 10) := by
  rw [IPoly.ev_eq_sum mList _ (m := 10) (by decide), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj9 : j ≤ 9 := by have := mem_range.1 hj; omega
  rw [add_pow, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have e : (10 : ℝ) ^ 9 = 10 ^ (9 - (j - i)) * 10 ^ (j - i) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [e, div_pow]
  push_cast
  field_simp

theorem sum_capQ (k t : ℝ) :
    ∑ i ∈ range 10, IPoly.ev (capQ i) k * t ^ i =
      10 ^ 9 * IPoly.ev mList (t + IPoly.ev dList k / 10) := by
  rw [← sum_shift]
  have hq : ∀ i, IPoly.ev (capQ i) k = ∑ j ∈ range 10,
      ((mList.getD j 0 * (j.choose i : ℤ) * 10 ^ (9 - (j - i)) : ℤ) : ℝ) *
        IPoly.ev dList k ^ (j - i) := by
    intro i
    rw [capQ, IPoly.ev_foldr_add, IPoly.sum_map_range]
    refine sum_congr rfl fun j _ => ?_
    rw [IPoly.ev_smul, IPoly.ev_pow]
  simp only [hq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj9 : j < 10 := mem_range.1 hj
  refine (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
  have : j < i := by simpa using hi
  simp [Nat.choose_eq_zero_of_lt this]

theorem ev_term (c : ℤ) (u v w : List ℤ) (h k t : ℝ) :
    Term.ev (c, u, v, w) ![h, k, t] = c * (IPoly.ev u h * IPoly.ev v k * IPoly.ev w t) := by
  simp only [Term.ev, Term.fac, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem ev_capY (u : List ℤ) (h k t : ℝ) :
    Terms.ev (capY u) ![h, k, t] =
      10 ^ 9 * (IPoly.ev u h * h ^ 4) * k ^ 4 * IPoly.ev mList (t + IPoly.ev dList k / 10) := by
  rw [show (10 : ℝ) ^ 9 * (IPoly.ev u h * h ^ 4) * k ^ 4 *
        IPoly.ev mList (t + IPoly.ev dList k / 10)
      = IPoly.ev u h * h ^ 4 * k ^ 4 *
        (10 ^ 9 * IPoly.ev mList (t + IPoly.ev dList k / 10)) by ring,
    ← sum_capQ, mul_sum, capY, Terms.ev, List.map_map, IPoly.sum_map_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp, ev_term, IPoly.ev_mul, IPoly.ev_pow, IPoly.ev_cons, IPoly.ev_nil]
  push_cast
  ring

theorem ev_capX (u : List ℤ) (h k t : ℝ) :
    Terms.ev (capX u) ![h, k, t] =
      10 ^ 9 * (IPoly.ev u k * k ^ 4) * h ^ 4 * IPoly.ev mList (t + IPoly.ev dList h / 10) := by
  rw [show (10 : ℝ) ^ 9 * (IPoly.ev u k * k ^ 4) * h ^ 4 *
        IPoly.ev mList (t + IPoly.ev dList h / 10)
      = IPoly.ev u k * k ^ 4 * h ^ 4 *
        (10 ^ 9 * IPoly.ev mList (t + IPoly.ev dList h / 10)) by ring,
    ← sum_capQ, mul_sum, capX, Terms.ev, List.map_map, IPoly.sum_map_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp, ev_term, IPoly.ev_mul, IPoly.ev_pow, IPoly.ev_cons, IPoly.ev_nil]
  push_cast
  ring

/-- The terms of `kTerms`, grouped: one term per `(n, i)`, the sum over `j` in the `k` factor. -/
def kTermsG (mats : List (List (List ℤ))) : List Term :=
  (List.range mats.length).flatMap fun n =>
    (List.range ((mats.getD 0 []).length - 1)).map fun i =>
      (1, hList n i, (List.range ((mats.getD 0 []).length - 1)).foldr (fun j acc =>
        IPoly.add (IPoly.smul (-(ent mats n i j) * ((27720 / (n + 1) : ℕ) : ℤ)) (hList n j)) acc)
          [], Ulist n)

theorem ev_kTermsG (mats : List (List (List ℤ))) (h k t : ℝ) :
    Terms.ev (kTermsG mats) ![h, k, t] = Terms.ev (kTerms mats) ![h, k, t] := by
  rw [kTermsG, kTerms, Terms.ev_flatMap, Terms.ev_flatMap]
  congr 1
  refine List.map_congr_left fun n _ => ?_
  rw [Terms.ev_flatMap, Terms.ev, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, ev_term, IPoly.ev_foldr_add, IPoly.ev_smul, IPoly.sum_map_range]
  rw [Terms.ev, List.map_map, IPoly.sum_map_range, mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp, ev_term]
  push_cast
  ring

/-- The pair test of a near certificate on the cosine piece `[-1, -r₀]`: the kernel with both
cap credits, `En^n · 10⁹ · 500 · 122 · kTermsG + 277200 · capTerms (haList …)`. -/
def pairTerms (mats : List (List (List ℤ))) (hs : List ℤ) (En Ed : ℤ) : List Term :=
  Terms.smul (En ^ (hs.length - 1) * (10 ^ 9 * 500 * 122)) (kTermsG mats) ++
    Terms.smul 277200 (capTerms (haList hs En Ed))

theorem ev_pairTerms {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (hs : List ℤ) {En : ℤ} (hEn : 0 < En) (Ed : ℤ) {h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (t : ℝ) :
    Terms.ev (pairTerms mats hs En Ed) ![h, k, t] = (q * (En : ℝ) ^ (hs.length - 1) *
      (10 ^ 9 * 500 * 3381840)) * (h ^ 4 * k ^ 4) * (-(radialOfInt q mats).K (h ^ 2 - 1)
        (k ^ 2 - 1) t + ((hPoly hs q En Ed).eval (h ^ 2 - 1) * fM (t + D (k - 1)) +
          (hPoly hs q En Ed).eval (k ^ 2 - 1) * fM (t + D (h - 1))) / 12.2) := by
  rw [pairTerms, Terms.ev_append, Terms.ev_smul, Terms.ev_smul, capTerms, Terms.ev_append,
    ev_capY, ev_capX, ev_kTermsG, ev_kTerms hq hp hl hh hk, ev_haList hs q hq hEn,
    ev_haList hs q hq hEn,
    ev_mList, ev_mList, ev_dList, ev_dList]
  push_cast
  ring

/-! ### The one-point test with `H` and `g` -/

/-- The scale `64 q En^n` of a near one-point test. -/
def nearS (q : ℕ) (hs : List ℤ) (En : ℤ) : ℤ := 64 * q * En ^ (hs.length - 1)

/-- `nearS · (β / q - H(h² - 1) - ((33 - 25 h) / 8)²)` as an integer polynomial in `h`. -/
def nearRC (q : ℕ) (hs : List ℤ) (En Ed β : ℤ) : List ℤ :=
  IPoly.add [64 * En ^ (hs.length - 1) * β] (IPoly.add (IPoly.smul (-64) (haList hs En Ed))
    (IPoly.smul (-(q * En ^ (hs.length - 1))) [1089, -1650, 625]))

/-- A copy of `D4Packing.Reduction.g_eq` (port, `…/Reduction/Mixed.lean`), primed so that both
modules can be imported together. -/
theorem g_eq' {h : ℝ} (h2 : h ≤ 1.32) : g h = ((33 - 25 * h) / 8) ^ 2 := by
  have e : max (2.64 - 2 * h) 0 = 2.64 - 2 * h := max_eq_left (by linarith)
  simp only [g, G, e]
  ring

theorem near_rw_lt : r_w < 132203 / 125000 := by
  rw [r_w, Real.sqrt_lt' (by norm_num)]; norm_num

theorem near_lt_rw : 1057623 / 1000000 < r_w := by
  rw [r_w, Real.lt_sqrt (by norm_num)]; norm_num

/-- **A near one-point test, read back.** -/
theorem near_one_of {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) {hs : List ℤ} {En : ℤ} (hEn : 0 < En) {Ed β : ℤ}
    {ax : Axis} (hT : oneOK (onePoly q mats (nearS q hs En) (nearS q hs En) (nearRC q hs En Ed β))
      ax = true) {h : ℝ} (hh : h ∈ Set.Icc ax.lo ax.hi) (h1 : 1 ≤ h) (h2 : h ≤ 1.32) :
    onePt (radialOfInt q mats) (fun a => (hPoly hs q En Ed).eval a) h + g h ≤ (β : ℝ) / q := by
  have hS : (0 : ℤ) < nearS q hs En := by
    unfold nearS; have : (0 : ℤ) < q := by exact_mod_cast hq
    positivity
  have A := one_point_of hq hp hl hS (by linarith) (oneOK_spec hT hh)
  have hSR : (nearS q hs En : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hEn' : (En : ℝ) ≠ 0 := by exact_mod_cast hEn.ne'
  rw [div_self hSR, mul_one] at A
  have e : IPoly.ev (nearRC q hs En Ed β) h / nearS q hs En =
      β / q - (hPoly hs q En Ed).eval (h ^ 2 - 1) - ((33 - 25 * h) / 8) ^ 2 := by
    rw [nearRC, IPoly.ev_add, IPoly.ev_add, IPoly.ev_smul, IPoly.ev_smul, ev_haList hs q hq hEn,
      nearS]
    simp only [IPoly.ev_cons, IPoly.ev_nil]
    push_cast
    field_simp
    ring
  rw [e] at A
  rw [onePt, g_eq' h2]
  linarith

/-! ### Lemma 3.4's hypotheses from kernel-checked tests -/

/-- `h² + k² - 1 - 2hkt` as a sum of products. -/
def nearSep : List Term :=
  [(1, [-1, 0, 1], [1], [1]), (1, [1], [0, 0, 1], [1]), (-2, [0, 1], [0, 1], [0, 1])]

theorem ev_nearSep (h k t : ℝ) :
    Terms.ev nearSep ![h, k, t] = h ^ 2 + k ^ 2 - 1 - 2 * h * k * t := by
  simp [Terms.ev, nearSep, Term.ev, Term.fac, IPoly.ev, Fin.prod_univ_three]
  ring

/-- The hypotheses of Lemma 3.4 for the radial data `radialOfInt q mats`, `H = hPoly hs q En Ed`
with `En / Ed = R² - 1`, and `β_l = βl / q`, from: semidefiniteness, `hs ≥ 0`, the separation
bound `t ≤ top` of the third cosine piece, the kernel's acceptance of the pair test on the three
pieces (the first with both cap credits, the third where `h² + k² - 1 - 2hkt ≥ 0`), and the two
one-point tests on `[1, 1.057624]` and `[1.057623, R]`. -/
theorem radialCapTests_of {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))}
    (hp : mats.length ≤ 11) (hl : 1 ≤ (mats.getD 0 []).length)
    (hpsd : (radialOfInt q mats).PSD) {hs : List ℤ}
    (hhs : hs.all (fun v => decide (0 ≤ v)) = true) {En Ed : ℤ} (hEn : 0 < En) (hEd : 0 < Ed)
    {R : ℝ} (hR1 : 1 ≤ R) (hR : R ≤ 1.265) (hE : (Ed : ℝ) * (R ^ 2 - 1) = En) {top : ℝ}
    (htop : ∀ h k : ℝ, 1 ≤ h → h ≤ R → 1 ≤ k → k ≤ R → h ^ 2 + k ^ 2 - 1 ≤ top * (2 * h * k))
    {axH0 axH axT0 axT1 axT2 axI axO : Axis}
    (hH0 : ∀ h : ℝ, 1 ≤ h → h ≤ R → h ∈ Set.Icc axH0.lo axH0.hi)
    (hH : ∀ h : ℝ, 1 ≤ h → h ≤ R → h ∈ Set.Icc axH.lo axH.hi)
    (hT0 : ∀ t : ℝ, -1 ≤ t → t ≤ -607 / 1000 → t ∈ Set.Icc axT0.lo axT0.hi)
    (hT1 : ∀ t : ℝ, -607 / 1000 ≤ t → t ≤ 1 / 2 → t ∈ Set.Icc axT1.lo axT1.hi)
    (hT2 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ top → t ∈ Set.Icc axT2.lo axT2.hi)
    (hI : ∀ h : ℝ, 1 ≤ h → h ≤ 132203 / 125000 → h ∈ Set.Icc axI.lo axI.hi)
    (hO : ∀ h : ℝ, 1057623 / 1000000 ≤ h → h ≤ R → h ∈ Set.Icc axO.lo axO.hi)
    {c0 c1 c2 : Cfg} {t0 t1 t2 : Tree} {x0 y0 x1 y1 x2 y2 : ℕ}
    {kp0 kg0 FP0 FG0 kp1 kg1 FP1 FG1 kp2 kg2 FP2 FG2 : ℕ}
    (a0 : Terms.acceptsD c0 t0 x0 y0 kp0 kg0 FP0 FG0 axH0 axH0 axT0 (pairTerms mats hs En Ed) [] =
      true)
    (a1 : Terms.acceptsD c1 t1 x1 y1 kp1 kg1 FP1 FG1 axH axH axT1 (kTermsG mats) [] = true)
    (a2 : Terms.acceptsD c2 t2 x2 y2 kp2 kg2 FP2 FG2 axH axH axT2 (kTermsG mats) nearSep = true)
    {β0 β1 : ℤ}
    (o0 : oneOK (onePoly q mats (nearS q hs En) (nearS q hs En) (nearRC q hs En Ed β0)) axI =
      true)
    (o1 : oneOK (onePoly q mats (nearS q hs En) (nearS q hs En) (nearRC q hs En Ed β1)) axO =
      true) :
    RadialCapTests (radialOfInt q mats) (fun a => (hPoly hs q En Ed).eval a) R
      ((β0 : ℝ) / q) ((β1 : ℝ) / q) := by
  have hEd' : (0 : ℝ) < Ed := by exact_mod_cast hEd
  have Hnn : ∀ a : ℝ, 0 ≤ a → a ≤ R ^ 2 - 1 → 0 ≤ (hPoly hs q En Ed).eval a := by
    intro a ha0 ha
    refine hPoly_nonneg hhs q hEn hEd ha0 ?_
    rw [← hE]; exact mul_le_mul_of_nonneg_left ha hEd'.le
  refine ⟨hpsd, Hnn, fun h h1 h2 => ⟨fun hw => ?_, fun hw => ?_⟩,
    fun h k t h1 h2 k1 k2 t1 t2 => ?_⟩
  · exact near_one_of hq hp hl hEn o0 (hI h h1 (by linarith [near_rw_lt])) h1 (by linarith)
  · exact near_one_of hq hp hl hEn o1 (hO h (by linarith [near_lt_rw]) h2) h1 (by linarith)
  have hh : 0 < h := by linarith
  have hk : 0 < k := by linarith
  have hhk : 0 < 2 * h * k := by positivity
  have t2' : 2 * h * k * t ≤ h ^ 2 + k ^ 2 - 1 := by
    rw [le_div_iff₀ hhk] at t2; linarith
  have Ha := Hnn (h ^ 2 - 1) (by nlinarith) (by nlinarith)
  have Hd := Hnn (k ^ 2 - 1) (by nlinarith) (by nlinarith)
  have hC : 0 ≤ capCredit (fun a => (hPoly hs q En Ed).eval a) h k t := by
    unfold capCredit
    have := Gc_nonneg' (k - 1) t
    have := Gc_nonneg' (h - 1) t
    positivity
  have h4 : 0 < h ^ 4 * k ^ 4 := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set K := (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t with hK
  -- the pieces without credits: `𝒦 ≤ 0`
  have nonpos : 0 ≤ Terms.ev (kTermsG mats) ![h, k, t] →
      K ≤ capCredit (fun a => (hPoly hs q En Ed).eval a) h k t := by
    intro key
    rw [ev_kTermsG, ev_kTerms hq hp hl hh hk] at key
    have : K ≤ 0 := by
      by_contra hc
      have := mul_pos (mul_pos (by positivity : (0 : ℝ) < 27720 * q) (not_le.1 hc)) h4
      linarith
    linarith
  rcases le_or_gt t (-607 / 1000) with ht | ht
  · have key := Terms.sound_box (Terms.acceptsD_accepts a0) ![h, k, t] (hH0 h h1 h2)
      (hH0 k k1 k2) (hT0 t t1 ht)
      (by simp [Terms.ev])
    rw [ev_pairTerms hq hp hl hs hEn Ed hh hk] at key
    have hEn' : (0 : ℝ) < En := by exact_mod_cast hEn
    have hc : 0 < (q * (En : ℝ) ^ (hs.length - 1) * (10 ^ 9 * 500 * 3381840)) * (h ^ 4 * k ^ 4) :=
      by positivity
    have key' := (mul_nonneg_iff_of_pos_left hc).1 key
    rw [← hK] at key'
    have dy := D_le (x := k - 1) (by linarith) (by linarith)
    have dx := D_le (x := h - 1) (by linarith) (by linarith)
    have gy := fM_le_Gc (x := k - 1) (t := t) (by linarith)
    have gx := fM_le_Gc (x := h - 1) (t := t) (by linarith)
    have my := mul_le_mul_of_nonneg_left gy Ha
    have mx := mul_le_mul_of_nonneg_left gx Hd
    have e1 : (6.1 : ℝ) = 61 / 10 := by norm_num
    have e2 : (12.2 : ℝ) = 122 / 10 := by norm_num
    rw [e1] at my mx
    rw [e2] at key'
    simp only [capCredit]
    linarith
  rcases le_or_gt t (1 / 2) with ht' | ht'
  · exact nonpos (Terms.sound_box (Terms.acceptsD_accepts a1) ![h, k, t] (hH h h1 h2) (hH k k1 k2)
      (hT1 t ht.le ht') (by simp [Terms.ev]))
  · have := htop h k h1 h2 k1 k2
    have tt : t ≤ top := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) hhk
      linarith
    refine nonpos (Terms.sound_box (Terms.acceptsD_accepts a2) ![h, k, t] (hH h h1 h2) (hH k k1 k2)
      (hT2 t ht'.le tt) ?_)
    rw [ev_nearSep]; linarith

end D4Packing.Reduction
