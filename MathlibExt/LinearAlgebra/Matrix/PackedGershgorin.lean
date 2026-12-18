/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.UpperRowsPosDef
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive definiteness of large integer matrices by a packed Gershgorin check

The rounded `LDLᵀ` check `psdZ` costs about `n³` kernel reductions, too many for integer matrices
of size a few hundred. This file gives a check of about `n²` kernel reductions on large natural
numbers instead (the kernel does arithmetic on `ℕ` literals with GMP, and caches it).

The data:
* the matrix `M` as upper rows, row `i` a list of chunks whose concatenation is
  `[M_ii + γ, M_i,i+1 + γ, …]`, `γ = 2^(wm-1)` (`decodeRows`);
* a witness `(d_k, ℓ_k)`, `d_k : ℕ`, the chunks of `ℓ_k` holding `ℓ_k[t] + β`, `β = 2^(wl-1)`; the
  vector `ℓ_k` is placed at the columns `k, k+1, …`.

`rowOK` checks row `i` of `R = T M - ∑_k d_k ℓ_k ℓ_kᵀ`: its diagonal entry is at least
`(n - 1) τ + 1` and its entries above the diagonal have absolute value at most `τ`. It forms
`∑_j (R'_ij + h) X^j` (`X = 2^w`, `h = 2^(w-1)`; Kronecker substitution, `R'_ij = R_ij` for `j ≥ i`)
as a difference of two natural numbers, every product being of a small number by a packed vector,
and reads the base-`X` digits; the a priori bound of `dataOK` makes the digits the entries.

Then `xᵀ R x ≥ ‖x‖²` (Gershgorin) and `xᵀ (T M) x = ∑ d_k (ℓ_k ⬝ x)² + xᵀ R x`, so `M` is positive
definite (`posDef_of_check`). Only `ℕ` arithmetic is used in the checks: the kernel does not cache
reductions of `ℤ` arithmetic, which makes them far slower here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.LinearAlgebra.PackedGershgorin

open MathlibExt.LinearAlgebra.UpperRows Matrix Finset

/-! ### The checks -/

/-- Parameters of a packed Gershgorin check. -/
structure Params where
  /-- size of the matrix -/
  n : ℕ
  /-- the matrix entries plus `2^(wm-1)` are less than `2^wm` -/
  wm : ℕ
  /-- the witness entries plus `2^(wl-1)` are less than `2^wl` -/
  wl : ℕ
  /-- digit width of the packed rows of `R` -/
  w : ℕ
  /-- the scale of the matrix -/
  T : ℕ
  /-- the bound on the entries of `R` off the diagonal -/
  tau : ℕ
  /-- the bound on the `d_k` -/
  Dmax : ℕ

/-- `∑_j xs[j] B^j`. -/
def packL (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: r => a + B * packL B r

/-- `packL B` of the concatenation of the chunks, in two levels (smaller intermediate numbers). -/
def packC (B : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | c :: r => packL B c + B ^ c.length * packC B r

/-- Digit `j` of `N` in base `2^w`. -/
def dig (w N j : ℕ) : ℕ := (N >>> (w * j)) % 2 ^ w

/-- `∑_{t < m} X^t`. -/
def ones (X m : ℕ) : ℕ := (X ^ m - 1) / (X - 1)

/-- `∑_{k ≤ i} (e_ki d_k Q_k + d_k β² O_k)`, the first entry being `k₀`, where
`e_ki = ℓ_k[i-k] + β`, `Q_k = X^k ∑_t (ℓ_k[t] + β) X^t` and `O_k = X^k ∑_{t < n-k} X^t`. -/
def negSum (p : Params) (i : ℕ) : ℕ → List (ℕ × List (List ℕ)) → ℕ → ℕ
  | _, [], acc => acc
  | k, (d, l) :: r, acc =>
    if k ≤ i then negSum p i (k + 1) r
      (acc + dig p.wl (packC (2 ^ p.wl) l) (i - k) * (d * (2 ^ p.w) ^ k * packC (2 ^ p.w) l)
        + d * 2 ^ (p.wl - 1) * 2 ^ (p.wl - 1) * (2 ^ p.w) ^ k * ones (2 ^ p.w) (p.n - k))
    else acc

/-- `∑_{k ≤ i} (e_ki β d_k O_k + β d_k Q_k)`, notation as in `negSum`. -/
def posSum (p : Params) (i : ℕ) : ℕ → List (ℕ × List (List ℕ)) → ℕ → ℕ
  | _, [], acc => acc
  | k, (d, l) :: r, acc =>
    if k ≤ i then posSum p i (k + 1) r
      (acc + dig p.wl (packC (2 ^ p.wl) l) (i - k) *
          (2 ^ (p.wl - 1) * d * (2 ^ p.w) ^ k * ones (2 ^ p.w) (p.n - k))
        + 2 ^ (p.wl - 1) * d * (2 ^ p.w) ^ k * packC (2 ^ p.w) l)
    else acc

/-- The `c` lowest base-`X` digits of `N` are within `τ` of `h`. -/
def offOK (X h tau : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, N => (decide (h ≤ N % X + tau) && decide (N % X ≤ h + tau)) && offOK X h tau c (N / X)

/-- `∑_j (R'_ij + h) X^j` for row `i` (chunks `u`), as a difference of natural numbers. -/
def rowNum (p : Params) (W : List (ℕ × List (List ℕ))) (i : ℕ) (u : List (List ℕ)) : ℕ :=
  p.T * (2 ^ p.w) ^ i * packC (2 ^ p.w) u + posSum p i 0 W 0 + 2 ^ (p.w - 1) * ones (2 ^ p.w) p.n
    - (negSum p i 0 W 0 + p.T * 2 ^ (p.wm - 1) * (2 ^ p.w) ^ i * ones (2 ^ p.w) (p.n - i))

/-- The check of row `i`: the digits of `rowNum` from `i` on. -/
def rowOK (p : Params) (W : List (ℕ × List (List ℕ))) (i : ℕ) (u : List (List ℕ)) : Bool :=
  decide (2 ^ (p.w - 1) + ((p.n - 1) * p.tau + 1) ≤ (rowNum p W i u >>> (p.w * i)) % 2 ^ p.w) &&
    offOK (2 ^ p.w) (2 ^ (p.w - 1)) p.tau (p.n - i - 1) ((rowNum p W i u >>> (p.w * i)) / 2 ^ p.w)

/-- The checks of rows `i, i+1, …`. -/
def rowsOK (p : Params) (W : List (ℕ × List (List ℕ))) : ℕ → List (List (List ℕ)) → Bool
  | _, [] => true
  | i, u :: us => rowOK p W i u && rowsOK p W (i + 1) us

/-- Row `i` has `n - i` entries, each less than `2^wm`. -/
def rowsDataOK (p : Params) : ℕ → List (List (List ℕ)) → Bool
  | _, [] => true
  | i, u :: us => decide (u.flatten.length = p.n - i) &&
      u.flatten.all (fun x => decide (x < 2 ^ p.wm)) && rowsDataOK p (i + 1) us

/-- Witness vector `k` has `n - k` entries, each less than `2^wl`, and `d_k ≤ Dmax`. -/
def witDataOK (p : Params) : ℕ → List (ℕ × List (List ℕ)) → Bool
  | _, [] => true
  | k, (d, l) :: r => decide (l.flatten.length = p.n - k) &&
      l.flatten.all (fun x => decide (x < 2 ^ p.wl)) && decide (d ≤ p.Dmax) &&
      witDataOK p (k + 1) r

/-- The conditions on the data that do not depend on a row. -/
def dataOK (p : Params) (U : List (List (List ℕ))) (W : List (ℕ × List (List ℕ))) : Bool :=
  decide (U.length = p.n) && decide (W.length = p.n) && decide (1 ≤ p.w) && decide (0 < p.T) &&
    decide (p.T * 2 ^ (p.wm - 1) + p.n * p.Dmax * 2 ^ (p.wl - 1) * 2 ^ (p.wl - 1) <
      2 ^ (p.w - 1)) &&
    rowsDataOK p 0 U && witDataOK p 0 W

/-- The upper rows (as integers) that the data `U` stores. -/
def decodeRows (p : Params) (U : List (List (List ℕ))) : List (List ℤ) :=
  U.map fun u => u.flatten.map fun x : ℕ => (x : ℤ) - ((2 ^ (p.wm - 1) : ℕ) : ℤ)

/-! ### Packing -/

theorem packL_eq (B : ℕ) : ∀ xs : List ℕ,
    packL B xs = ∑ j ∈ range xs.length, xs.getD j 0 * B ^ j
  | [] => by simp [packL]
  | a :: r => by
    rw [packL, packL_eq B r, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem packL_append (B : ℕ) : ∀ xs ys : List ℕ,
    packL B (xs ++ ys) = packL B xs + B ^ xs.length * packL B ys
  | [], ys => by simp [packL]
  | a :: r, ys => by
    simp only [List.cons_append, packL, packL_append B r ys, List.length_cons, pow_succ]
    ring

theorem packC_eq (B : ℕ) : ∀ ls : List (List ℕ), packC B ls = packL B ls.flatten
  | [] => by simp [packC, packL]
  | c :: r => by rw [packC, packC_eq B r, List.flatten_cons, packL_append]

theorem dig_packL (w : ℕ) : ∀ (xs : List ℕ), (∀ x ∈ xs, x < 2 ^ w) →
    ∀ j, dig w (packL (2 ^ w) xs) j = xs.getD j 0
  | [], _, j => by simp [dig, packL]
  | a :: r, h, j => by
    have ha : a < 2 ^ w := h a (by simp)
    have hr : ∀ x ∈ r, x < 2 ^ w := fun x hx => h x (by simp [hx])
    rcases j with _ | j
    · simp only [dig, packL, mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · have := dig_packL w r hr j
      simp only [dig] at this ⊢
      rw [List.getD_cons_succ, ← this, packL, Nat.mul_succ, Nat.add_comm (w * j) w,
        Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (a + _) w,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]

theorem ones_eq {X : ℕ} (hX : 2 ≤ X) (m : ℕ) : ones X m = ∑ t ∈ range m, X ^ t :=
  (Nat.geomSum_eq hX m).symm

/-- Re-indexing a vector placed at column `m`. -/
theorem shift_sum (X : ℤ) (a : ℕ → ℤ) {m n : ℕ} (hm : m ≤ n) :
    X ^ m * ∑ t ∈ range (n - m), a t * X ^ t =
      ∑ j ∈ range n, (if m ≤ j then a (j - m) else 0) * X ^ j := by
  rw [Finset.mul_sum]
  have hsplit : range n = range m ∪ Finset.Ico m n := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hm]
  rw [hsplit, Finset.sum_union (by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 m n)]
  have h0 : ∑ j ∈ range m, (if m ≤ j then a (j - m) else 0) * X ^ j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_range] at hj
      simp [not_le.mpr hj]
  rw [h0, zero_add, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [le_add_iff_nonneg_right, Nat.zero_le, ite_true, Nat.add_sub_cancel_left, pow_add]
  ring

/-! ### Digits -/

/-- The digits of a number given by digits `< X`. -/
theorem digit_of_sum {X : ℕ} (hX : 1 ≤ X) (a : ℕ → ℕ) : ∀ {n : ℕ}, (∀ j < n, a j < X) →
    ∀ i < n, (∑ j ∈ range n, a j * X ^ j) / X ^ i % X = a i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, ha, i, hi => by
    have low : ∀ m ≤ n + 1, ∑ j ∈ range m, a j * X ^ j < X ^ m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have h1 := ih (by omega)
        have h2 : a m + 1 ≤ X := ha m (by omega)
        have h3 : (a m + 1) * X ^ m ≤ X * X ^ m := Nat.mul_le_mul_right _ h2
        rw [Nat.mul_comm X] at h3
        nlinarith
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Finset.sum_range_succ]
      have hd : X ^ (i + 1) ∣ a n * X ^ n := Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _
      obtain ⟨c, hc⟩ := hd
      rw [hc]
      have hpos : 0 < X ^ i := by positivity
      rw [show X ^ (i + 1) * c = X ^ i * (X * c) by ring, Nat.add_mul_div_left _ _ hpos,
        Nat.add_mul_mod_self_left]
      exact digit_of_sum hX a (fun j hj => ha j (by omega)) i hi
    · rw [Finset.sum_range_succ]
      have hlow := low i (by omega)
      have hpos : 0 < X ^ i := by positivity
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, zero_add,
        Nat.mod_eq_of_lt (ha i (by omega))]

theorem offOK_spec {X h tau : ℕ} : ∀ {c N : ℕ}, offOK X h tau c N = true →
    ∀ t < c, h ≤ N / X ^ t % X + tau ∧ N / X ^ t % X ≤ h + tau
  | 0, _, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | c + 1, N, hc, t, ht => by
    simp only [offOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    rcases t with _ | t
    · simpa using ⟨h1, h2⟩
    · have := offOK_spec h3 t (by omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

/-! ### The entries -/

section Entries

variable (p : Params) (U : List (List (List ℕ))) (W : List (ℕ × List (List ℕ)))

/-- `M_{i, i+t}`. -/
def ent (i t : ℕ) : ℤ := (((U.getD i []).flatten.getD t 0 : ℕ) : ℤ) - ((2 ^ (p.wm - 1) : ℕ) : ℤ)

/-- `d_k`. -/
def dw (k : ℕ) : ℕ := (W.getD k (0, [])).1

/-- The chunks of witness vector `k`. -/
def lv (k : ℕ) : List ℕ := (W.getD k (0, [])).2.flatten

/-- Witness vector `k` at column `j`: `ℓ_k[j - k]`, `0` for `j < k`. -/
def lw (k j : ℕ) : ℤ :=
  if k ≤ j then (((lv W k).getD (j - k) 0 : ℕ) : ℤ) - ((2 ^ (p.wl - 1) : ℕ) : ℤ) else 0

/-- Row `i` of `R` with the upper part of the matrix only; for `j ≥ i` it is `R_ij`. -/
def rowR (i j : ℕ) : ℤ :=
  (p.T : ℤ) * (if i ≤ j then ent p U i (j - i) else 0) -
    ∑ k ∈ range p.n, (if k ≤ i then (dw W k : ℤ) * lw p W k i * lw p W k j else 0)

end Entries

/-- The data conditions, unpacked. -/
structure DataSpec (p : Params) (U : List (List (List ℕ))) (W : List (ℕ × List (List ℕ))) :
    Prop where
  hU : U.length = p.n
  hW : W.length = p.n
  hw : 1 ≤ p.w
  hT : 0 < p.T
  hb : p.T * 2 ^ (p.wm - 1) + p.n * p.Dmax * 2 ^ (p.wl - 1) * 2 ^ (p.wl - 1) < 2 ^ (p.w - 1)
  rowLen : ∀ i < p.n, (U.getD i []).flatten.length = p.n - i
  rowLt : ∀ i < p.n, ∀ x ∈ (U.getD i []).flatten, x < 2 ^ p.wm
  witLen : ∀ k < p.n, (lv W k).length = p.n - k
  witLt : ∀ k < p.n, ∀ x ∈ lv W k, x < 2 ^ p.wl
  dLe : ∀ k < p.n, dw W k ≤ p.Dmax

theorem rowsDataOK_spec (p : Params) : ∀ (U : List (List (List ℕ))) (i₀ : ℕ),
    rowsDataOK p i₀ U = true → ∀ i < U.length,
      (U.getD i []).flatten.length = p.n - (i₀ + i) ∧ ∀ x ∈ (U.getD i []).flatten, x < 2 ^ p.wm
  | [], _, _, i, hi => absurd hi (by simp)
  | u :: us, i₀, h, i, hi => by
    simp only [rowsDataOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases i with _ | i
    · exact ⟨by simpa using h1, fun x hx => by simpa using h2 x hx⟩
    · have := rowsDataOK_spec p us (i₀ + 1) h3 i (by simpa using hi)
      rw [List.getD_cons_succ, show i₀ + (i + 1) = i₀ + 1 + i by omega]
      exact this

theorem witDataOK_spec (p : Params) : ∀ (W : List (ℕ × List (List ℕ))) (k₀ : ℕ),
    witDataOK p k₀ W = true → ∀ k < W.length,
      (lv W k).length = p.n - (k₀ + k) ∧ (∀ x ∈ lv W k, x < 2 ^ p.wl) ∧ dw W k ≤ p.Dmax
  | [], _, _, k, hk => absurd hk (by simp)
  | (d, l) :: r, k₀, h, k, hk => by
    simp only [witDataOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases k with _ | k
    · simp only [lv, dw, List.getD_cons_zero]
      exact ⟨by simpa using h1, fun x hx => by simpa using h2 x hx, h3⟩
    · have := witDataOK_spec p r (k₀ + 1) h4 k (by simpa using hk)
      simp only [lv, dw, List.getD_cons_succ] at this ⊢
      rw [show k₀ + (k + 1) = k₀ + 1 + k by omega]
      exact this

theorem dataOK_spec {p : Params} {U : List (List (List ℕ))} {W : List (ℕ × List (List ℕ))}
    (h : dataOK p U W = true) : DataSpec p U W := by
  simp only [dataOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hU, hW⟩, hw⟩, hT⟩, hb⟩, hr⟩, hwit⟩ := h
  have hr' := rowsDataOK_spec p U 0 hr
  have hw' := witDataOK_spec p W 0 hwit
  exact ⟨hU, hW, hw, hT, hb,
    fun i hi => by simpa using (hr' i (by omega)).1,
    fun i hi => (hr' i (by omega)).2,
    fun k hk => by simpa using (hw' k (by omega)).1,
    fun k hk => (hw' k (by omega)).2.1,
    fun k hk => (hw' k (by omega)).2.2⟩

/-! ### The row sums -/

theorem negSum_eq (p : Params) (i : ℕ) : ∀ (W : List (ℕ × List (List ℕ))) (k : ℕ) (acc : ℕ),
    negSum p i k W acc = acc + ∑ m ∈ range W.length,
      if k + m ≤ i then dig p.wl (packC (2 ^ p.wl) (W.getD m (0, [])).2) (i - (k + m)) *
          (dw W m * (2 ^ p.w) ^ (k + m) * packC (2 ^ p.w) (W.getD m (0, [])).2)
        + dw W m * 2 ^ (p.wl - 1) * 2 ^ (p.wl - 1) * (2 ^ p.w) ^ (k + m) *
          ones (2 ^ p.w) (p.n - (k + m)) else 0
  | [], k, acc => by simp [negSum]
  | (d, l) :: W, k, acc => by
    rw [negSum, List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, dw, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hk : k ≤ i
    · rw [ite_eq_left hk, ite_eq_left hk, negSum_eq p i W (k + 1)]
      have : ∀ m, k + 1 + m = k + (m + 1) := fun m => by omega
      simp only [this, dw]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]
      have hz : ∀ m, ¬ (k + (m + 1) ≤ i) := fun m => by omega
      simp only [hz, ite_false, Finset.sum_const_zero, add_zero]

theorem posSum_eq (p : Params) (i : ℕ) : ∀ (W : List (ℕ × List (List ℕ))) (k : ℕ) (acc : ℕ),
    posSum p i k W acc = acc + ∑ m ∈ range W.length,
      if k + m ≤ i then dig p.wl (packC (2 ^ p.wl) (W.getD m (0, [])).2) (i - (k + m)) *
          (2 ^ (p.wl - 1) * dw W m * (2 ^ p.w) ^ (k + m) * ones (2 ^ p.w) (p.n - (k + m)))
        + 2 ^ (p.wl - 1) * dw W m * (2 ^ p.w) ^ (k + m) * packC (2 ^ p.w) (W.getD m (0, [])).2
        else 0
  | [], k, acc => by simp [posSum]
  | (d, l) :: W, k, acc => by
    rw [posSum, List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, dw, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hk : k ≤ i
    · rw [ite_eq_left hk, ite_eq_left hk, posSum_eq p i W (k + 1)]
      have : ∀ m, k + 1 + m = k + (m + 1) := fun m => by omega
      simp only [this, dw]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]
      have hz : ∀ m, ¬ (k + (m + 1) ≤ i) := fun m => by omega
      simp only [hz, ite_false, Finset.sum_const_zero, add_zero]

/-- Term `m` of `negSum`. -/
def negTerm (p : Params) (W : List (ℕ × List (List ℕ))) (i m : ℕ) : ℕ :=
  if m ≤ i then dig p.wl (packC (2 ^ p.wl) (W.getD m (0, [])).2) (i - m) *
      (dw W m * (2 ^ p.w) ^ m * packC (2 ^ p.w) (W.getD m (0, [])).2)
    + dw W m * 2 ^ (p.wl - 1) * 2 ^ (p.wl - 1) * (2 ^ p.w) ^ m * ones (2 ^ p.w) (p.n - m) else 0

/-- Term `m` of `posSum`. -/
def posTerm (p : Params) (W : List (ℕ × List (List ℕ))) (i m : ℕ) : ℕ :=
  if m ≤ i then dig p.wl (packC (2 ^ p.wl) (W.getD m (0, [])).2) (i - m) *
      (2 ^ (p.wl - 1) * dw W m * (2 ^ p.w) ^ m * ones (2 ^ p.w) (p.n - m))
    + 2 ^ (p.wl - 1) * dw W m * (2 ^ p.w) ^ m * packC (2 ^ p.w) (W.getD m (0, [])).2 else 0

theorem negSum_zero (p : Params) (i : ℕ) (W : List (ℕ × List (List ℕ))) :
    negSum p i 0 W 0 = ∑ m ∈ range W.length, negTerm p W i m := by
  rw [negSum_eq]; simp [negTerm]

theorem posSum_zero (p : Params) (i : ℕ) (W : List (ℕ × List (List ℕ))) :
    posSum p i 0 W 0 = ∑ m ∈ range W.length, posTerm p W i m := by
  rw [posSum_eq]; simp [posTerm]

section RowNum

variable {p : Params} {U : List (List (List ℕ))} {W : List (ℕ × List (List ℕ))}

theorem two_le_X (hd : DataSpec p U W) : 2 ≤ 2 ^ p.w :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ p.w := Nat.pow_le_pow_right (by norm_num) hd.hw

/-- The witness vector `m`, placed at column `m`, as a sum over the columns. -/
theorem castQ (hd : DataSpec p U W) {m : ℕ} (hm : m < p.n) :
    (((2 ^ p.w) ^ m * packC (2 ^ p.w) (W.getD m (0, [])).2 : ℕ) : ℤ) =
      ∑ j ∈ range p.n, (if m ≤ j then (((lv W m).getD (j - m) 0 : ℕ) : ℤ) else 0) *
        ((2 ^ p.w : ℕ) : ℤ) ^ j := by
  rw [packC_eq, packL_eq]
  rw [show (W.getD m (0, [])).2.flatten = lv W m from rfl, hd.witLen m hm]
  push_cast
  exact shift_sum _ (fun t => (((lv W m).getD t 0 : ℕ) : ℤ)) hm.le

theorem castO (hd : DataSpec p U W) {m : ℕ} (hm : m ≤ p.n) :
    (((2 ^ p.w) ^ m * ones (2 ^ p.w) (p.n - m) : ℕ) : ℤ) =
      ∑ j ∈ range p.n, (if m ≤ j then (1 : ℤ) else 0) * ((2 ^ p.w : ℕ) : ℤ) ^ j := by
  rw [ones_eq (two_le_X hd)]
  push_cast
  rw [← shift_sum _ (fun _ => (1 : ℤ)) hm]
  simp

theorem castNeg (hd : DataSpec p U W) (i : ℕ) {m : ℕ} (hm : m < p.n) :
    ((negTerm p W i m : ℕ) : ℤ) = ∑ j ∈ range p.n, (if m ≤ i then (dw W m : ℤ) *
        ((((lv W m).getD (i - m) 0 : ℕ) : ℤ) *
          (if m ≤ j then (((lv W m).getD (j - m) 0 : ℕ) : ℤ) else 0) +
        ((2 ^ (p.wl - 1) : ℕ) : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (if m ≤ j then (1 : ℤ) else 0))
        else 0) * ((2 ^ p.w : ℕ) : ℤ) ^ j := by
  unfold negTerm
  split_ifs with hmi
  · rw [packC_eq, dig_packL p.wl (W.getD m (0, [])).2.flatten (hd.witLt m hm),
      show (W.getD m (0, [])).2.flatten = lv W m from rfl]
    have hQ := castQ hd hm
    have hO := castO hd hm.le
    have : ((((lv W m).getD (i - m) 0 * (dw W m * (2 ^ p.w) ^ m *
        packC (2 ^ p.w) (W.getD m (0, [])).2) + dw W m * 2 ^ (p.wl - 1) * 2 ^ (p.wl - 1) *
        (2 ^ p.w) ^ m * ones (2 ^ p.w) (p.n - m) : ℕ) : ℤ)) =
        (((lv W m).getD (i - m) 0 : ℕ) : ℤ) * (dw W m : ℤ) *
          (((2 ^ p.w) ^ m * packC (2 ^ p.w) (W.getD m (0, [])).2 : ℕ) : ℤ) +
        (dw W m : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) *
          (((2 ^ p.w) ^ m * ones (2 ^ p.w) (p.n - m) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, hQ, hO, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp

theorem castPos (hd : DataSpec p U W) (i : ℕ) {m : ℕ} (hm : m < p.n) :
    ((posTerm p W i m : ℕ) : ℤ) = ∑ j ∈ range p.n, (if m ≤ i then
        ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (dw W m : ℤ) *
        ((((lv W m).getD (i - m) 0 : ℕ) : ℤ) * (if m ≤ j then (1 : ℤ) else 0) +
          (if m ≤ j then (((lv W m).getD (j - m) 0 : ℕ) : ℤ) else 0))
        else 0) * ((2 ^ p.w : ℕ) : ℤ) ^ j := by
  unfold posTerm
  split_ifs with hmi
  · rw [packC_eq, dig_packL p.wl (W.getD m (0, [])).2.flatten (hd.witLt m hm),
      show (W.getD m (0, [])).2.flatten = lv W m from rfl]
    have hQ := castQ hd hm
    have hO := castO hd hm.le
    have : ((((lv W m).getD (i - m) 0 * (2 ^ (p.wl - 1) * dw W m * (2 ^ p.w) ^ m *
        ones (2 ^ p.w) (p.n - m)) + 2 ^ (p.wl - 1) * dw W m * (2 ^ p.w) ^ m *
        packC (2 ^ p.w) (W.getD m (0, [])).2 : ℕ) : ℤ)) =
        (((lv W m).getD (i - m) 0 : ℕ) : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (dw W m : ℤ) *
          (((2 ^ p.w) ^ m * ones (2 ^ p.w) (p.n - m) : ℕ) : ℤ) +
        ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (dw W m : ℤ) *
          (((2 ^ p.w) ^ m * packC (2 ^ p.w) (W.getD m (0, [])).2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, hQ, hO, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp

/-- The integer that `rowNum` represents. -/
theorem rowNum_eq (hd : DataSpec p U W) {i : ℕ} (hi : i < p.n) :
    (((p.T * (2 ^ p.w) ^ i * packC (2 ^ p.w) (U.getD i []) + posSum p i 0 W 0 +
        2 ^ (p.w - 1) * ones (2 ^ p.w) p.n : ℕ) : ℤ) -
      ((negSum p i 0 W 0 + p.T * 2 ^ (p.wm - 1) * (2 ^ p.w) ^ i * ones (2 ^ p.w) (p.n - i) : ℕ) :
        ℤ)) = ∑ j ∈ range p.n, (rowR p U W i j + ((2 ^ (p.w - 1) : ℕ) : ℤ)) *
          ((2 ^ p.w : ℕ) : ℤ) ^ j := by
  have hX := two_le_X hd
  have hA : ((p.T * (2 ^ p.w) ^ i * packC (2 ^ p.w) (U.getD i []) : ℕ) : ℤ) =
      ∑ j ∈ range p.n, ((p.T : ℤ) * (if i ≤ j then
        (((U.getD i []).flatten.getD (j - i) 0 : ℕ) : ℤ) else 0)) * ((2 ^ p.w : ℕ) : ℤ) ^ j := by
    rw [packC_eq, packL_eq, hd.rowLen i hi]
    push_cast
    rw [mul_assoc, shift_sum _ (fun t => ((((U.getD i []).flatten.getD t 0 : ℕ) : ℤ))) hi.le,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hC : ((p.T * 2 ^ (p.wm - 1) * (2 ^ p.w) ^ i * ones (2 ^ p.w) (p.n - i) : ℕ) : ℤ) =
      ∑ j ∈ range p.n, ((p.T : ℤ) * ((2 ^ (p.wm - 1) : ℕ) : ℤ) * (if i ≤ j then (1 : ℤ) else 0)) *
        ((2 ^ p.w : ℕ) : ℤ) ^ j := by
    have := castO hd hi.le
    have e : ((p.T * 2 ^ (p.wm - 1) * (2 ^ p.w) ^ i * ones (2 ^ p.w) (p.n - i) : ℕ) : ℤ) =
        (p.T : ℤ) * ((2 ^ (p.wm - 1) : ℕ) : ℤ) *
          (((2 ^ p.w) ^ i * ones (2 ^ p.w) (p.n - i) : ℕ) : ℤ) := by push_cast; ring
    rw [e, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB : ((2 ^ (p.w - 1) * ones (2 ^ p.w) p.n : ℕ) : ℤ) =
      ∑ j ∈ range p.n, ((2 ^ (p.w - 1) : ℕ) : ℤ) * ((2 ^ p.w : ℕ) : ℤ) ^ j := by
    rw [ones_eq hX, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    push_cast; rfl
  rw [posSum_zero, negSum_zero, hd.hW]
  simp only [Nat.cast_add, Nat.cast_sum]
  rw [hA, hB, hC, Finset.sum_congr rfl fun m hm => castPos hd i (Finset.mem_range.mp hm),
    Finset.sum_congr rfl fun m hm => castNeg hd i (Finset.mem_range.mp hm),
    Finset.sum_comm (s := range p.n) (t := range p.n)
      (f := fun m j => (if m ≤ i then ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (dw W m : ℤ) *
        ((((lv W m).getD (i - m) 0 : ℕ) : ℤ) * (if m ≤ j then (1 : ℤ) else 0) +
          (if m ≤ j then (((lv W m).getD (j - m) 0 : ℕ) : ℤ) else 0))
        else 0) * ((2 ^ p.w : ℕ) : ℤ) ^ j),
    Finset.sum_comm (s := range p.n) (t := range p.n)
      (f := fun m j => (if m ≤ i then (dw W m : ℤ) *
        ((((lv W m).getD (i - m) 0 : ℕ) : ℤ) *
          (if m ≤ j then (((lv W m).getD (j - m) 0 : ℕ) : ℤ) else 0) +
        ((2 ^ (p.wl - 1) : ℕ) : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (if m ≤ j then (1 : ℤ) else 0))
        else 0) * ((2 ^ p.w : ℕ) : ℤ) ^ j)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hmj : ∀ m ∈ range p.n, ((if m ≤ i then ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (dw W m : ℤ) *
        ((((lv W m).getD (i - m) 0 : ℕ) : ℤ) * (if m ≤ j then (1 : ℤ) else 0) +
          (if m ≤ j then (((lv W m).getD (j - m) 0 : ℕ) : ℤ) else 0)) else 0) -
      (if m ≤ i then (dw W m : ℤ) *
        ((((lv W m).getD (i - m) 0 : ℕ) : ℤ) *
          (if m ≤ j then (((lv W m).getD (j - m) 0 : ℕ) : ℤ) else 0) +
        ((2 ^ (p.wl - 1) : ℕ) : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) * (if m ≤ j then (1 : ℤ) else 0))
        else 0)) = -(if m ≤ i then (dw W m : ℤ) * lw p W m i * lw p W m j else 0) := by
    intro m _
    unfold lw
    by_cases hmi : m ≤ i
    · by_cases hmj : m ≤ j
      · simp only [hmi, hmj, ↓reduceIte]; ring
      · simp only [hmi, hmj, ↓reduceIte]; ring
    · simp [hmi]
  have hsum := Finset.sum_congr rfl hmj
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
  unfold rowR ent
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    linear_combination ((2 ^ p.w : ℕ) : ℤ) ^ j * hsum
  · simp only [hij, ↓reduceIte]
    linear_combination ((2 ^ p.w : ℕ) : ℤ) ^ j * hsum

end RowNum

/-! ### From the row checks to the entries of `R` -/

theorem abs_sub_half_le {x B : ℕ} (hx : x < 2 ^ B) :
    |(x : ℤ) - ((2 ^ (B - 1) : ℕ) : ℤ)| ≤ ((2 ^ (B - 1) : ℕ) : ℤ) := by
  have h2 : 2 ^ B ≤ 2 * 2 ^ (B - 1) := by
    rcases B with _ | B
    · simp
    · simp [pow_succ, mul_comm]
  have h2' : ((2 ^ B : ℕ) : ℤ) ≤ 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by exact_mod_cast h2
  have hx' : (x : ℤ) < ((2 ^ B : ℕ) : ℤ) := by exact_mod_cast hx
  have h0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  rw [abs_le]
  constructor <;> linarith

theorem getD_lt {xs : List ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ x ∈ xs, x < B) (t : ℕ) :
    xs.getD t 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : xs[t]? with _ | x
  · simpa using hB
  · simpa using h x (List.mem_of_getElem? hx)

theorem abs_rowR_le {p : Params} {U : List (List (List ℕ))} {W : List (ℕ × List (List ℕ))}
    (hd : DataSpec p U W) {i : ℕ} (hi : i < p.n) (j : ℕ) :
    |rowR p U W i j| ≤ ((p.T * 2 ^ (p.wm - 1) + p.n * p.Dmax * 2 ^ (p.wl - 1) * 2 ^ (p.wl - 1) :
      ℕ) : ℤ) := by
  unfold rowR
  have hl : ∀ k < p.n, ∀ j, |lw p W k j| ≤ ((2 ^ (p.wl - 1) : ℕ) : ℤ) := by
    intro k hk j
    unfold lw
    split_ifs
    · exact abs_sub_half_le (getD_lt (by positivity) (hd.witLt k hk) _)
    · simp
  have h1 : |(p.T : ℤ) * (if i ≤ j then ent p U i (j - i) else 0)| ≤
      (p.T : ℤ) * ((2 ^ (p.wm - 1) : ℕ) : ℤ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · exact abs_sub_half_le (getD_lt (by positivity) (hd.rowLt i hi) _)
    · simp
  have h2 : |∑ k ∈ range p.n, (if k ≤ i then (dw W k : ℤ) * lw p W k i * lw p W k j else 0)| ≤
      ∑ _k ∈ range p.n, (p.Dmax : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) * ((2 ^ (p.wl - 1) : ℕ) : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Finset.mem_range] at hk
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      have h3 := hl k hk i
      have h4 := hl k hk j
      have h5 : (dw W k : ℤ) ≤ p.Dmax := by exact_mod_cast hd.dLe k hk
      have : (0 : ℤ) ≤ |lw p W k i| := abs_nonneg _
      have : (0 : ℤ) ≤ |lw p W k j| := abs_nonneg _
      have : (0 : ℤ) ≤ (dw W k : ℤ) := by positivity
      gcongr
    · simp only [abs_zero]; positivity
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by push_cast; ring

theorem rowOK_spec {p : Params} {U : List (List (List ℕ))} {W : List (ℕ × List (List ℕ))}
    (hd : DataSpec p U W) {i : ℕ} (hi : i < p.n) (h : rowOK p W i (U.getD i []) = true) :
    (((p.n - 1) * p.tau + 1 : ℕ) : ℤ) ≤ rowR p U W i i ∧
      ∀ j, i < j → j < p.n → |rowR p U W i j| ≤ p.tau := by
  have hX : 2 ≤ 2 ^ p.w := two_le_X hd
  have hX1 : 1 ≤ 2 ^ p.w := by omega
  have hhX : 2 ^ p.w = 2 * 2 ^ (p.w - 1) := by
    rw [← pow_succ']; congr 1; have := hd.hw; omega
  have hbound : ∀ j, |rowR p U W i j| < ((2 ^ (p.w - 1) : ℕ) : ℤ) := fun j =>
    lt_of_le_of_lt (abs_rowR_le hd hi j) (by exact_mod_cast hd.hb)
  set a : ℕ → ℕ := fun j => (rowR p U W i j + ((2 ^ (p.w - 1) : ℕ) : ℤ)).toNat with hadef
  have ha : ∀ j, (a j : ℤ) = rowR p U W i j + ((2 ^ (p.w - 1) : ℕ) : ℤ) := fun j => by
    have := abs_lt.mp (hbound j)
    rw [hadef]; simp only; rw [Int.toNat_of_nonneg (by linarith)]
  have haX : ∀ j < p.n, a j < 2 ^ p.w := fun j _ => by
    have := abs_lt.mp (hbound j)
    have := ha j
    omega
  -- `rowNum` is `∑_j a_j X^j`
  have hnum : rowNum p W i (U.getD i []) = ∑ j ∈ range p.n, a j * (2 ^ p.w) ^ j := by
    have he := rowNum_eq hd hi
    have hnn : (0 : ℤ) ≤ ∑ j ∈ range p.n, (rowR p U W i j + ((2 ^ (p.w - 1) : ℕ) : ℤ)) *
        ((2 ^ p.w : ℕ) : ℤ) ^ j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by rw [← ha]; positivity) (by positivity)
    have hnn' := hnn
    rw [← he] at hnn'
    have hle := Nat.cast_le.mp (sub_nonneg.mp hnn')
    unfold rowNum
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sub hle, he]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]
    push_cast
    ring
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [hnum, Nat.shiftRight_eq_div_pow, pow_mul] at h
  obtain ⟨hdiag, hoff⟩ := h
  rw [digit_of_sum hX1 a haX i hi] at hdiag
  refine ⟨?_, fun j hij hjn => ?_⟩
  · have := ha i
    generalize 2 ^ (p.w - 1) = H at *
    generalize (p.n - 1) * p.tau + 1 = D at *
    omega
  · have ho := offOK_spec hoff (j - i - 1) (by omega)
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← pow_add,
      show i + (j - i - 1 + 1) = j by omega, digit_of_sum hX1 a haX j hjn] at ho
    have := ha j
    rw [abs_le]
    generalize 2 ^ (p.w - 1) = H at *
    constructor <;> omega

/-! ### Gershgorin -/

/-- A symmetric real matrix with diagonal at least `(n - 1) τ + 1` and entries off the diagonal
of absolute value at most `τ` has quadratic form at least `‖x‖²`. -/
theorem gershgorin {n : ℕ} (R : Fin n → Fin n → ℝ) (tau : ℝ)
    (hdiag : ∀ i, (n - 1 : ℝ) * tau + 1 ≤ R i i)
    (hoff : ∀ i j, i ≠ j → |R i j| ≤ tau) (x : Fin n → ℝ) :
    ∑ i, x i * x i ≤ ∑ i, ∑ j, R i j * x i * x j := by
  have hoff' : ∀ i j, i ≠ j → -(tau / 2 * (x i * x i + x j * x j)) ≤ R i j * x i * x j := by
    intro i j hij
    have h1 := hoff i j hij
    have hq : |x i * x j| ≤ (x i * x i + x j * x j) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
    have h2 : |R i j * x i * x j| ≤ tau * ((x i * x i + x j * x j) / 2) := by
      rw [mul_assoc, abs_mul]
      exact mul_le_mul h1 hq (abs_nonneg _) ((abs_nonneg _).trans h1)
    have := (abs_le.mp h2).1
    linarith
  have hrow : ∀ i, R i i * x i * x i - ∑ j ∈ Finset.univ.erase i, tau / 2 * (x i * x i + x j * x j)
      ≤ ∑ j, R i j * x i * x j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ Finset.univ.erase i, -(tau / 2 * (x i * x i + x j * x j)) ≤
        ∑ j ∈ Finset.univ.erase i, R i j * x i * x j :=
      Finset.sum_le_sum fun j hj => hoff' i j (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_neg_distrib] at this
    linarith
  have herase : ∀ (f : Fin n → ℝ) i, ∑ j ∈ Finset.univ.erase i, f j = ∑ j, f j - f i := by
    intro f i; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; ring
  have hcount : ∑ i, ∑ j ∈ Finset.univ.erase i, tau / 2 * (x i * x i + x j * x j) =
      ((n : ℝ) - 1) * tau * ∑ i, x i * x i := by
    have hinner : ∀ i, ∑ j ∈ Finset.univ.erase i, tau / 2 * (x i * x i + x j * x j) =
        (n : ℝ) * (tau / 2) * (x i * x i) + tau / 2 * ∑ j, x j * x j - tau * (x i * x i) := by
      intro i
      rw [herase]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp only [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  rw [Finset.sum_sub_distrib, hcount] at this
  have hd : ∑ i, (((n : ℝ) - 1) * tau + 1) * (x i * x i) ≤ ∑ i, R i i * x i * x i :=
    Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hdiag i) (mul_self_nonneg _)
  rw [← Finset.mul_sum] at hd
  linarith

/-! ### The theorem -/

theorem symEntry_decodeRows {p : Params} {U : List (List (List ℕ))}
    {W : List (ℕ × List (List ℕ))} (hd : DataSpec p U W) {i j : ℕ} (hij : i ≤ j)
    (hj : j < p.n) : symEntry (decodeRows p U) i j = ent p U i (j - i) := by
  have hi : i < U.length := by rw [hd.hU]; omega
  have hlen := hd.rowLen i (by omega)
  have ht : j - i < U[i].flatten.length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hlen
    omega
  simp only [symEntry, decodeRows, ent, hij, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem ht]

/-- **Positive definiteness from the packed Gershgorin check.** If the data pass `dataOK` and
every row passes `rowOK`, the symmetric matrix of the upper rows `decodeRows p U`, read in `ℝ`, is
positive definite. -/
theorem posDef_of_check {p : Params} {U : List (List (List ℕ))} {W : List (ℕ × List (List ℕ))}
    (hdata : dataOK p U W = true) (hrows : ∀ i < p.n, rowOK p W i (U.getD i []) = true) :
    ((symMat (decodeRows p U) p.n).map (Int.cast : ℤ → ℝ)).PosDef := by
  have hd := dataOK_spec hdata
  set n := p.n with hn
  let R : Fin n → Fin n → ℝ := fun i j =>
    (p.T : ℝ) * ((symEntry (decodeRows p U) i j : ℤ) : ℝ) -
      ∑ m ∈ range n, (dw W m : ℝ) * (lw p W m i : ℝ) * (lw p W m j : ℝ)
  have hsymm : ∀ i j, R i j = R j i := by
    intro i j
    simp only [R, symEntry_comm (decodeRows p U) i j]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have hentry : ∀ i j : Fin n, (i : ℕ) ≤ j → R i j = (rowR p U W i j : ℝ) := by
    intro i j hij
    simp only [R, rowR, symEntry_decodeRows hd hij j.isLt, hij, ↓reduceIte]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rfl
    · simp [lw, show ¬ m ≤ (i : ℕ) from hm]
  have hrowspec : ∀ i : Fin n, _ := fun i => rowOK_spec hd i.isLt (hrows i i.isLt)
  have hdiag : ∀ i : Fin n, ((n : ℝ) - 1) * (p.tau : ℝ) + 1 ≤ R i i := by
    intro i
    rw [hentry i i le_rfl]
    have h1 := (hrowspec i).1
    have h2 : (((n - 1) * p.tau + 1 : ℕ) : ℝ) = ((n : ℝ) - 1) * p.tau + 1 := by
      have : 1 ≤ n := by have := i.isLt; omega
      push_cast [Nat.cast_sub this]; ring
    rw [← h2]
    exact_mod_cast h1
  have hoff : ∀ i j : Fin n, i ≠ j → |R i j| ≤ p.tau := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · rw [hentry i j h.le]
      exact_mod_cast (hrowspec i).2 j h j.isLt
    · rw [hsymm, hentry j i h.le]
      exact_mod_cast (hrowspec j).2 i h i.isLt
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [symMat, symEntry_comm (decodeRows p U) j i]
  · have hq : star x ⬝ᵥ ((symMat (decodeRows p U) n).map (Int.cast : ℤ → ℝ) *ᵥ x) =
        ∑ i : Fin n, ∑ j : Fin n, ((symEntry (decodeRows p U) i j : ℤ) : ℝ) * x i * x j := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, symMat,
        Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsplit : (p.T : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ((symEntry (decodeRows p U) i j : ℤ) : ℝ) * x i * x j =
        ∑ m ∈ range n, (dw W m : ℝ) * (∑ i : Fin n, (lw p W m i : ℝ) * x i) ^ 2 +
          ∑ i : Fin n, ∑ j : Fin n, R i j * x i * x j := by
      have e1 : ∀ m, (dw W m : ℝ) * (∑ i : Fin n, (lw p W m i : ℝ) * x i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            (dw W m : ℝ) * (lw p W m i : ℝ) * (lw p W m j : ℝ) * x i * x j := by
        intro m
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ m ∈ range n, (dw W m : ℝ) * (∑ i : Fin n, (lw p W m i : ℝ) * x i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (∑ m ∈ range n,
            (dw W m : ℝ) * (lw p W m i : ℝ) * (lw p W m j : ℝ)) * x i * x j := by
        rw [Finset.sum_congr rfl fun m _ => e1 m, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
      have e3 : ∑ i : Fin n, ∑ j : Fin n, R i j * x i * x j =
          ∑ i : Fin n, ∑ j : Fin n, ((p.T : ℝ) *
            (((symEntry (decodeRows p U) i j : ℤ) : ℝ) * x i * x j) -
            (∑ m ∈ range n, (dw W m : ℝ) * (lw p W m i : ℝ) * (lw p W m j : ℝ)) * x i * x j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [R]; ring
      rw [e2, e3]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hG := gershgorin R p.tau hdiag hoff x
    have hnn : 0 ≤ ∑ m ∈ range n, (dw W m : ℝ) * (∑ i : Fin n, (lw p W m i : ℝ) * x i) ^ 2 :=
      Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hpos : 0 < ∑ i : Fin n, x i * x i := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (mul_self_pos.mpr hk)
        (Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ k))
    have hTpos : (0 : ℝ) < p.T := by exact_mod_cast hd.hT
    rw [hq]
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have : (p.T : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ((symEntry (decodeRows p U) i j : ℤ) : ℝ) * x i * x j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hTpos.le hneg
    linarith

/-! ### Checks split into pieces of rows -/

theorem rowsOK_spec (p : Params) (W : List (ℕ × List (List ℕ))) :
    ∀ (L : List (List (List ℕ))) (i₀ : ℕ), rowsOK p W i₀ L = true →
      ∀ t < L.length, rowOK p W (i₀ + t) (L.getD t []) = true
  | [], _, _, t, ht => absurd ht (by simp)
  | u :: L, i₀, h, t, ht => by
    simp only [rowsOK, Bool.and_eq_true] at h
    rcases t with _ | t
    · simpa using h.1
    · have := rowsOK_spec p W L (i₀ + 1) h.2 t (by simpa using ht)
      rw [show i₀ + (t + 1) = i₀ + 1 + t by omega, List.getD_cons_succ]
      exact this

/-- `posDef_of_check` from checks of the pieces `[q c, q c + c)`, `q < m`, of the rows. -/
theorem posDef_of_chunks {p : Params} {U : List (List (List ℕ))} {W : List (ℕ × List (List ℕ))}
    (c m : ℕ) (hm : p.n ≤ m * c) (hdata : dataOK p U W = true)
    (hch : ∀ q < m, rowsOK p W (q * c) ((U.drop (q * c)).take c) = true) :
    ((symMat (decodeRows p U) p.n).map (Int.cast : ℤ → ℝ)).PosDef := by
  have hd := dataOK_spec hdata
  refine posDef_of_check hdata fun i hi => ?_
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hm; omega
    · exact h
  have hq : i / c < m := by
    rw [Nat.div_lt_iff_lt_mul hc]; omega
  have hmod := Nat.mod_lt i hc
  have hdm := Nat.div_add_mod' i c
  have h := rowsOK_spec p W _ _ (hch (i / c) hq) (i % c) (by
    rw [List.length_take, List.length_drop, hd.hU]
    exact lt_min hmod (by omega))
  rw [hdm] at h
  have hget : ((U.drop (i / c * c)).take c).getD (i % c) [] = U.getD i [] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hmod, ↓reduceIte,
      List.getElem?_drop, hdm]
  rwa [hget] at h

end MathlibExt.LinearAlgebra.PackedGershgorin
