/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumset
public import MathlibExt.Combinatorics.Additive.NathansonRestrictedSumset
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Sums with at least `r` distinct terms in the integers

For a nonempty finite set `A ⊆ ℤ` with `|A| = k`, `1 ≤ r ≤ k`, `r ≤ h` and `h ≥ 2`, the set
`h^(≥r) A` of sums of `h` elements of `A` with at least `r` distinct terms has at least
`h(k - 1) - r(r - 1) + 1` elements, and in the extremal cases named by Bhanja equality forces `A`
to be an arithmetic progression.

The proof uses Bhanja's decomposition `h^(≥r) A = (h - r) A + r^A`
(`atLeastDistinctSumset_eq_nsmul_add_restrictedSumset`), the Cauchy–Davenport bound for
integers, the lower bound `|r^A| ≥ r(k - r) + 1` (proved here by adding the maximum of `A`), the
classical fact that `|2A| = 2k - 1` forces an arithmetic progression, and Nathanson's inverse
theorem for restricted sumsets (`nathanson_restrictedSumset_inverse`).

## Main declarations

* `MetaMathlibExt.card_nsmul_ge_int`: `|nA| ≥ n(k - 1) + 1` in `ℤ`.
* `MetaMathlibExt.card_restrictedSumset_ge_int`: `|r^A| ≥ r(k - r) + 1` in `ℤ`.
* `MetaMathlibExt.isAPOfLength_of_card_two_nsmul`: `|2A| = 2k - 1` forces an arithmetic progression.
* `MetaMathlibExt.atLeastDistinctSumset_card_ge_int`: Bhanja, INTEGERS 25 (2025) A12, Theorem 12.
-/

open Finset
open scoped Pointwise

public section

namespace MetaMathlibExt

/-- `h(k - 1) - r(r - 1) = (h - r)(k - 1) + r(k - r)` for `1 ≤ r ≤ k` and `r ≤ h`. -/
theorem bhanja_arith {k r h : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (hrh : r ≤ h) :
    h * (k - 1) - r * (r - 1) = (h - r) * (k - 1) + r * (k - r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrh
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrk
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 1 + r' + t - 1 = r' + t by omega, show 1 + r' + s - (1 + r') = s by omega,
    show 1 + r' + t - (1 + r') = t by omega, show 1 + r' - 1 = r' by omega]
  have key : (1 + r' + s) * (r' + t) = (1 + r') * r' + (s * (r' + t) + (1 + r') * t) := by ring
  rw [key, Nat.add_sub_cancel_left]

/-- **Iterated Cauchy–Davenport in `ℤ`.** `|nA| ≥ n(|A| - 1) + 1`. -/
theorem card_nsmul_ge_int (A : Finset ℤ) (hA : A.Nonempty) :
    ∀ n : ℕ, n * (#A - 1) + 1 ≤ #(n • A)
  | 0 => by simp
  | n + 1 => by
    have ih := card_nsmul_ge_int A hA n
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hA.nsmul (n := n)) hA
    rw [succ_nsmul]
    have : 1 ≤ #A := hA.card_pos
    rw [Nat.succ_mul]
    omega

/-- `|nA| ≥ |2A| + (n - 2)(|A| - 1)` for `n ≥ 2` in `ℤ`. -/
theorem card_two_nsmul_add_le_card_nsmul_int (A : Finset ℤ) (hA : A.Nonempty) (n : ℕ)
    (hn : 2 ≤ n) : #(2 • A) + (n - 2) * (#A - 1) ≤ #(n • A) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hA.nsmul (n := n)) hA
    rw [show (n + 1) • A = n • A + A from succ_nsmul A n]
    have : n + 1 - 2 = (n - 2) + 1 := by omega
    rw [this, Nat.succ_mul]
    have : 1 ≤ #A := hA.card_pos
    omega

/-- **Restricted sumsets in `ℤ`.** `|r^A| ≥ r(|A| - r) + 1` for `1 ≤ r ≤ |A|`. -/
theorem card_restrictedSumset_ge_int (A : Finset ℤ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ #A → r * (#A - r) + 1 ≤ #(restrictedSumset r A) := by
  induction A using Finset.induction_on_max with
  | empty => intro r hr hrk; simp at hrk; omega
  | insert a s ha ih =>
    intro r hr hrk
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem has] at hrk ⊢
    rcases Nat.lt_or_ge #s r with hlt | hle
    · have hr' : r = #s + 1 := by omega
      subst hr'
      rw [Nat.sub_self, mul_zero, zero_add, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
        ← not_nonempty_iff_eq_empty, not_not]
      refine ⟨∑ x ∈ insert a s, x, mem_image.2 ⟨insert a s, ?_, rfl⟩⟩
      rw [mem_powersetCard]
      exact ⟨subset_rfl, card_insert_of_notMem has⟩
    · have ih' := ih r hr hle
      set Y := restrictedSumset r s with hYdef
      have hYne : Y.Nonempty := card_pos.1 (by omega)
      set M := Y.max' hYne
      obtain ⟨B, hB, hBM⟩ := mem_image.1 (max'_mem Y hYne)
      rw [mem_powersetCard] at hB
      set N := B.image (fun b => M - b + a)
      have hNsub : N ⊆ restrictedSumset r (insert a s) := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
        have haB : a ∉ B.erase b := fun h => has (hB.1 (mem_of_mem_erase h))
        refine mem_image.2 ⟨insert a (B.erase b), ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨insert_subset_insert a ((erase_subset _ _).trans hB.1), ?_⟩
          rw [card_insert_of_notMem haB, card_erase_of_mem hb, hB.2]
          omega
        · rw [sum_insert haB, sum_erase_eq_sub hb, hBM]
          ring
      have hYsub : Y ⊆ restrictedSumset r (insert a s) :=
        image_subset_image (powersetCard_mono (subset_insert a s))
      have hdisj : Disjoint Y N := by
        rw [disjoint_left]
        intro y hy hyN
        obtain ⟨b, hb, hby⟩ := mem_image.1 hyN
        have h1 : y ≤ M := le_max' Y y hy
        have h2 : b < a := ha b (hB.1 hb)
        omega
      have hNcard : #N = r := by
        rw [card_image_of_injective _ (fun b c hbc => by simpa using hbc), hB.2]
      calc r * (#s + 1 - r) + 1 = (r * (#s - r) + 1) + r := by
            rw [show #s + 1 - r = (#s - r) + 1 by omega, Nat.mul_succ]; ring
        _ ≤ #Y + #N := by rw [hNcard]; omega
        _ = #(Y ∪ N) := (card_union_of_disjoint hdisj).symm
        _ ≤ #(restrictedSumset r (insert a s)) := card_le_card (union_subset hYsub hNsub)

/-- **Small doubling `2k - 1` in `ℤ`.** If a finite set `A` of integers with `|A| ≥ 2` has
`|2A| = 2|A| - 1`, then `A` is an arithmetic progression of length `|A|`. -/
theorem isAPOfLength_of_card_two_nsmul (A : Finset ℤ) (hk : 2 ≤ #A)
    (hcard : #(2 • A) = 2 * #A - 1) : (A : Set ℤ).IsAPOfLength #A := by
  set k := #A with hkdef
  let f (i : ℕ) : ℤ := if hi : i < k then A.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  have enum (i : ℕ) (hi : i < k) : f i = A.orderEmbOfFin rfl ⟨i, hi⟩ := by simp [f, hi]
  have fmem (i : ℕ) (hi : i < k) : f i ∈ A := by rw [enum i hi]; exact orderEmbOfFin_mem ..
  have flt (i j : ℕ) (hij : i < j) (hj : j < k) : f i < f j := by
    rw [enum i (by omega), enum j hj]
    exact (A.orderEmbOfFin rfl).strictMono (show (⟨i, _⟩ : Fin k) < ⟨j, hj⟩ from hij)
  let c (j : ℕ) : ℤ := f (j / 2) + f ((j + 1) / 2)
  have csucc (j : ℕ) (hj : j + 1 < 2 * k - 1) : c j < c (j + 1) := by
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have e1 : 2 * i / 2 = i := by omega
      have e2 : (2 * i + 1) / 2 = i := by omega
      have e3 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
      simp only [c, e1, e2, e3]
      have := flt i (i + 1) (by omega) (by omega)
      omega
    · have e1 : (2 * i + 1) / 2 = i := by omega
      have e2 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
      have e3 : (2 * i + 1 + 1 + 1) / 2 = i + 1 := by omega
      simp only [c, e1, e2, e3]
      have := flt i (i + 1) (by omega) (by omega)
      omega
  have cstep : ∀ m j, j + m + 1 < 2 * k - 1 → c j < c (j + m + 1) := by
    intro m
    induction m with
    | zero => intro j hj; exact csucc j hj
    | succ m ih =>
      intro j hj
      exact (ih j (by omega)).trans (by
        have := csucc (j + m + 1) (by omega)
        rwa [show j + m + 1 + 1 = j + (m + 1) + 1 by omega] at this)
  have cmono : StrictMonoOn c (range (2 * k - 1) : Set ℕ) := by
    intro x hx y hy hxy
    have hy' := mem_range.1 hy
    have := cstep (y - x - 1) x (by omega)
    rwa [show x + (y - x - 1) + 1 = y by omega] at this
  set C := (range (2 * k - 1)).image c
  have hC2 : C ⊆ 2 • A := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have hj' := mem_range.1 hj
    rw [two_nsmul]
    exact add_mem_add (fmem _ (by omega)) (fmem _ (by omega))
  have hCcard : #C = 2 * k - 1 := by
    rw [card_image_of_injOn cmono.injOn, card_range]
  have hCeq : C = 2 • A := eq_of_subset_of_card_le hC2 (by rw [hcard, hCcard])
  have gap (i : ℕ) (hi1 : 1 ≤ i) (hi : i + 1 < k) : f (i + 1) - f i = f i - f (i - 1) := by
    have hx : f (i - 1) + f (i + 1) ∈ C := by
      rw [hCeq, two_nsmul]
      exact add_mem_add (fmem _ (by omega)) (fmem _ (by omega))
    obtain ⟨j, hj, hjx⟩ := mem_image.1 hx
    have hj' := mem_range.1 hj
    have lo : c (2 * i - 1) < c j := by
      have e1 : (2 * i - 1) / 2 = i - 1 := by omega
      have e2 : (2 * i - 1 + 1) / 2 = i := by omega
      simp only [c, e1, e2] at hjx ⊢
      rw [hjx]
      have := flt i (i + 1) (by omega) (by omega)
      omega
    have hi2 : c j < c (2 * i + 1) := by
      have e1 : (2 * i + 1) / 2 = i := by omega
      have e2 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
      simp only [c, e1, e2] at hjx ⊢
      rw [hjx]
      have := flt (i - 1) i (by omega) (by omega)
      omega
    have r1 := (cmono.lt_iff_lt (mem_coe.2 (mem_range.2 (by omega))) (mem_coe.2 hj)).1 lo
    have r2 := (cmono.lt_iff_lt (mem_coe.2 hj) (mem_coe.2 (mem_range.2 (by omega)))).1 hi2
    have hj2 : j = 2 * i := by omega
    subst hj2
    have e1 : 2 * i / 2 = i := by omega
    have e2 : (2 * i + 1) / 2 = i := by omega
    simp only [c, e1, e2] at hjx
    omega
  let d := f 1 - f 0
  have gapd (i : ℕ) (hi : i + 1 < k) : f (i + 1) - f i = d := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [gap (i + 1) (by omega) hi]
      simpa using ih (by omega)
  have term (i : ℕ) (hi : i < k) : f i = f 0 + i • d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [succ_nsmul, ← add_assoc, ← ih (by omega)]
      have := gapd i hi
      omega
  refine ⟨f 0, d, by simp [k], ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ : x ∈ Set.range (A.orderEmbOfFin rfl) := by simpa using hx
    exact ⟨i.val, by exact_mod_cast i.isLt, (term i i.isLt).symm.trans (enum i i.isLt)⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < k := by exact_mod_cast hi
    rw [← term i hi', enum i hi']
    exact orderEmbOfFin_mem ..

set_option linter.unusedVariables false in
/-- **Lower bound and inverse theorem for sums with at least $r$ distinct terms in $\mathbb{Z}$.**
Let $A$ be a nonempty finite set of integers with $|A| = k$, and let $r, h$ be natural numbers
with $1 \le r \le k$, $r \le h$ and $h \ge 2$. Write $h^{(\ge r)}A$ for the set of sums of $h$
elements of $A$, repetitions allowed, in which at least $r$ distinct elements occur. Then
$|h^{(\ge r)}A| \ge h(k - 1) - r(r - 1) + 1$. If equality holds and either $k \ge 2$ and
$h \ge r + 2$, or $k \ge 5$, $2 \le r \le k - 2$ and $h \in \{r, r + 1\}$, then $A$ is an
arithmetic progression of length $k$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 12, equation (7) (`integers-2025-A12-thm-12`). -/
theorem atLeastDistinctSumset_card_ge_int (A : Finset ℤ) (hA : A.Nonempty)
    (r h : ℕ) (hr : 1 ≤ r) (hrk : r ≤ A.card) (hrh : r ≤ h) (h2 : 2 ≤ h) :
    h * (A.card - 1) - r * (r - 1) + 1 ≤ (atLeastDistinctSumset h r A).card ∧
    ((atLeastDistinctSumset h r A).card = h * (A.card - 1) - r * (r - 1) + 1 →
      ((2 ≤ A.card ∧ r + 2 ≤ h) ∨
        (5 ≤ A.card ∧ 2 ≤ r ∧ r ≤ A.card - 2 ∧ (h = r ∨ h = r + 1))) →
      (A : Set ℤ).IsAPOfLength A.card) := by
  rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A hA r h hr hrk hrh]
  have hX := card_nsmul_ge_int A hA (h - r)
  have hY := card_restrictedSumset_ge_int A r hr hrk
  have hYne : (restrictedSumset r A).Nonempty := card_pos.1 (by omega)
  have hXY := cauchy_davenport_add_of_linearOrder_isCancelAdd (hA.nsmul (n := h - r)) hYne
  have arith := bhanja_arith hr hrk hrh
  rw [arith]
  have hsplit : 2 ≤ h - r → (h - r) * (#A - 1) = 2 * (#A - 1) + (h - r - 2) * (#A - 1) :=
    fun hh => by rw [← Nat.add_mul]; congr 1; omega
  have h2A : 2 ≤ h - r → #(2 • A) + (h - r - 2) * (#A - 1) ≤ #((h - r) • A) :=
    fun hh => card_two_nsmul_add_le_card_nsmul_int A hA (h - r) hh
  have hlb2 := card_nsmul_ge_int A hA 2
  generalize (h - r - 2) * (#A - 1) = R at hsplit h2A
  generalize (h - r) * (#A - 1) = P at hX hXY hsplit ⊢
  generalize hQ : r * (#A - r) = Q at hY ⊢
  refine ⟨by omega, ?_⟩
  intro heq hcase
  have hXeq : #((h - r) • A) = P + 1 := by omega
  have hYeq : #(restrictedSumset r A) = Q + 1 := by omega
  rcases hcase with ⟨hk2, hrh2⟩ | ⟨hk5, hr2, hrk2, -⟩
  · have hP := hsplit (by omega)
    have h2A' := h2A (by omega)
    refine isAPOfLength_of_card_two_nsmul A hk2 ?_
    omega
  · refine nathanson_restrictedSumset_inverse A hk5 r hr2 hrk2 ?_
    rw [hYeq, ← hQ, Nat.mul_sub, pow_two]

end MetaMathlibExt
