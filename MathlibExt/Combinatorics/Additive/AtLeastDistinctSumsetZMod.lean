/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumset
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
public import Mathlib.Data.ZMod.Defs
import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumsetInt
import MathlibExt.Combinatorics.Additive.DiasDaSilvaHamidoune
import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTerms
import MathlibExt.Combinatorics.Additive.VosperNsmul
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sums with at least `r` distinct terms modulo a prime

Bhanja's Theorems 9 and 11 (INTEGERS 25 (2025), A12). By Bhanja's decomposition
`h^(≥r) A = (h - r) A + r^A`, the two-set Cauchy–Davenport theorem combined with the iterated
Cauchy–Davenport bound for `(h - r) A` and the Dias da Silva–Hamidoune bound for `r^A` gives the
lower bound `min (p, h(k - 1) - r(r - 1) + 1)`. The interval `{0, …, k - 1}` attains it. In the
inverse theorem, equality forces `|(h - r) A| = (h - r)(k - 1) + 1`, and Vosper's theorem for
iterated sumsets (`vosper_nsmul`) applies because `h - r ≥ 2`.

## Main declarations

* `MetaMathlibExt.atLeastDistinctSumset_card_ge_zmod`: Theorem 9, equation (6), with sharpness.
* `MetaMathlibExt.atLeastDistinctSumset_inverse_zmod`: Theorem 11.
-/

open Finset
open scoped Pointwise

public section

namespace MetaMathlibExt

/-- Iterated Cauchy–Davenport in the form `min p (n(k - 1) + 1) ≤ |nA|`, including `n = 0`. -/
private lemma min_le_card_nsmul_zmod {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hA : A.Nonempty) (n : ℕ) : min p (n * (#A - 1) + 1) ≤ #(n • A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := cauchy_davenport_nsmul hp A hA n hn
    rwa [show n * #A - n = n * (#A - 1) by rw [Nat.mul_sub_one]] at this

/-- Dias da Silva–Hamidoune in the form `min p (r(k - r) + 1) ≤ |r^A|`. -/
private lemma min_le_card_restrictedSumset_zmod {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hA : A.Nonempty) (r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ #A) :
    min p (r * (#A - r) + 1) ≤ #(restrictedSumset r A) := by
  have := dias_da_silva_hamidoune hp A hA r hr hrk
  rwa [show r * #A - r ^ 2 = r * (#A - r) by rw [Nat.mul_sub, pow_two]] at this

/-- The two bounds and Cauchy–Davenport combined: the core inequality of Theorem 9, with the
cardinalities of `(h - r) A` and `r^A` kept visible for the inverse theorem. -/
private lemma bhanja_core {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (hA : A.Nonempty)
    (r h : ℕ) (hr : 1 ≤ r) (hrk : r ≤ #A) (hrh : r ≤ h) :
    min p (#((h - r) • A) + #(restrictedSumset r A) - 1) ≤ #(atLeastDistinctSumset h r A) ∧
    min p ((h - r) * (#A - 1) + 1) ≤ #((h - r) • A) ∧
    min p (r * (#A - r) + 1) ≤ #(restrictedSumset r A) := by
  rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A hA r h hr hrk hrh]
  have hY := min_le_card_restrictedSumset_zmod hp A hA r hr hrk
  have hYne : (restrictedSumset r A).Nonempty := by
    rw [← card_pos]; have := hp.one_lt; omega
  exact ⟨ZMod.cauchy_davenport hp hA.nsmul hYne, min_le_card_nsmul_zmod hp A hA _, hY⟩

/-- Sums of `r`-element subsets of `{0, …, k - 1}`: `r(r - 1) ≤ 2 ∑ B` and
`2 ∑ B + r(r - 1) ≤ 2 r (k - 1)`. -/
private lemma sum_subset_range_bounds :
    ∀ (k : ℕ) (B : Finset ℕ), B ⊆ range k →
      ((#B : ℤ) * (#B - 1) ≤ 2 * ∑ b ∈ B, (b : ℤ)) ∧
      (2 * ∑ b ∈ B, (b : ℤ) + (#B : ℤ) * (#B - 1) ≤ 2 * (#B : ℤ) * ((k : ℤ) - 1))
  | 0, B, hB => by
    rw [range_zero, subset_empty] at hB
    subst hB; simp
  | k + 1, B, hB => by
    by_cases hk : k ∈ B
    · set B' := B.erase k
      have hB' : B' ⊆ range k := by
        intro x hx
        have hxk := ne_of_mem_erase hx
        have := mem_range.1 (hB (mem_of_mem_erase hx))
        exact mem_range.2 (by omega)
      obtain ⟨ih1, ih2⟩ := sum_subset_range_bounds k B' hB'
      have hc : #B' + 1 = #B := card_erase_add_one hk
      have hck : #B' ≤ k := by simpa using card_le_card hB'
      have hs : ∑ b ∈ B, (b : ℤ) = k + ∑ b ∈ B', (b : ℤ) := (add_sum_erase B _ hk).symm
      rw [hs, ← hc]
      push_cast
      have hck' : (#B' : ℤ) ≤ k := by exact_mod_cast hck
      generalize ∑ b ∈ B', (b : ℤ) = S at ih1 ih2 ⊢
      generalize (#B' : ℤ) = c at ih1 ih2 hck' ⊢
      constructor <;> nlinarith
    · have hB' : B ⊆ range k := by
        intro x hx
        have := mem_range.1 (hB hx)
        exact mem_range.2 (by have : x ≠ k := fun h => hk (h ▸ hx); omega)
      obtain ⟨ih1, ih2⟩ := sum_subset_range_bounds k B hB'
      refine ⟨ih1, ?_⟩
      push_cast
      have : (0 : ℤ) ≤ #B := by positivity
      nlinarith

/-- `n` copies of the interval `{0, …, k - 1}` in `ℤ/pℤ` sum into `{0, …, n(k - 1)}`. -/
private lemma nsmul_image_range_subset {p k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, n • ((range k).image (fun i : ℕ => (i : ZMod p))) ⊆
      (range (n * (k - 1) + 1)).image (fun i : ℕ => (i : ZMod p))
  | 0 => by
    intro x hx
    rw [zero_nsmul, mem_zero] at hx
    exact mem_image.2 ⟨0, by simp, by simp [hx]⟩
  | n + 1 => by
    intro x hx
    rw [succ_nsmul, mem_add] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (nsmul_image_range_subset hk n hy)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
    refine mem_image.2 ⟨i + j, ?_, by push_cast; rfl⟩
    have := mem_range.1 hi
    have := mem_range.1 hj
    rw [mem_range, Nat.add_mul, one_mul]
    omega

/-- **Sharp lower bound for sums with at least $r$ distinct terms modulo a prime.** Let $p$ be a
prime, and for natural numbers $h, r$ and a finite set $A \subseteq \mathbb{Z}/p\mathbb{Z}$ write
$h^{(\ge r)}A$ for the set of sums of $h$ elements of $A$, repetitions allowed, in which at least
$r$ distinct elements occur. If $A$ is nonempty with $|A| = k$, $1 \le r \le k$ and $r \le h$,
then $|h^{(\ge r)}A| \ge \min\{p,\ h(k - 1) - r(r - 1) + 1\}$. The bound is sharp: for all
natural numbers $k, r, h$ with $1 \le r \le k \le p$, $r \le h$ and
$h(k - 1) - r(r - 1) + 1 \le p$ there is a set $A \subseteq \mathbb{Z}/p\mathbb{Z}$ with
$|A| = k$ and $|h^{(\ge r)}A| = h(k - 1) - r(r - 1) + 1$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 9, equation (6) (`integers-2025-A12-thm-9`). -/
theorem atLeastDistinctSumset_card_ge_zmod {p : ℕ} (hp : p.Prime) :
    (∀ (A : Finset (ZMod p)), A.Nonempty → ∀ r h : ℕ, 1 ≤ r → r ≤ A.card → r ≤ h →
      min p (h * (A.card - 1) - r * (r - 1) + 1) ≤ (atLeastDistinctSumset h r A).card) ∧
    ∀ k r h : ℕ, 1 ≤ r → r ≤ k → k ≤ p → r ≤ h → h * (k - 1) - r * (r - 1) + 1 ≤ p →
      ∃ A : Finset (ZMod p), A.card = k ∧
        (atLeastDistinctSumset h r A).card = h * (k - 1) - r * (r - 1) + 1 := by
  have lower : ∀ (A : Finset (ZMod p)), A.Nonempty → ∀ r h : ℕ, 1 ≤ r → r ≤ A.card → r ≤ h →
      min p (h * (A.card - 1) - r * (r - 1) + 1) ≤ (atLeastDistinctSumset h r A).card := by
    intro A hA r h hr hrk hrh
    obtain ⟨h1, h2, h3⟩ := bhanja_core hp A hA r h hr hrk hrh
    rw [bhanja_arith hr hrk hrh]
    generalize (h - r) * (#A - 1) = P at h2 ⊢
    generalize r * (#A - r) = Q at h3 ⊢
    have := hp.one_lt
    omega
  refine ⟨lower, ?_⟩
  intro k r h hr hrk hkp hrh hL
  have hk1 : 1 ≤ k := le_trans hr hrk
  set A := (range k).image (fun i : ℕ => (i : ZMod p)) with hAdef
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (range k : Set ℕ) := by
    intro i hi j hj hij
    have hi' := mem_range.1 hi
    have hj' := mem_range.1 hj
    have := (ZMod.natCast_eq_natCast_iff' i j p).1 hij
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hAcard : #A = k := by rw [card_image_of_injOn hinj, card_range]
  have hAne : A.Nonempty := by rw [← card_pos, hAcard]; omega
  refine ⟨A, hAcard, le_antisymm ?_ ?_⟩
  · -- Upper bound: every sum lies in the image of an interval of length `L`.
    set lo := r * (r - 1) / 2 with hlo
    have h2lo : 2 * lo = r * (r - 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self r)
    have harith := bhanja_arith hr hrk hrh
    set hi := lo + (h * (k - 1) - r * (r - 1)) with hhi
    have hsub : atLeastDistinctSumset h r A ⊆
        (Icc lo hi).image (fun i : ℕ => (i : ZMod p)) := by
      rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A hAne r h hr
        (by rw [hAcard]; exact hrk) hrh]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
      obtain ⟨i, hi', rfl⟩ := mem_image.1 (nsmul_image_range_subset hk1 (h - r) hy)
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hz
      rw [mem_powersetCard] at hB
      obtain ⟨B', hB'k, rfl⟩ := subset_image_iff.1 hB.1
      have hinjB : Set.InjOn (fun i : ℕ => (i : ZMod p)) (B' : Set ℕ) :=
        hinj.mono (coe_subset.2 hB'k)
      have hcB : #B' = r := by rw [← hB.2, card_image_of_injOn hinjB]
      obtain ⟨b1, b2⟩ := sum_subset_range_bounds k B' hB'k
      rw [hcB] at b1 b2
      refine mem_image.2 ⟨i + ∑ b ∈ B', b, ?_, ?_⟩
      · have hi'' := mem_range.1 hi'
        rw [mem_Icc]
        have e1 : ((∑ b ∈ B', b : ℕ) : ℤ) = ∑ b ∈ B', (b : ℤ) := by push_cast; rfl
        generalize ∑ b ∈ B', b = S at e1 ⊢
        rw [← e1] at b1 b2
        have hrk1 : r - 1 ≤ k - 1 := by omega
        have hprod : r * (r - 1) ≤ r * (k - 1) := Nat.mul_le_mul_left r hrk1
        have hsplit : h * (k - 1) = (h - r) * (k - 1) + r * (k - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hrh]
        have b2' : 2 * (S : ℤ) + ((r * (r - 1) : ℕ) : ℤ) ≤ 2 * ((r * (k - 1) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (show 1 ≤ r from hr), Nat.cast_sub (show 1 ≤ k from hk1)]
          linarith
        have b1' : ((r * (r - 1) : ℕ) : ℤ) ≤ 2 * (S : ℤ) := by
          push_cast [Nat.cast_sub (show 1 ≤ r from hr)]
          linarith
        have b1n : r * (r - 1) ≤ 2 * S := by exact_mod_cast b1'
        have b2n : 2 * S + r * (r - 1) ≤ 2 * (r * (k - 1)) := by exact_mod_cast b2'
        generalize r * (r - 1) = R at *
        generalize (h - r) * (k - 1) = P at *
        generalize r * (k - 1) = Q at *
        generalize h * (k - 1) = H at *
        omega
      · rw [sum_image hinjB]
        push_cast
        rfl
    calc #(atLeastDistinctSumset h r A) ≤ #((Icc lo hi).image (fun i : ℕ => (i : ZMod p))) :=
          card_le_card hsub
      _ ≤ #(Icc lo hi) := card_image_le
      _ = h * (k - 1) - r * (r - 1) + 1 := by rw [Nat.card_Icc]; omega
  · have := lower A hAne r h hr (by rw [hAcard]; exact hrk) hrh
    rw [hAcard, min_eq_right hL] at this
    exact this

/-- **Inverse theorem for sums with at least $r$ distinct terms modulo a prime.** Let $p$ be a
prime, let $A \subseteq \mathbb{Z}/p\mathbb{Z}$ be a set with $|A| = k \ge 2$, and let $r, h$ be
natural numbers with $1 \le r \le k$ and $h \ge r + 2$. Write $h^{(\ge r)}A$ for the set of sums
of $h$ elements of $A$, repetitions allowed, in which at least $r$ distinct elements occur. If
$|h^{(\ge r)}A| = h(k - 1) - r(r - 1) + 1$ and $h(k - 1) - r(r - 1) + 1 \le p - 2$, then $A$ is
an arithmetic progression of length $k$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 11 (`integers-2025-A12-thm-11`). -/
theorem atLeastDistinctSumset_inverse_zmod {p : ℕ} (hp : p.Prime)
    (A : Finset (ZMod p)) (hk : 2 ≤ A.card) (r h : ℕ) (hr : 1 ≤ r) (hrk : r ≤ A.card)
    (hh : r + 2 ≤ h)
    (hcard : (atLeastDistinctSumset h r A).card = h * (A.card - 1) - r * (r - 1) + 1)
    (hsmall : h * (A.card - 1) - r * (r - 1) + 1 ≤ p - 2) :
    (A : Set (ZMod p)).IsAPOfLength A.card := by
  have hA : A.Nonempty := by rw [← card_pos]; omega
  obtain ⟨h1, h2, h3⟩ := bhanja_core hp A hA r h hr hrk (by omega)
  rw [bhanja_arith hr hrk (by omega)] at hcard hsmall
  have hX : #((h - r) • A) = (h - r) * (#A - 1) + 1 := by
    generalize (h - r) * (#A - 1) = P at h2 hcard hsmall ⊢
    generalize r * (#A - r) = Q at h3 hcard hsmall
    omega
  refine vosper_nsmul hp A hk (h - r) (by omega) ?_ ?_
  · rw [hX, Nat.mul_sub_one]
  · rw [← Nat.mul_sub_one]
    generalize (h - r) * (#A - 1) = P at hsmall ⊢
    omega

end MetaMathlibExt
