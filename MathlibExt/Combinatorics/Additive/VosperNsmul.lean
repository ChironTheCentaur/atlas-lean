/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Combinatorics.AP.Basic
import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTerms
import MathlibExt.Combinatorics.Additive.VosperTheorem

/-!
# Vosper's theorem for iterated sumsets

If the `h`-fold sumset of a set `A ⊆ ℤ/pℤ` with `|A| ≥ 2` has the least size allowed by the
Cauchy–Davenport theorem, `|hA| = h|A| - h + 1 ≤ p - 2`, then `A` is an arithmetic progression.

The proof writes `hA = (h - 1)A + A`. The Cauchy–Davenport bound for iterated sumsets gives
`|(h - 1)A| ≥ (h - 1)|A| - h + 2`, and the Cauchy–Davenport theorem for the pair gives
`|hA| ≥ |(h - 1)A| + |A| - 1`; together with `|hA| = h|A| - h + 1` they force
`|hA| = |(h - 1)A| + |A| - 1`, with `|(h - 1)A| ≥ 2`. Vosper's theorem for two sets
(`vosper_eq_iff`) then makes `A` an arithmetic progression.
-/

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise

/-- **Vosper's theorem for iterated sumsets.** Let $p$ be a prime, let $A$ be a subset of the
cyclic group $\mathbb{Z}/p\mathbb{Z}$ with $k = |A| \ge 2$ elements, let $h \ge 2$ be an integer,
and let $hA = \{a_1 + \dots + a_h : a_1, \dots, a_h \in A\}$ be the $h$-fold sumset of $A$. If
$|hA| = hk - h + 1$ and $hk - h + 1 \le p - 2$, then $A$ is an arithmetic progression of
length $k$ in $\mathbb{Z}/p\mathbb{Z}$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 3 (Vosper's theorem) (`integers-2025-A12-thm-3`). -/
theorem vosper_nsmul {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hk : 2 ≤ A.card) (h : ℕ) (hh : 2 ≤ h) (hcard : (h • A).card = h * A.card - h + 1)
    (hsmall : h * A.card - h + 1 ≤ p - 2) :
    (A : Set (ZMod p)).IsAPOfLength A.card := by
  have : Fact p.Prime := ⟨hp⟩
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  have hB : (j • A).Nonempty := hA.nsmul
  have hsum : (j + 1) • A = j • A + A := succ_nsmul A j
  -- Linear facts about the products `j * |A|` and `(j + 1) * |A|`.
  have hmul : (j + 1) * A.card = j * A.card + A.card := Nat.succ_mul j A.card
  have hjk : 2 * j ≤ j * A.card := by
    calc 2 * j = j * 2 := Nat.mul_comm 2 j
      _ ≤ j * A.card := Nat.mul_le_mul_left j hk
  -- Cauchy–Davenport for the `j`-fold sumset and for the pair `jA, A`.
  have hcdB := cauchy_davenport_nsmul hp A hA j hj
  have hcdBA := ZMod.cauchy_davenport hp hB hA
  rw [← hsum, hcard] at hcdBA
  rw [hsum] at hcard
  have hBA_lt : (j • A + A).card < p := by omega
  have hcrit : (j • A + A).card = (j • A).card + A.card - 1 := by omega
  have hB2 : 2 ≤ (j • A).card := by omega
  have hBA_ne : j • A + A ≠ Finset.univ := by
    intro hU
    rw [hU, Finset.card_univ, ZMod.card] at hBA_lt
    exact lt_irrefl p hBA_lt
  rcases (vosper_eq_iff (j • A) A hB hA hBA_ne).mp hcrit with
    hmin | ⟨hpred, -⟩ | ⟨d, b, a, -, hAap⟩
  · omega
  · omega
  · exact ⟨a, d, hAap⟩

end

end MetaMathlibExt
