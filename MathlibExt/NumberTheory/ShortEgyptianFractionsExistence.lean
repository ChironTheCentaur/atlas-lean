/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Parts of the statement formulations are adapted from OpenAI's `openai/math`
repository (https://github.com/openai/math), revision
`3344da59991ed94f9ba711217b29c1d760badfa6`:

* `lean/ComparatorChallenges/EgyptianFractions.lean`: prescribed denominator
  occurrence and the pointwise denominator bound.
* `lean/ComparatorChallenges/ShortEgyptianFractions.lean`: existence of an
  expansion of a proper positive rational.

The source's `lean/LICENSE` is the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). The cited Lean files do not name
individual authors or carry a copyright notice. No source proofs are included.
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.NumberTheory.ShortEgyptianFractions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Egyptian fraction expansions

Proves the two remaining existence theorems for Egyptian fraction expansions:
* `EgyptianFraction.exists_expansion_one_with_denominator`: every integer `m ≥ 2` occurs in a
  strictly increasing Egyptian expansion of `1` (via telescoping pronic sums `1 / (i * (i + 1))`).
* `EgyptianFraction.exists_expansion_of_proper_rational`: every proper positive rational `a / b`
  (`1 ≤ a < b`) has a strictly increasing Egyptian expansion with denominators `≥ 2` (via the
  Fibonacci–Sylvester greedy algorithm).
-/

@[expose] public section

open scoped BigOperators

namespace EgyptianFraction

private lemma sum_pronic (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 : ℚ) / ((i * (i + 1) : ℕ) : ℚ) = 1 - 1 / ((N + 1 : ℕ) : ℚ) := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hn2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma pronic_strictMono : StrictMono (fun i : ℕ => i * (i + 1)) := by
  intro a b h
  nlinarith

private lemma expansion_one_of_finset {m : ℕ} (S : Finset ℕ) (h1 : ∀ x ∈ S, 1 ≤ x)
    (hsum : ∑ x ∈ S, (1 : ℚ) / x = 1) (hmS : m ∈ S) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ, (∀ i, 1 ≤ n i) ∧ StrictMono n ∧
      (∑ i : Fin k, (1 : ℚ) / n i) = 1 ∧ ∃ i, n i = m := by
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  refine ⟨S.card, e, fun i => h1 (e i) (Finset.orderEmbOfFin_mem S rfl i), e.strictMono, ?_, ?_⟩
  · trans (∑ x ∈ S, (1 : ℚ) / x)
    · refine Finset.sum_bij (fun (i : Fin S.card) _ => e i)
        (fun i _ => Finset.orderEmbOfFin_mem S rfl i)
        (fun _ _ _ _ h => e.injective h)
        (fun x hx => ?_)
        (fun _ _ => rfl)
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin S rfl]
        exact hx
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, hi⟩
    · exact hsum
  · have hmem : m ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact hmS
    exact hmem

/-- **Occurrence of a prescribed denominator in an Egyptian expansion of one.**
For every integer $m\ge2$, some finite strictly increasing tuple of positive integer
denominators has reciprocal sum $1$ and contains $m$.

Source: [*Short Egyptian fractions*, occurrence of an exact denominator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L85-L88). -/
public theorem exists_expansion_one_with_denominator (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ, (∀ i, 1 ≤ n i) ∧ StrictMono n ∧
      (∑ i : Fin k, (1 : ℚ) / n i) = 1 ∧ ∃ i, n i = m := by
  by_cases hpr : ∃ j, 1 ≤ j ∧ j ≤ m ∧ m = j * (j + 1)
  · obtain ⟨j, hj1, hjm, hmj⟩ := hpr
    let T : Finset ℕ := (Finset.Icc 1 m).image (fun i => i * (i + 1))
    let S : Finset ℕ := insert (m + 1) T
    have hnot : m + 1 ∉ T := by
      simp only [T, Finset.mem_image, Finset.mem_Icc]
      rintro ⟨i, _, hi⟩
      rcases le_or_gt i j with hij | hij
      · have : i * (i + 1) ≤ j * (j + 1) := by nlinarith
        omega
      · have : (j + 1) * (j + 2) ≤ i * (i + 1) := by nlinarith
        nlinarith
    have h1 : ∀ x ∈ S, 1 ≤ x := by
      intro x hx
      simp only [S, T, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hx
      rcases hx with rfl | ⟨i, ⟨hi1, _⟩, rfl⟩
      · omega
      · nlinarith
    have hsum : ∑ x ∈ S, (1 : ℚ) / x = 1 := by
      rw [Finset.sum_insert hnot]
      dsimp only [T]
      rw [Finset.sum_image (fun a _ b _ h => pronic_strictMono.injective h), sum_pronic m]
      push_cast
      ring
    have hmS : m ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩, hmj.symm⟩)
    exact expansion_one_of_finset S h1 hsum hmS
  · let T : Finset ℕ := (Finset.Icc 1 (m - 1)).image (fun i => i * (i + 1))
    let S : Finset ℕ := insert m T
    have hnot : m ∉ T := by
      simp only [T, Finset.mem_image, Finset.mem_Icc]
      rintro ⟨i, ⟨hi1, him⟩, hi⟩
      exact hpr ⟨i, hi1, by omega, hi.symm⟩
    have h1 : ∀ x ∈ S, 1 ≤ x := by
      intro x hx
      simp only [S, T, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hx
      rcases hx with rfl | ⟨i, ⟨hi1, _⟩, rfl⟩
      · omega
      · nlinarith
    have hsum : ∑ x ∈ S, (1 : ℚ) / x = 1 := by
      rw [Finset.sum_insert hnot]
      dsimp only [T]
      rw [Finset.sum_image (fun a _ b _ h => pronic_strictMono.injective h), sum_pronic (m - 1),
        show m - 1 + 1 = m by omega]
      ring
    exact expansion_one_of_finset S h1 hsum (Finset.mem_insert_self m T)

private lemma list_sum_nonneg {l : List ℚ} (hnn : ∀ x ∈ l, (0 : ℚ) ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    have hx : 0 ≤ x := hnn x (List.mem_cons_self ..)
    have hxs : 0 ≤ xs.sum := ih fun y hy => hnn y (List.mem_cons_of_mem x hy)
    linarith

private lemma single_le_list_sum {l : List ℚ} (hnn : ∀ x ∈ l, (0 : ℚ) ≤ x) {a : ℚ}
    (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.sum_cons]
    have hx : 0 ≤ x := hnn x (List.mem_cons_self ..)
    have hxs_nn : ∀ y ∈ xs, (0 : ℚ) ≤ y := fun y hy => hnn y (List.mem_cons_of_mem x hy)
    have hxs_sum : 0 ≤ xs.sum := list_sum_nonneg hxs_nn
    rcases List.mem_cons.mp ha with rfl | hmem
    · linarith
    · linarith [ih hxs_nn hmem]

private lemma map_recip_eq (l : List ℕ) :
    (l.map fun n => (1 : ℚ) / n) = l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (1 : ℚ) / (x : ℚ) :: (xs.map fun n => (1 : ℚ) / n) =
      (1 : ℚ) / (x : ℚ) :: xs.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))
    rw [ih]

/-- **Every proper positive rational has an Egyptian expansion.** For natural $1\le a<b$,
there is a finite strictly increasing list of denominators, each at least $2$, with sum of
reciprocals equal to $a/b$ in $\mathbb Q$. The input need not be in lowest terms.

Source: [*Short Egyptian fractions*, existence conjunct](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ShortEgyptianFractions.lean#L7-L24). -/
public theorem exists_expansion_of_proper_rational (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∃ ns : List ℕ, ns.Pairwise (· < ·) ∧ (∀ n ∈ ns, 2 ≤ n) ∧
      (ns.map fun n => (1 : ℚ) / n).sum = (a : ℚ) / b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    let q : ℕ := (b + a - 1) / a
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hmod_lt : (b + a - 1) % a < a := Nat.mod_lt _ ha_pos
    have hdiv_eq : a * q + (b + a - 1) % a = b + a - 1 := Nat.div_add_mod (b + a - 1) a
    have hbq : b ≤ a * q := by omega
    have haq_lt : a * q < b + a := by omega
    have hq2 : 2 ≤ q := by nlinarith
    have hq_pos : 0 < q := by omega
    by_cases heq : a * q = b
    · refine ⟨[q], by simp, by simp [hq2], ?_⟩
      rw [map_recip_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      rw [div_eq_div_iff hq0 hb0, one_mul]
      exact_mod_cast heq.symm
    · let a' : ℕ := a * q - b
      let b' : ℕ := b * q
      have ha'_pos : 1 ≤ a' := by omega
      have ha'_lt : a' < a := by omega
      have ha'_lt_b' : a' < b' := by dsimp only [a', b']; nlinarith
      obtain ⟨ns', hpw', hge2', hsum'⟩ := ih a' ha'_lt b' ha'_pos ha'_lt_b'
      rw [map_recip_eq] at hsum'
      refine ⟨q :: ns', List.pairwise_cons.mpr ⟨fun n hn => ?_, hpw'⟩, ?_, ?_⟩
      · have hnn : ∀ x ∈ ns'.map (fun k : ℕ => (1 : ℚ) / (k : ℚ)), (0 : ℚ) ≤ x := by
          intro x hx
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
          exact div_nonneg zero_le_one (Nat.cast_nonneg k)
        have hle : (1 : ℚ) / (n : ℚ) ≤ (a' : ℚ) / (b' : ℚ) := by
          rw [← hsum']
          exact single_le_list_sum hnn (List.mem_map.mpr ⟨n, hn, rfl⟩)
        have hlt_q : (a' : ℚ) / (b' : ℚ) < 1 / (q : ℚ) := by
          have hb'0 : (0 : ℚ) < (b' : ℚ) := by
            exact_mod_cast Nat.mul_pos hb_pos hq_pos
          have hq0 : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
          rw [div_lt_div_iff₀ hb'0 hq0, one_mul]
          have hnat : a' * q < b' := by dsimp only [b']; nlinarith
          exact_mod_cast hnat
        have hinv : (1 : ℚ) / (n : ℚ) < 1 / (q : ℚ) := lt_of_le_of_lt hle hlt_q
        have hn0 : (0 : ℚ) < (n : ℚ) := by
          have := hge2' n hn
          exact Nat.cast_pos.mpr (by omega)
        have hq0 : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
        rw [div_lt_div_iff₀ hn0 hq0, one_mul, one_mul] at hinv
        exact_mod_cast hinv
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact hq2
        · exact hge2' n hmem
      · rw [map_recip_eq]
        simp only [List.map_cons, List.sum_cons, hsum']
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
        have ha'_cast : (a' : ℚ) = (a : ℚ) * (q : ℚ) - (b : ℚ) := by
          dsimp only [a']
          rw [Nat.cast_sub hbq, Nat.cast_mul]
        have hb'_cast : (b' : ℚ) = (b : ℚ) * (q : ℚ) := by
          dsimp only [b']
          rw [Nat.cast_mul]
        rw [ha'_cast, hb'_cast]
        field_simp
        ring

end EgyptianFraction
