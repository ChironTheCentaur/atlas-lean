/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.Lanes
public import MathlibExt.RingTheory.Polynomial.DeCasteljauFloor

/-!
# Packed de Casteljau halving with rounded-down lanes

`k` packed floor-average levels (`Nat.avgPacked`) applied to `Nat.ofLanes w l` give the packed
`k`-th row of the rounded-down de Casteljau triangle at `t = 1/2` (`avgPacked_iterate`,
`getD_avgList_iterate`). With lanes holding `value + β`, the value read from lane `j` after `k`
levels is a lower bound, scaled by `S`, of the real de Casteljau value of the true coefficients
(`lane_avgPacked_iterate_le`). The diagonal entries of the triangle are the coefficients of the
left half of a Bernstein expansion and the last entries those of the right half
(`bernsteinPolynomial.deCasteljau_left`, `deCasteljau_right`), so one packed halving of a whole
tensor of Bernstein coefficients is `n` packed levels, with every lane a sound lower bound.
-/

@[expose] public section

namespace bernsteinPolynomial

open Nat

/-- One floor-average level keeps every entry below a power of two. -/
theorem avgList_lt {B : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < B) (hB : 0 < B) :
    ∀ x ∈ avgList l, x < B := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [avgList, List.getElem_zipWith]
  have h1 := h _ (List.getElem_mem (l := l) (by simpa using hi))
  have h2 : ((l.tail ++ [0]) : List ℕ)[i]'(by simp at hi; simp; omega) < B := by
    rw [List.getElem_append]
    split
    · exact h _ (List.mem_of_mem_tail (List.getElem_mem _))
    · simpa using hB
  omega

/-- `k` packed levels are the packed `k`-th row of the rounded triangle. -/
theorem avgPacked_iterate {w : ℕ} (hw : 0 < w) (k : ℕ) :
    ∀ (l : List ℕ), (∀ x ∈ l, x < 2 ^ (w - 1)) →
      (avgPacked w l.length)^[k] (ofLanes w l) = ofLanes w ((avgList)^[k] l) := by
  induction k with
  | zero => intro l _; rfl
  | succ k ih =>
    intro l hl
    rw [Function.iterate_succ_apply, avgPacked_ofLanes hw l hl,
      show l.length = (avgList l).length by simp,
      ih (avgList l) (avgList_lt hl (Nat.two_pow_pos _)),
      ← Function.iterate_succ_apply]

/-- Entry `j` of the `k`-th floor-average row is the rounded de Casteljau value of depth `k`
starting at index `j`, inside the triangle (`j + k < length`). -/
theorem getD_avgList_iterate (l : List ℕ) :
    ∀ (k j : ℕ), j + k < l.length →
      ((((avgList)^[k] l).getD j 0 : ℕ) : ℤ) =
        deCasteljauFloor 1 1 (fun i => ((l.getD (i + j) 0 : ℕ) : ℤ)) k := by
  intro k
  induction k with
  | zero => intro j _; simp [deCasteljauFloor]
  | succ k ih =>
    intro j hj
    rw [Function.iterate_succ_apply', deCasteljauFloor_half_succ]
    have hlen : ((avgList)^[k] l).length = l.length := by
      clear ih hj; induction k with
      | zero => rfl
      | succ k ih' => rw [Function.iterate_succ_apply', length_avgList, ih']
    set m := (avgList)^[k] l
    have hj0 : j < m.length := by omega
    have hj1 : j + 1 < m.length := by omega
    have e0 := ih j (by omega)
    have e1 := ih (j + 1) (by omega)
    have ea : (avgList m).getD j 0 = (m.getD j 0 + m.getD (j + 1) 0) / 2 := by
      have hj0' : j < (avgList m).length := by simpa using hj0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
      simp only [avgList, List.getElem_zipWith]
      rw [List.getElem_append_left (by simp; omega), List.getElem_tail]
    rw [ea]
    push_cast
    rw [e0, e1]
    have hf : (fun i => ((l.getD (i + (j + 1)) 0 : ℕ) : ℤ)) =
        (fun i => ((l.getD (i + 1 + j) 0 : ℕ) : ℤ)) := by
      funext i; rw [show i + (j + 1) = i + 1 + j by omega]
    rw [hf]

/-- **Soundness of packed halving levels.** Lanes hold `value + β` with every lane below
`2 ^ (w - 1)`. If every stored value is at most `S` times the real coefficient `d i`, then after
`k` packed levels the value in lane `j` (`j + k < length`) is at most `S` times the real
de Casteljau value `deCasteljau (1/2) (d (· + j)) k`. -/
theorem lane_avgPacked_iterate_le {w : ℕ} (hw : 0 < w) {l : List ℕ}
    (hl : ∀ x ∈ l, x < 2 ^ (w - 1)) (β : ℤ) {S : ℝ} (hS : 0 ≤ S) {d : ℕ → ℝ}
    (hd : ∀ i < l.length, (((l.getD i 0 : ℕ) : ℤ) - β : ℤ) ≤ S * d i)
    (k j : ℕ) (hjk : j + k < l.length) :
    ((((((avgPacked w l.length)^[k] (ofLanes w l)) >>> (w * j)) % 2 ^ w : ℕ) : ℤ) - β : ℤ) ≤
      S * deCasteljau ((1 : ℝ) / 2) (fun i => d (i + j)) k := by
  have hfit : LanesFit w ((avgList)^[k] l) := by
    have : ∀ k, ∀ x ∈ (avgList)^[k] l, x < 2 ^ (w - 1) := by
      intro k
      induction k with
      | zero => exact hl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact avgList_lt ih (Nat.two_pow_pos _)
    intro x hx
    exact lt_of_lt_of_le (this k x hx) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le w 1))
  rw [avgPacked_iterate hw k l hl, ofLanes_shiftRight_mod _ hfit, getD_avgList_iterate l k j hjk]
  have key := deCasteljauFloor_add_const (p := 1) (q := 1) (by norm_num) (-β) k
    (fun i => ((l.getD (i + j) 0 : ℕ) : ℤ))
  simp only [← sub_eq_add_neg] at key
  rw [← key]
  have := deCasteljauFloor_le (p := 1) (q := 1) (by norm_num) hS k
    (c := fun i => ((l.getD (i + j) 0 : ℕ) : ℤ) - β) (d := fun i => d (i + j))
    (fun i hi => by exact_mod_cast hd (i + j) (by omega))
  simpa using this

end bernsteinPolynomial
