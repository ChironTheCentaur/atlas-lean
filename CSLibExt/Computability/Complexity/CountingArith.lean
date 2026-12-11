/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingInit

/-!
# The arithmetic of the enumerate-and-count machine

* `bval`: the number a word of bits stands for, least significant bit first.
* `cnt m k`: the counter after `k` increments from `m` symbols `false`; it stands for `k mod 2 ^ m`,
  and `k ↦ cnt m k` enumerates the words of length `m` as `k` runs below `2 ^ m`
  (`card_filter_cnt`).
* `accInit`: the tally after `c ≤ 2 ^ m` increments has last bit `true` exactly when
  `2 c > 2 ^ m` (`getLast_acc`).
-/

@[expose] public section

namespace Cslib.Complexity.Counting

/-- The number a word of bits stands for, least significant bit first. -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bval l

theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons b l ih => cases b <;> simp [bval, pow_succ] <;> omega

theorem bval_append_single (l : List Bool) (b : Bool) :
    bval (l ++ [b]) = bval l + 2 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [bval]
  | cons c l ih => simp [bval, ih, pow_succ]; ring

theorem bval_replicate_true (k : ℕ) : bval (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bval, ih, pow_succ]
    have := Nat.one_le_two_pow (n := k)
    simp; omega

theorem bval_replicate_false (k : ℕ) : bval (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, bval, ih]; rfl

theorem bval_injective {l l' : List Bool} (hl : l.length = l'.length) (h : bval l = bval l') :
    l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons b l ih => cases l' with
    | nil => simp at hl
    | cons b' l' =>
      simp only [bval] at h
      have hb : b = b' := by cases b <;> cases b' <;> first | rfl | (simp at h; omega)
      subst hb
      rw [ih (by simpa using hl) (by omega)]

theorem bval_incrList (l : List Bool) :
    bval (incrList l).1 = (bval l + 1) % 2 ^ l.length ∧
      ((incrList l).2 = true ↔ bval l + 1 = 2 ^ l.length) := by
  induction l with
  | nil => simp [incrList, bval]
  | cons b l ih =>
    have hlt := bval_lt l
    cases b
    · simp only [incrList, bval, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ]
      refine ⟨?_, by simp; omega⟩
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [incrList, bval, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ, ih.2]
      refine ⟨?_, by omega⟩
      rw [ih.1]
      rcases Nat.lt_or_ge (bval l + 1) (2 ^ l.length) with h | h
      · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
      · have he : bval l + 1 = 2 ^ l.length := by omega
        rw [he, Nat.mod_self, show 1 + 2 * bval l + 1 = 2 ^ l.length * 2 by omega, Nat.mod_self]

/-- One increment. -/
def incr (l : List Bool) : List Bool := (incrList l).1

/-- The counter after `k` increments from `m` symbols `false`. -/
def cnt (m k : ℕ) : List Bool := incr^[k] (List.replicate m false)

@[simp] theorem length_cnt (m k : ℕ) : (cnt m k).length = m := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => rw [cnt, Function.iterate_succ_apply', ← cnt, incr, length_incrList, ih]

theorem cnt_succ (m k : ℕ) : cnt m (k + 1) = incr (cnt m k) := by
  rw [cnt, Function.iterate_succ_apply']; rfl

theorem bval_cnt (m k : ℕ) : bval (cnt m k) = k % 2 ^ m := by
  induction k with
  | zero => simp [cnt, bval_replicate_false]
  | succ k ih =>
    rw [cnt_succ, incr, (bval_incrList _).1, ih, length_cnt, Nat.mod_add_mod]

theorem overflow_cnt (m k : ℕ) (hk : k < 2 ^ m) :
    (incrList (cnt m k)).2 = true ↔ k + 1 = 2 ^ m := by
  rw [(bval_incrList _).2, bval_cnt, length_cnt, Nat.mod_eq_of_lt hk]

theorem cnt_injective (m : ℕ) {j k : ℕ} (hj : j < 2 ^ m) (hk : k < 2 ^ m) (h : cnt m j = cnt m k) :
    j = k := by
  have := congrArg bval h
  rwa [bval_cnt, bval_cnt, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this

theorem exists_cnt (m : ℕ) (l : List Bool) (hl : l.length = m) :
    ∃ k < 2 ^ m, cnt m k = l := by
  refine ⟨bval l, hl ▸ bval_lt l, bval_injective (by simp [hl]) ?_⟩
  rw [bval_cnt, Nat.mod_eq_of_lt (hl ▸ bval_lt l)]

/-- **The counter enumerates the words.** For every predicate `f` on words, the number of
`k < 2 ^ m` with `f (cnt m k)` is the number of words `r : Fin m → Bool` with `f (List.ofFn r)`. -/
theorem card_filter_cnt (m : ℕ) (f : List Bool → Bool) :
    ((Finset.range (2 ^ m)).filter (fun k => f (cnt m k) = true)).card =
      Set.ncard {r : Fin m → Bool | f (List.ofFn r) = true} := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun k _ => fun t : Fin m => (cnt m k)[t]'(by simp)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk ⊢
    convert hk.2
    exact List.ext_getElem (by simp) (fun i _ _ => by simp)
  · intro j k hj hk h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj hk
    refine cnt_injective m hj.1 hk.1 (List.ext_getElem (by simp) fun i hi _ => ?_)
    have := congrFun h ⟨i, by simpa using hi⟩
    simpa using this
  · intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    obtain ⟨k, hk, hkr⟩ := exists_cnt m (List.ofFn r) (by simp)
    refine ⟨k, by simp [hk, hkr, hr], ?_⟩
    funext t
    simp [hkr]

/-! ### The tally -/

theorem accInit_succ (k : ℕ) :
    accInit (k + 1) = List.replicate k true ++ [false, false] := by
  rw [accInit, Nat.add_sub_cancel, List.replicate_succ', List.append_assoc,
    List.set_append_right _ _ (by simp)]
  simp

@[simp] theorem length_accInit (m : ℕ) : (accInit m).length = m + 1 := by simp [accInit]

theorem bval_accInit (m : ℕ) : bval (accInit m) = 2 ^ m / 2 - 1 := by
  rcases m with _ | k
  · rfl
  · rw [accInit_succ, show [false, false] = [false] ++ [false] from rfl, ← List.append_assoc,
      bval_append_single, bval_append_single, bval_replicate_true, pow_succ,
      Nat.mul_div_cancel _ (by norm_num)]
    simp

theorem bval_incr_of_lt (l : List Bool) (h : bval l + 1 < 2 ^ l.length) :
    bval (incr l) = bval l + 1 := by
  rw [incr, (bval_incrList l).1, Nat.mod_eq_of_lt h]

theorem bval_iterate_incr (l : List Bool) (c : ℕ) (h : bval l + c < 2 ^ l.length) :
    bval (incr^[c] l) = bval l + c ∧ (incr^[c] l).length = l.length := by
  induction c with
  | zero => simp
  | succ c ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', bval_incr_of_lt _ (by rw [h1, h2]; omega), h1, incr,
      length_incrList, h2]
    exact ⟨by omega, rfl⟩

theorem getLast_eq_true_iff (l : List Bool) (m : ℕ) (hl : l.length = m + 1) :
    l.getLast? = some (decide (2 ^ m ≤ bval l)) := by
  obtain ⟨l', b, rfl⟩ : ∃ l' b, l = l' ++ [b] := by
    refine ⟨l.dropLast, l.getLast (by intro h; simp [h] at hl), ?_⟩
    exact (List.dropLast_append_getLast _).symm
  have hl' : l'.length = m := by simpa using hl
  rw [List.getLast?_append, bval_append_single, hl']
  have := bval_lt l'
  rw [hl'] at this
  cases b <;> simp <;> omega

/-- **The verdict bit.** After `c ≤ 2 ^ m` increments of `accInit m`, the last bit of the tally
is `true` exactly when `2 c > 2 ^ m`. -/
theorem getLast_acc (m c : ℕ) (hc : c ≤ 2 ^ m) :
    (incr^[c] (accInit m)).length = m + 1 ∧
      (incr^[c] (accInit m)).getLast? = some (decide (2 ^ m < 2 * c)) := by
  have hb : bval (accInit m) + c < 2 ^ (accInit m).length := by
    rw [bval_accInit, length_accInit, pow_succ]
    have := Nat.div_mul_le_self (2 ^ m) 2
    have := Nat.one_le_two_pow (n := m)
    omega
  obtain ⟨h1, h2⟩ := bval_iterate_incr _ c hb
  rw [length_accInit] at h2
  refine ⟨h2, ?_⟩
  rw [getLast_eq_true_iff _ m h2, h1, bval_accInit]
  rw [Option.some_inj, decide_eq_decide]
  rcases m with _ | k
  · norm_num at hc ⊢; omega
  · rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have := Nat.one_le_two_pow (n := k)
    omega

end Cslib.Complexity.Counting
