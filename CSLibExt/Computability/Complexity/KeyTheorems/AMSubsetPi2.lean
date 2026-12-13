/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.EncodingConverters
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.OfFn

/-!
# AM is contained in Pi_2 (Babai)

Every Arthur-Merlin language is in `Π₂^p`: by amplifying the acceptance gap via odd-length
majority voting (`k = 156 m + 13`, `s = 13 m + 1`), a dual shift-intersection argument on
`{0, 1}^{k m}` turns the probabilistic `∃`-after-randomness definition of `AM` into a
`∀`-`∃` quantifier alternation verified by an explicit polynomial-time `FinTM2`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.AMSubsetPi2

open Turing Function Polynomial
open Cslib.Complexity.Classes Cslib.Complexity.DenseSAT
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program

/-! ### Padding, XOR, delimited witnesses, and pure AM verifier specification -/

private def takePad : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, [] => false :: takePad n []
  | n + 1, b :: l => b :: takePad n l

private theorem length_takePad (n : ℕ) (l : List Bool) : (takePad n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      cases l <;> simp [takePad, ih]

private theorem takePad_add (a b : ℕ) (l : List Bool) :
    takePad (a + b) l = takePad a l ++ takePad b (l.drop a) := by
  induction a generalizing l with
  | zero => simp [takePad]
  | succ a ih =>
      cases l with
      | nil =>
          simp only [Nat.succ_add, takePad, List.cons_append, List.cons.injEq, true_and]
          rw [ih [], List.drop_nil, List.drop_nil]
      | cons c cs =>
          simp only [Nat.succ_add, takePad, List.cons_append, List.drop_succ_cons, List.cons.injEq,
            true_and]
          exact ih cs

private theorem takePad_append_of_length (l₁ l₂ : List Bool) :
    takePad l₁.length (l₁ ++ l₂) = l₁ := by
  induction l₁ with
  | nil => rfl
  | cons c cs ih => simp [takePad, ih]

private theorem takePad_eq_self {n : ℕ} {l : List Bool} (h : l.length = n) :
    takePad n l = l := by
  subst h
  simpa using takePad_append_of_length l []

private theorem takePad_drop_of_takePad_eq {a b N : ℕ} {l₁ l₂ : List Bool}
    (h : takePad N l₁ = takePad N l₂) (hle : a + b ≤ N) :
    takePad b (l₁.drop a) = takePad b (l₂.drop a) := by
  have h1 := congrArg (fun l => (l.drop a).take b) h
  have hsub : ∀ l : List Bool, ((takePad N l).drop a).take b = takePad b (l.drop a) := by
    intro l
    have hN : N = a + (b + (N - (a + b))) := by omega
    rw [hN, takePad_add, takePad_add, List.drop_left' (length_takePad a l),
      List.take_left' (length_takePad b (l.drop a))]
  rw [hsub l₁, hsub l₂] at h1
  exact h1

private def xorList : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: xorList as bs

private theorem length_xorList {a b : List Bool} (h : a.length = b.length) :
    (xorList a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [xorList]
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [xorList, ih h]

private theorem xorList_append {a₁ a₂ b₁ b₂ : List Bool} (h : a₁.length = b₁.length) :
    xorList (a₁ ++ a₂) (b₁ ++ b₂) = xorList a₁ b₁ ++ xorList a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
      cases b₁ with
      | nil => simp [xorList]
      | cons _ _ => simp at h
  | cons x xs ih =>
      cases b₁ with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [xorList, ih h]

private def delimBits (w : List Bool) : List Bool :=
  w.flatMap (fun b => [true, b]) ++ [false]

private theorem length_delimBits (w : List Bool) :
    (delimBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      simp only [delimBits, List.flatMap_cons, List.append_assoc, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega

private def readDelim : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: t => ([], t)
  | [true] => ([], [])
  | true :: b :: t =>
      let res := readDelim t
      (b :: res.1, res.2)

private theorem readDelim_delimBits_append (w rest : List Bool) :
    readDelim (delimBits w ++ rest) = (w, rest) := by
  induction w with
  | nil => simp [delimBits, readDelim]
  | cons b ws ih =>
      simp only [delimBits, List.flatMap_cons, List.cons_append, List.nil_append, readDelim]
      change (b :: (readDelim (delimBits ws ++ rest)).1,
        (readDelim (delimBits ws ++ rest)).2) = (b :: ws, rest)
      rw [ih]

private theorem length_readDelim_snd_le (l : List Bool) :
    (readDelim l).2.length ≤ l.length := by
  match l with
  | [] => simp [readDelim]
  | false :: t => simp [readDelim]
  | [true] => simp [readDelim]
  | true :: b :: t =>
      have ih := length_readDelim_snd_le t
      simp only [readDelim, List.length_cons]
      omega
termination_by l.length

private def amTrialTally (R : List Bool × List Bool × List Bool → Bool) (x : List Bool)
    (m b : ℕ) : ℕ → List Bool → List Bool → List Bool → ℕ → ℕ → Option (ℕ × ℕ × List Bool)
  | 0, _, _, ws, yes, no => some (yes, no, ws)
  | k + 1, w1, u, ws, yes, no =>
      let (w, ws') := readDelim ws
      if b < w.length then none
      else
        let r := xorList (takePad m w1) (takePad m u)
        if R (x, r, w) = true then
          amTrialTally R x m b k (w1.drop m) (u.drop m) ws' (yes + 1) no
        else
          amTrialTally R x m b k (w1.drop m) (u.drop m) ws' yes (no + 1)

private def amShiftEval (R : List Bool × List Bool × List Bool → Bool) (x : List Bool)
    (m b k : ℕ) : ℕ → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _ => true
  | s + 1, w1, u, ws =>
      match amTrialTally R x m b k w1 u ws 0 0 with
      | none => false
      | some (yes, no, ws') =>
          if no < yes then amShiftEval R x m b k s (w1.drop (k * m)) u ws'
          else false

private def amVerifier (p q : Polynomial ℕ)
    (R : List Bool × List Bool × List Bool → Bool) :
    List Bool × List (List Bool) → Bool
  | (x, [w1, w2]) =>
      let m := p.eval x.length
      let b := q.eval x.length
      let s := 13 * m + 1
      let k := 156 * m + 13
      amShiftEval R x m b k s w1.reverse (takePad (k * m) w2.reverse) (w2.reverse.drop (k * m))
  | _ => false

/-! ### Flattening between vectors and bitstrings -/

private def flatBlock {k m : ℕ} (v : Fin k → Fin m → Bool) : List Bool :=
  ((List.finRange k).map fun j => List.ofFn (v j)).flatten

private theorem length_flatBlock {k m : ℕ} (v : Fin k → Fin m → Bool) :
    (flatBlock v).length = k * m := by
  unfold flatBlock
  rw [List.length_flatten, List.map_map]
  have hconst : ((List.finRange k).map (List.length ∘ fun j => List.ofFn (v j))) =
      List.replicate k m := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

private def flatShifts {s k m : ℕ} (sh : Fin s → Fin k → Fin m → Bool) : List Bool :=
  ((List.finRange s).map fun i => flatBlock (sh i)).flatten

private theorem length_flatShifts {s k m : ℕ} (sh : Fin s → Fin k → Fin m → Bool) :
    (flatShifts sh).length = s * (k * m) := by
  unfold flatShifts
  rw [List.length_flatten, List.map_map]
  have hconst : ((List.finRange s).map (List.length ∘ fun i => flatBlock (sh i))) =
      List.replicate s (k * m) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [length_flatBlock]
  rw [hconst, List.sum_replicate, smul_eq_mul]

private def unflatBlock (k m : ℕ) (w : List Bool) : Fin k → Fin m → Bool :=
  fun j idx => (takePad m (w.drop (j.1 * m)))[idx.1]'(by rw [length_takePad]; exact idx.2)

private theorem list_ofFn_unflatBlock (k m : ℕ) (w : List Bool) (j : Fin k) :
    List.ofFn (unflatBlock k m w j) = takePad m (w.drop (j.1 * m)) := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_ofFn, length_takePad]
  · intro n hn _
    rw [List.getElem_ofFn]
    rfl

private def unflatShifts (s k m : ℕ) (w : List Bool) : Fin s → Fin k → Fin m → Bool :=
  fun i => unflatBlock k m (w.drop (i.1 * (k * m)))

private def xorVec {k m : ℕ} (u v : Fin k → Fin m → Bool) : Fin k → Fin m → Bool :=
  fun j idx => xor (u j idx) (v j idx)

private theorem flatBlock_cons {k m : ℕ} (v : Fin (k + 1) → Fin m → Bool) :
    flatBlock v = List.ofFn (v 0) ++ flatBlock (fun j : Fin k => v j.succ) := by
  simp [flatBlock, List.finRange_succ, List.map_map, Function.comp_def]

private theorem flatShifts_cons {s k m : ℕ} (sh : Fin (s + 1) → Fin k → Fin m → Bool) :
    flatShifts sh = flatBlock (sh 0) ++ flatShifts (fun i : Fin s => sh i.succ) := by
  simp [flatShifts, List.finRange_succ, List.map_map, Function.comp_def]

private theorem xorList_ofFn {m : ℕ} (a b : Fin m → Bool) :
    xorList (List.ofFn a) (List.ofFn b) = List.ofFn (fun idx : Fin m => xor (a idx) (b idx)) := by
  induction m with
  | zero => simp [xorList]
  | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, xorList, ih]

private theorem unflatBlock_flatBlock {k m : ℕ} (v : Fin k → Fin m → Bool) :
    unflatBlock k m (flatBlock v) = v := by
  induction k with
  | zero => funext j; exact Fin.elim0 j
  | succ k ih =>
      funext j idx
      rw [flatBlock_cons]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [unflatBlock, Fin.val_zero, Nat.zero_mul, List.drop_zero]
        have htp : takePad m (List.ofFn (v 0) ++ flatBlock (fun r : Fin k => v r.succ)) =
            List.ofFn (v 0) := by
          simpa [List.length_ofFn] using
            takePad_append_of_length (List.ofFn (v 0)) (flatBlock (fun r : Fin k => v r.succ))
        simp [htp]
      · simp only [unflatBlock, Fin.val_succ, Nat.succ_mul]
        have hdrop : (List.ofFn (v 0) ++
            flatBlock (fun r : Fin k => v r.succ)).drop (j'.1 * m + m) =
            (flatBlock (fun r : Fin k => v r.succ)).drop (j'.1 * m) := by
          rw [Nat.add_comm, ← List.drop_drop, List.drop_left' (List.length_ofFn (f := v 0))]
        have hih := congrFun (congrFun (ih (fun r : Fin k => v r.succ)) j') idx
        simpa only [unflatBlock, hdrop] using hih

private theorem unflatShifts_flatShifts {s k m : ℕ} (sh : Fin s → Fin k → Fin m → Bool) :
    unflatShifts s k m (flatShifts sh) = sh := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
      funext i
      rw [flatShifts_cons]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [unflatShifts, Fin.val_zero, Nat.zero_mul, List.drop_zero]
        funext j idx
        have hlen : (flatBlock (sh 0)).length = k * m := length_flatBlock (sh 0)
        have htp : takePad (k * m) (flatBlock (sh 0) ++ flatShifts (fun r : Fin s => sh r.succ)) =
            takePad (k * m) (flatBlock (sh 0)) := by
          rw [← hlen, takePad_append_of_length, takePad_eq_self rfl]
        have hdrop : takePad m ((flatBlock (sh 0) ++
            flatShifts (fun r : Fin s => sh r.succ)).drop (j.1 * m)) =
            takePad m ((flatBlock (sh 0)).drop (j.1 * m)) := by
          have hle : j.1 * m + m ≤ k * m := by
            have hj : j.1 + 1 ≤ k := j.2
            have hm := Nat.mul_le_mul_right m hj
            rw [Nat.add_mul, Nat.one_mul] at hm
            exact hm
          exact takePad_drop_of_takePad_eq htp hle
        have h1 : unflatBlock k m (flatBlock (sh 0) ++ flatShifts (fun r : Fin s => sh r.succ))
            j idx = unflatBlock k m (flatBlock (sh 0)) j idx := by
          simp only [unflatBlock, hdrop]
        rw [h1, unflatBlock_flatBlock]
      · simp only [unflatShifts, Fin.val_succ, Nat.succ_mul]
        have hlen : (flatBlock (sh 0)).length = k * m := length_flatBlock (sh 0)
        have hdrop : (flatBlock (sh 0) ++
            flatShifts (fun r : Fin s => sh r.succ)).drop (i'.1 * (k * m) + k * m) =
            (flatShifts (fun r : Fin s => sh r.succ)).drop (i'.1 * (k * m)) := by
          rw [Nat.add_comm, ← List.drop_drop, List.drop_left' hlen]
        have hih := congrFun (ih (fun r : Fin s => sh r.succ)) i'
        simpa only [unflatShifts, hdrop] using hih

/-! ### Linking `amTrialTally` and `amShiftEval` to `unflatBlock` / `unflatShifts` -/

open Classical in
private theorem amTrialTally_le_card_exists
    (R : List Bool × List Bool × List Bool → Bool) (x : List Bool) (m b k : ℕ)
    (w1 u ws : List Bool) (y0 n0 yes no : ℕ) (ws' : List Bool)
    (h : amTrialTally R x m b k w1 u ws y0 n0 = some (yes, no, ws')) :
    yes + no = y0 + n0 + k ∧
    yes ≤ y0 + (Finset.univ.filter fun j : Fin k =>
      ∃ w : List Bool, w.length ≤ b ∧
        R (x, List.ofFn (xorVec (unflatBlock k m w1) (unflatBlock k m u) j), w) = true).card := by
  induction k generalizing w1 u ws y0 n0 with
  | zero =>
      simp only [amTrialTally, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by omega, by omega⟩
  | succ k ih =>
      simp only [amTrialTally] at h
      set p := readDelim ws with hp
      change (if b < p.1.length then none else
        if R (x, xorList (takePad m w1) (takePad m u), p.1) = true then
          amTrialTally R x m b k (w1.drop m) (u.drop m) p.2 (y0 + 1) n0
        else
          amTrialTally R x m b k (w1.drop m) (u.drop m) p.2 y0 (n0 + 1)) = some (yes, no, ws') at h
      by_cases hlen : b < p.1.length
      · simp [hlen] at h
      · simp only [hlen, ↓reduceIte] at h
        have hsucc : ∀ j : Fin k,
            xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m u) j.succ =
            xorVec (unflatBlock k m (w1.drop m)) (unflatBlock k m (u.drop m)) j := by
          intro j; funext idx
          simp only [xorVec, unflatBlock, Fin.val_succ, Nat.succ_mul, Nat.add_comm (j.1 * m) m,
            List.drop_drop]
        have hcard : (Finset.univ.filter fun j : Fin (k + 1) =>
            ∃ w : List Bool, w.length ≤ b ∧
              R (x, List.ofFn (xorVec (unflatBlock (k + 1) m w1)
                (unflatBlock (k + 1) m u) j), w) = true).card =
            (if ∃ w : List Bool, w.length ≤ b ∧
                R (x, List.ofFn (xorVec (unflatBlock (k + 1) m w1)
                  (unflatBlock (k + 1) m u) 0), w) = true then 1 else 0) +
            (Finset.univ.filter fun j : Fin k =>
              ∃ w : List Bool, w.length ≤ b ∧
                R (x, List.ofFn (xorVec (unflatBlock k m (w1.drop m))
                  (unflatBlock k m (u.drop m)) j), w) = true).card := by
          rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
          congr 1
          simp only [hsucc]
        by_cases hR : R (x, xorList (takePad m w1) (takePad m u), p.1) = true
        · simp only [hR, ↓reduceIte] at h
          obtain ⟨hsum, hle⟩ := ih (w1.drop m) (u.drop m) p.2 (y0 + 1) n0 h
          have h0 : xorList (takePad m w1) (takePad m u) =
              List.ofFn (xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m u) 0) := by
            have h1 := list_ofFn_unflatBlock (k + 1) m w1 0
            have h2 := list_ofFn_unflatBlock (k + 1) m u 0
            simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero] at h1 h2
            rw [← h1, ← h2, xorList_ofFn]
            rfl
          have hex0 : ∃ w : List Bool, w.length ≤ b ∧
              R (x, List.ofFn (xorVec (unflatBlock (k + 1) m w1)
                (unflatBlock (k + 1) m u) 0), w) = true :=
            ⟨p.1, by omega, h0 ▸ hR⟩
          rw [hcard]
          simp only [hex0, ↓reduceIte]
          exact ⟨by omega, by omega⟩
        · simp only [hR] at h
          obtain ⟨hsum, hle⟩ := ih (w1.drop m) (u.drop m) p.2 y0 (n0 + 1) h
          rw [hcard]
          exact ⟨by omega, by omega⟩

open Classical in
private theorem amShiftEval_eq_true_imp
    (R : List Bool × List Bool × List Bool → Bool) (x : List Bool) (m b k s : ℕ)
    (w1 u ws : List Bool) (h : amShiftEval R x m b k s w1 u ws = true) :
    ∀ i : Fin s,
      k < 2 * (Finset.univ.filter fun j : Fin k =>
        ∃ w : List Bool, w.length ≤ b ∧
          R (x, List.ofFn (xorVec (unflatShifts s k m w1 i)
            (unflatBlock k m u) j), w) = true).card := by
  induction s generalizing w1 ws with
  | zero => intro i; exact Fin.elim0 i
  | succ s ih =>
      simp only [amShiftEval] at h
      cases ht : amTrialTally R x m b k w1 u ws 0 0 with
      | none => rw [ht] at h; cases h
      | some res =>
          rcases res with ⟨yes, no, ws'⟩
          rw [ht] at h
          dsimp only at h
          split_ifs at h with hgt
          obtain ⟨hsum, hle⟩ := amTrialTally_le_card_exists R x m b k w1 u ws 0 0 yes no ws' ht
          intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [unflatShifts, Fin.val_zero, Nat.zero_mul, List.drop_zero]
            omega
          · have hi' := ih (w1.drop (k * m)) ws' h i'
            have heq : unflatShifts (s + 1) k m w1 i'.succ =
                unflatShifts s k m (w1.drop (k * m)) i' := by
              funext j idx
              simp only [unflatShifts, Fin.val_succ, Nat.succ_mul,
                Nat.add_comm (i'.1 * (k * m)) (k * m), List.drop_drop]
            rw [heq]
            exact hi'

private def flatWitnessRow {k : ℕ} (ws : Fin k → List Bool) : List Bool :=
  ((List.finRange k).map fun j => delimBits (ws j)).flatten

private theorem flatWitnessRow_cons {k : ℕ} (ws : Fin (k + 1) → List Bool) :
    flatWitnessRow ws = delimBits (ws 0) ++ flatWitnessRow (fun j : Fin k => ws j.succ) := by
  simp [flatWitnessRow, List.finRange_succ, List.map_map, Function.comp_def]

private theorem length_flatWitnessRow_le {k b : ℕ} (ws : Fin k → List Bool)
    (hws : ∀ j, (ws j).length ≤ b) :
    (flatWitnessRow ws).length ≤ k * (2 * b + 1) := by
  induction k with
  | zero => simp [flatWitnessRow]
  | succ k ih =>
      rw [flatWitnessRow_cons, List.length_append, length_delimBits, Nat.add_mul, Nat.one_mul]
      have h0 := hws 0
      have hrest := ih (fun j => ws j.succ) (fun j => hws j.succ)
      omega

private def flatWitnessGrid {s k : ℕ} (ws : Fin s → Fin k → List Bool) : List Bool :=
  ((List.finRange s).map fun i => flatWitnessRow (ws i)).flatten

private theorem flatWitnessGrid_cons {s k : ℕ} (ws : Fin (s + 1) → Fin k → List Bool) :
    flatWitnessGrid ws = flatWitnessRow (ws 0) ++ flatWitnessGrid (fun i : Fin s => ws i.succ) := by
  simp [flatWitnessGrid, List.finRange_succ, List.map_map, Function.comp_def]

private theorem length_flatWitnessGrid_le {s k b : ℕ} (ws : Fin s → Fin k → List Bool)
    (hws : ∀ i j, (ws i j).length ≤ b) :
    (flatWitnessGrid ws).length ≤ s * (k * (2 * b + 1)) := by
  induction s with
  | zero => simp [flatWitnessGrid]
  | succ s ih =>
      rw [flatWitnessGrid_cons, List.length_append, Nat.add_mul, Nat.one_mul]
      have h0 := length_flatWitnessRow_le (ws 0) (hws 0)
      have hrest := ih (fun i => ws i.succ) (fun i => hws i.succ)
      omega

private theorem amTrialTally_flatWitnessRow
    (R : List Bool × List Bool × List Bool → Bool) (x : List Bool) (m b k : ℕ)
    (w1 u tail : List Bool) (ws : Fin k → List Bool) (hws : ∀ j, (ws j).length ≤ b)
    (y0 n0 : ℕ) :
    let c := (Finset.univ.filter fun j : Fin k =>
      R (x, List.ofFn (xorVec (unflatBlock k m w1) (unflatBlock k m u) j), ws j) = true).card
    amTrialTally R x m b k w1 u (flatWitnessRow ws ++ tail) y0 n0 =
      some (y0 + c, n0 + (k - c), tail) := by
  induction k generalizing w1 u y0 n0 with
  | zero => simp [amTrialTally, flatWitnessRow]
  | succ k ih =>
      intro c
      rw [flatWitnessRow_cons, List.append_assoc]
      simp only [amTrialTally, readDelim_delimBits_append]
      have hlen0 : ¬ (b < (ws 0).length) := by have := hws 0; omega
      simp only [hlen0, ↓reduceIte]
      have h0 : xorList (takePad m w1) (takePad m u) =
          List.ofFn (xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m u) 0) := by
        have h1 := list_ofFn_unflatBlock (k + 1) m w1 0
        have h2 := list_ofFn_unflatBlock (k + 1) m u 0
        simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero] at h1 h2
        rw [← h1, ← h2, xorList_ofFn]
        rfl
      have hsucc : ∀ j : Fin k,
          xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m u) j.succ =
          xorVec (unflatBlock k m (w1.drop m)) (unflatBlock k m (u.drop m)) j := by
        intro j; funext idx
        simp only [xorVec, unflatBlock, Fin.val_succ, Nat.succ_mul, Nat.add_comm (j.1 * m) m,
          List.drop_drop]
      have hc : c =
          (if R (x, List.ofFn (xorVec (unflatBlock (k + 1) m w1)
            (unflatBlock (k + 1) m u) 0), ws 0) = true then 1 else 0) +
          (Finset.univ.filter fun j : Fin k =>
            R (x, List.ofFn (xorVec (unflatBlock k m (w1.drop m))
              (unflatBlock k m (u.drop m)) j), ws j.succ) = true).card := by
        dsimp only [c]
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
        congr 1
        simp only [hsucc]
      set c' := (Finset.univ.filter fun j : Fin k =>
        R (x, List.ofFn (xorVec (unflatBlock k m (w1.drop m))
          (unflatBlock k m (u.drop m)) j), ws j.succ) = true).card
      have hc'_le : c' ≤ k := by
        calc c' ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
          _ = k := by simp
      rw [h0]
      split_ifs with hR
      · simp only [hR, ↓reduceIte] at hc
        have hrec := ih (w1.drop m) (u.drop m) (fun j => ws j.succ) (fun j => hws j.succ)
          (y0 + 1) n0
        dsimp only at hrec
        rw [hrec]
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        exact ⟨by omega, by omega⟩
      · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hc
        have hrec := ih (w1.drop m) (u.drop m) (fun j => ws j.succ) (fun j => hws j.succ)
          y0 (n0 + 1)
        dsimp only at hrec
        rw [hrec]
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        exact ⟨by omega, by omega⟩

private theorem amShiftEval_flatWitnessGrid
    (R : List Bool × List Bool × List Bool → Bool) (x : List Bool) (m b k s : ℕ)
    (w1 u : List Bool) (ws : Fin s → Fin k → List Bool)
    (hws : ∀ i j, (ws i j).length ≤ b)
    (hmaj : ∀ i : Fin s,
      k < 2 * (Finset.univ.filter fun j : Fin k =>
        R (x, List.ofFn (xorVec (unflatShifts s k m w1 i)
          (unflatBlock k m u) j), ws i j) = true).card) :
    amShiftEval R x m b k s w1 u (flatWitnessGrid ws) = true := by
  induction s generalizing w1 with
  | zero => rfl
  | succ s ih =>
      rw [flatWitnessGrid_cons]
      simp only [amShiftEval]
      have ht := amTrialTally_flatWitnessRow R x m b k w1 u
        (flatWitnessGrid (fun i : Fin s => ws i.succ)) (ws 0) (hws 0) 0 0
      dsimp only at ht
      rw [ht]
      dsimp only
      set c := (Finset.univ.filter fun j : Fin k =>
        R (x, List.ofFn (xorVec (unflatBlock k m w1) (unflatBlock k m u) j), ws 0 j) = true).card
      have hc0 : k < 2 * c := by
        simpa only [unflatShifts, Fin.val_zero, Nat.zero_mul, List.drop_zero] using hmaj 0
      have hgt : 0 + (k - c) < 0 + c := by omega
      simp only [hgt, ↓reduceIte]
      refine ih (w1.drop (k * m)) (fun i => ws i.succ) (fun i => hws i.succ) (fun i' => ?_)
      have heq : unflatShifts (s + 1) k m w1 i'.succ =
          unflatShifts s k m (w1.drop (k * m)) i' := by
        funext j idx
        simp only [unflatShifts, Fin.val_succ, Nat.succ_mul,
          Nat.add_comm (i'.1 * (k * m)) (k * m), List.drop_drop]
      simpa only [heq] using hmaj i'.succ

/-! ### Probabilistic amplification and Lautemann shift-covering -/

private theorem card_filter_eq_ncard {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Set.ncard {a : α | P a} := by
  rw [Set.ncard_eq_toFinset_card' {a : α | P a}]
  congr 1; ext a; simp

private theorem maj_error_bound {m r k t : ℕ} (ht : t = 6 * r) (hk : k = 2 * t + 1)
    (P : (Fin m → Bool) → Bool)
    (hP : 3 * (Finset.univ.filter fun u : Fin m → Bool => P u = true).card ≤ 2 ^ m) :
    2 ^ r * (Finset.univ.filter fun v : Fin k → Fin m → Bool =>
      t + 1 ≤ (Finset.univ.filter fun j : Fin k => P (v j) = true).card).card <
      2 ^ (k * m) := by
  subst ht; subst hk
  let Ω := Fin m → Bool
  let a := (Finset.univ.filter fun u : Ω => P u = true).card
  have ha : 3 * a ≤ 2 ^ m := hP
  let Bad := Finset.univ.filter fun v : Fin (2 * (6 * r) + 1) → Ω =>
    6 * r + 1 ≤ (Finset.univ.filter fun j : Fin (2 * (6 * r) + 1) => P (v j) = true).card
  let w : (Fin (2 * (6 * r) + 1) → Ω) → ℕ :=
    fun v => ∏ j : Fin (2 * (6 * r) + 1), if P (v j) = true then 2 else 1
  have hw_eq : ∀ v : Fin (2 * (6 * r) + 1) → Ω,
      w v = 2 ^ (Finset.univ.filter fun j : Fin (2 * (6 * r) + 1) => P (v j) = true).card := by
    intro v
    simp only [w, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have hlow : 2 ^ (6 * r + 1) * Bad.card ≤ ∑ v : Fin (2 * (6 * r) + 1) → Ω, w v := by
    calc 2 ^ (6 * r + 1) * Bad.card
        = ∑ _v ∈ Bad, 2 ^ (6 * r + 1) := by simp [mul_comm]
      _ ≤ ∑ v ∈ Bad, w v := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [hw_eq v]
          exact Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin (2 * (6 * r) + 1) → Ω, w v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum_one : (∑ u : Ω, if P u = true then (2 : ℕ) else 1) = 2 ^ m + a := by
    have htot : a + (Finset.univ.filter fun u : Ω => ¬ P u = true).card = 2 ^ m := by
      dsimp only [a]
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    dsimp only [a] at htot ⊢
    omega
  have hsum_w : (∑ v : Fin (2 * (6 * r) + 1) → Ω, w v) = (2 ^ m + a) ^ (2 * (6 * r) + 1) := by
    have hps := Fintype.prod_sum (fun (_ : Fin (2 * (6 * r) + 1)) (u : Ω) =>
      if P u = true then (2 : ℕ) else 1)
    rw [← hps]
    simp only [hsum_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmul : 3 ^ (2 * (6 * r) + 1) * (2 ^ (6 * r + 1) * Bad.card) ≤
      4 ^ (2 * (6 * r) + 1) * (2 ^ m) ^ (2 * (6 * r) + 1) := by
    calc 3 ^ (2 * (6 * r) + 1) * (2 ^ (6 * r + 1) * Bad.card)
        ≤ 3 ^ (2 * (6 * r) + 1) * (2 ^ m + a) ^ (2 * (6 * r) + 1) :=
          Nat.mul_le_mul_left _ (hlow.trans_eq hsum_w)
      _ = (3 * (2 ^ m + a)) ^ (2 * (6 * r) + 1) := by rw [← mul_pow]
      _ ≤ (4 * 2 ^ m) ^ (2 * (6 * r) + 1) := Nat.pow_le_pow_left (by omega) _
      _ = 4 ^ (2 * (6 * r) + 1) * (2 ^ m) ^ (2 * (6 * r) + 1) := mul_pow _ _ _
  have h9 : 3 * 9 ^ (6 * r) * Bad.card ≤ 2 * 8 ^ (6 * r) * (2 ^ m) ^ (2 * (6 * r) + 1) := by
    have hL : 3 ^ (2 * (6 * r) + 1) * (2 ^ (6 * r + 1) * Bad.card) =
        (2 * 2 ^ (6 * r)) * (3 * 9 ^ (6 * r) * Bad.card) := by
      rw [pow_succ, pow_succ, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num]
      ring
    have hR : 4 ^ (2 * (6 * r) + 1) * (2 ^ m) ^ (2 * (6 * r) + 1) =
        (2 * 2 ^ (6 * r)) * (2 * 8 ^ (6 * r) * (2 ^ m) ^ (2 * (6 * r) + 1)) := by
      rw [pow_succ, pow_mul, show (4 : ℕ) ^ 2 = 2 * 8 by norm_num, mul_pow]
      ring
    rw [hL, hR] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have h89 : (2 * 8 ^ 6) ^ r ≤ (9 ^ 6) ^ r := Nat.pow_le_pow_left (by norm_num) r
  have hstrict : (2 ^ r * Bad.card) * (3 * (9 ^ 6) ^ r) <
      2 ^ ((2 * (6 * r) + 1) * m) * (3 * (9 ^ 6) ^ r) := by
    have hpow : (2 ^ m) ^ (2 * (6 * r) + 1) = 2 ^ ((2 * (6 * r) + 1) * m) := by
      rw [← pow_mul, mul_comm]
    have h1 : (2 ^ r * Bad.card) * (3 * (9 ^ 6) ^ r) = 2 ^ r * (3 * 9 ^ (6 * r) * Bad.card) := by
      rw [pow_mul]; ring
    have h2 : 2 ^ r * (2 * 8 ^ (6 * r) * (2 ^ m) ^ (2 * (6 * r) + 1)) =
        2 ^ ((2 * (6 * r) + 1) * m) * (2 * (2 * 8 ^ 6) ^ r) := by
      rw [pow_mul, hpow, mul_pow]; ring
    calc (2 ^ r * Bad.card) * (3 * (9 ^ 6) ^ r)
        = 2 ^ r * (3 * 9 ^ (6 * r) * Bad.card) := h1
      _ ≤ 2 ^ r * (2 * 8 ^ (6 * r) * (2 ^ m) ^ (2 * (6 * r) + 1)) := Nat.mul_le_mul_left _ h9
      _ = 2 ^ ((2 * (6 * r) + 1) * m) * (2 * (2 * 8 ^ 6) ^ r) := h2
      _ < 2 ^ ((2 * (6 * r) + 1) * m) * (3 * (9 ^ 6) ^ r) := by
          have hpos : 0 < 2 ^ ((2 * (6 * r) + 1) * m) := by positivity
          have hlt : 2 * (2 * 8 ^ 6) ^ r < 3 * (9 ^ 6) ^ r := by
            have hp : 0 < (9 ^ 6) ^ r := by positivity
            omega
          exact Nat.mul_lt_mul_of_pos_left hlt hpos
  exact Nat.lt_of_mul_lt_mul_right hstrict

private theorem xorVec_involutive {k m : ℕ} (u v : Fin k → Fin m → Bool) :
    xorVec u (xorVec u v) = v := by
  funext j idx
  simp only [xorVec]
  cases u j idx <;> cases v j idx <;> rfl

private theorem xorVec_comm {k m : ℕ} (u v : Fin k → Fin m → Bool) :
    xorVec u v = xorVec v u := by
  funext j idx
  simp only [xorVec]
  cases u j idx <;> cases v j idx <;> rfl

private theorem lautemann_yes {m : ℕ} (P : (Fin m → Bool) → Bool)
    (hP : 3 * (Finset.univ.filter fun u : Fin m → Bool => P u = true).card ≥ 2 * 2 ^ m) :
    let s := 13 * m + 1
    let k := 156 * m + 13
    ∃ sh : Fin s → Fin k → Fin m → Bool,
      ∀ u : Fin k → Fin m → Bool,
        ∃ i : Fin s,
          k < 2 * (Finset.univ.filter fun j : Fin k => P (xorVec (sh i) u j) = true).card := by
  intro s k
  let V := Fin k → Fin m → Bool
  let t := 6 * s
  have hk_eq : k = 2 * t + 1 := by omega
  let S : Finset V := Finset.univ.filter fun v : V =>
    k < 2 * (Finset.univ.filter fun j : Fin k => P (v j) = true).card
  have hPnot : 3 * (Finset.univ.filter fun u : Fin m → Bool => !P u = true).card ≤ 2 ^ m := by
    have htot : (Finset.univ.filter fun u : Fin m → Bool => P u = true).card +
        (Finset.univ.filter fun u : Fin m → Bool => ¬ P u = true).card = 2 ^ m := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have heq : (Finset.univ.filter fun u : Fin m → Bool => !P u = true) =
        Finset.univ.filter fun u : Fin m → Bool => ¬ P u = true := by
      ext u; simp
    rw [heq]; omega
  have hcompl_bound : 2 ^ s * Sᶜ.card < 2 ^ (k * m) := by
    have hamp := maj_error_bound (m := m) (r := s) (k := k) (t := t) rfl hk_eq
      (fun u => !P u) hPnot
    have hcard_eq : Sᶜ.card = (Finset.univ.filter fun v : V =>
        t + 1 ≤ (Finset.univ.filter fun j : Fin k => !P (v j) = true).card).card := by
      congr 1; ext v
      simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and]
      have htot : (Finset.univ.filter fun j : Fin k => P (v j) = true).card +
          (Finset.univ.filter fun j : Fin k => ¬ P (v j) = true).card = k := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have heq : (Finset.univ.filter fun j : Fin k => !P (v j) = true) =
          Finset.univ.filter fun j : Fin k => ¬ P (v j) = true := by
        ext j; simp
      rw [heq]; omega
    rw [hcard_eq]
    exact hamp
  let Bad : Finset (Fin s → V) :=
    Finset.univ.filter fun sh => ∃ u : V, ∀ i : Fin s, xorVec (sh i) u ∉ S
  have hcardV : Fintype.card V = 2 ^ (k * m) := by
    simp [V, pow_mul, mul_comm]
  have hbad_le : Bad.card ≤ 2 ^ (k * m) * Sᶜ.card ^ s := by
    have hsub : Bad ⊆ Finset.univ.biUnion (fun u : V =>
        Finset.univ.filter fun sh : Fin s → V => ∀ i : Fin s, xorVec (sh i) u ∉ S) := by
      intro sh hsh
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hsh
      rcases hsh with ⟨u, hu⟩
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [hu]⟩
    calc Bad.card
        ≤ (Finset.univ.biUnion (fun u : V =>
            Finset.univ.filter fun sh : Fin s → V => ∀ i : Fin s, xorVec (sh i) u ∉ S)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u : V, (Finset.univ.filter fun sh : Fin s → V =>
            ∀ i : Fin s, xorVec (sh i) u ∉ S).card := Finset.card_biUnion_le
      _ = ∑ _u : V, Sᶜ.card ^ s := by
          refine Finset.sum_congr rfl fun u _ => ?_
          let e : (Fin s → V) ≃ (Fin s → V) :=
            { toFun := fun sh i => xorVec u (sh i)
              invFun := fun sh i => xorVec u (sh i)
              left_inv := fun sh => by funext i; exact xorVec_involutive u (sh i)
              right_inv := fun sh => by funext i; exact xorVec_involutive u (sh i) }
          have hbij : (Finset.univ.filter fun sh : Fin s → V =>
              ∀ i : Fin s, xorVec (sh i) u ∉ S).card =
              (Fintype.piFinset fun _ : Fin s => Sᶜ).card := by
            refine Finset.card_bij (fun sh _ => e sh) ?_ ?_ ?_
            · intro sh hsh
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh
              simp only [Fintype.mem_piFinset, Finset.mem_compl]
              intro i
              change xorVec u (sh i) ∉ S
              rw [xorVec_comm]; exact hsh i
            · intro sh₁ _ sh₂ _ h; exact e.injective h
            · intro sh' hsh'
              refine ⟨e.symm sh', ?_, e.apply_symm_apply sh'⟩
              simp only [Fintype.mem_piFinset, Finset.mem_compl] at hsh'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro i
              change xorVec (xorVec u (sh' i)) u ∉ S
              rw [xorVec_comm, xorVec_involutive]; exact hsh' i
          rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ (k * m) * Sᶜ.card ^ s := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardV]
  have hlt : Bad.card < Fintype.card (Fin s → V) := by
    have hcard_fun : Fintype.card (Fin s → V) = (2 ^ (k * m)) ^ s := by
      rw [Fintype.card_fun, Fintype.card_fin, hcardV]
    rw [hcard_fun]
    have hs_pos : 0 < s := by omega
    have hpow_lt : 2 ^ (s * s) * Bad.card < 2 ^ (s * s) * (2 ^ (k * m)) ^ s := by
      have hexp : k * m ≤ s * s := by dsimp only [k, s]; nlinarith
      calc 2 ^ (s * s) * Bad.card
          ≤ 2 ^ (s * s) * (2 ^ (k * m) * Sᶜ.card ^ s) := Nat.mul_le_mul_left _ hbad_le
        _ = 2 ^ (k * m) * (2 ^ s * Sᶜ.card) ^ s := by rw [mul_pow, ← pow_mul]; ring
        _ < 2 ^ (k * m) * (2 ^ (k * m)) ^ s :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hcompl_bound (by omega)) (by positivity)
        _ ≤ 2 ^ (s * s) * (2 ^ (k * m)) ^ s :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hexp)
    exact Nat.lt_of_mul_lt_mul_left hpow_lt
  have hne : (Finset.univ \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : Fintype.card (Fin s → V) ≤ Bad.card := by
      have := Finset.sdiff_eq_empty_iff_subset.mp hemp
      simpa using Finset.card_le_card this
    omega
  obtain ⟨sh, hsh⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Bad, Finset.mem_filter,
    not_exists, not_forall, Classical.not_not] at hsh
  refine ⟨sh, fun u => ?_⟩
  obtain ⟨i, hi⟩ := hsh u
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨i, hi⟩

private theorem lautemann_no {m : ℕ} (P : (Fin m → Bool) → Bool)
    (hP : 3 * (Finset.univ.filter fun u : Fin m → Bool => P u = true).card ≤ 2 ^ m) :
    let s := 13 * m + 1
    let k := 156 * m + 13
    ∀ sh : Fin s → Fin k → Fin m → Bool,
      ∃ u : Fin k → Fin m → Bool,
        ∀ i : Fin s,
          ¬ (k < 2 * (Finset.univ.filter fun j : Fin k => P (xorVec (sh i) u j) = true).card) := by
  intro s k sh
  let V := Fin k → Fin m → Bool
  let t := 6 * s
  have hk_eq : k = 2 * t + 1 := by omega
  let S : Finset V := Finset.univ.filter fun v : V =>
    k < 2 * (Finset.univ.filter fun j : Fin k => P (v j) = true).card
  have hS_bound : 2 ^ s * S.card < 2 ^ (k * m) := by
    have hamp := maj_error_bound (m := m) (r := s) (k := k) (t := t) rfl hk_eq P hP
    have hcard_eq : S.card = (Finset.univ.filter fun v : V =>
        t + 1 ≤ (Finset.univ.filter fun j : Fin k => P (v j) = true).card).card := by
      congr 1; ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hcard_eq]
    exact hamp
  let Cov : Finset V := Finset.univ.filter fun u : V => ∃ i : Fin s, xorVec (sh i) u ∈ S
  have hcov_le : Cov.card ≤ s * S.card := by
    have hsub : Cov ⊆ Finset.univ.biUnion (fun i : Fin s =>
        Finset.univ.filter fun u : V => xorVec (sh i) u ∈ S) := by
      intro u hu
      simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
    calc Cov.card
        ≤ (Finset.univ.biUnion (fun i : Fin s =>
            Finset.univ.filter fun u : V => xorVec (sh i) u ∈ S)).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin s, (Finset.univ.filter fun u : V => xorVec (sh i) u ∈ S).card :=
          Finset.card_biUnion_le
      _ = ∑ _i : Fin s, S.card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.card_bij (fun u _ => xorVec (sh i) u) ?_ ?_ ?_
          · intro u hu; exact (Finset.mem_filter.mp hu).2
          · intro u₁ _ u₂ _ h
            have := congrArg (xorVec (sh i)) h
            rwa [xorVec_involutive, xorVec_involutive] at this
          · intro v hv
            refine ⟨xorVec (sh i) v, ?_, xorVec_involutive (sh i) v⟩
            simp [xorVec_involutive, hv]
      _ = s * S.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcardV : Fintype.card V = 2 ^ (k * m) := by
    simp [V, pow_mul, mul_comm]
  have hlt : Cov.card < Fintype.card V := by
    rw [hcardV]
    have hs_le : s ≤ 2 ^ s := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact (hcov_le.trans (Nat.mul_le_mul_right S.card hs_le)).trans_lt hS_bound
  have hne : (Finset.univ \ Cov).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : Fintype.card V ≤ Cov.card := by
      have := Finset.sdiff_eq_empty_iff_subset.mp hemp
      simpa using Finset.card_le_card this
    omega
  obtain ⟨u, hu⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Cov, Finset.mem_filter,
    not_exists] at hu
  refine ⟨u, fun i => ?_⟩
  have hi := hu i
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi

/-! ### Bitstring encoding helpers and Horner polynomial evaluation -/

private theorem bitEncode_list_listBool_cons (w : List Bool) (ws : List (List Bool)) :
    bitEncode (w :: ws) = Converter.encFst w ++ false :: bitEncode ws := by
  change delimit (bitEncode w) ++ bitEncode ws = _
  rw [Converter.delimit_eq, Converter.bitEncode_list, Converter.flatMap_delimit_encSnd]
  simp

private theorem bitEncode_pair_listBool_list (x : List Bool) (ws : List (List Bool)) :
    bitEncode (x, ws) = Converter.encFst x ++ false :: bitEncode ws := by
  change delimit (bitEncode x) ++ bitEncode ws = _
  rw [Converter.delimit_eq, Converter.bitEncode_list, Converter.flatMap_delimit_encSnd]
  simp

private def hornerCoeffs (p : Polynomial ℕ) : List ℕ :=
  ((List.range (p.natDegree + 1)).reverse).map p.coeff

private def hornerEval : List ℕ → ℕ → ℕ → ℕ
  | [], acc, _ => acc
  | c :: cs, acc, n => hornerEval cs (acc * n + c) n

private theorem hornerEval_range (p : Polynomial ℕ) (d acc n : ℕ) :
    hornerEval (((List.range d).reverse).map p.coeff) acc n =
      acc * n ^ d + ∑ i ∈ Finset.range d, p.coeff i * n ^ i := by
  induction d generalizing acc with
  | zero => simp [hornerEval]
  | succ d ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.map_cons, hornerEval, ih,
        Finset.sum_range_succ]
      ring

private theorem hornerEval_coeffs (p : Polynomial ℕ) (n : ℕ) :
    hornerEval (hornerCoeffs p) 0 n = p.eval n := by
  unfold hornerCoeffs
  rw [hornerEval_range, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

private def hornerSteps : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | c :: cs, acc, n =>
      (acc * (2 * n + 3) + 1) + (acc * n + c + 1) + hornerSteps cs (acc * n + c) n

private theorem exists_poly_hornerSteps (cs : List ℕ) (V : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n, hornerSteps cs (V.eval n) n ≤ Q.eval n := by
  induction cs generalizing V with
  | nil => exact ⟨0, fun _ => by simp [hornerSteps]⟩
  | cons c cs ih =>
      obtain ⟨Q', hQ'⟩ := ih (V * Polynomial.X + Polynomial.C c)
      refine ⟨V * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) + Polynomial.C 1 +
          (V * Polynomial.X + Polynomial.C c + Polynomial.C 1) + Q', fun n => ?_⟩
      have hrec := hQ' n
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hrec ⊢
      unfold hornerSteps
      omega


private theorem am_shift_yes {m : ℕ} (P : (Fin m → Bool) → Bool)
    (hP : 3 * (Finset.univ.filter fun u : Fin m → Bool => P u = true).card ≥ 2 * 2 ^ m) :
    let s := 13 * m + 1
    let k := 156 * m + 13
    ∀ sh : Fin s → Fin k → Fin m → Bool,
      ∃ u : Fin k → Fin m → Bool,
        ∀ i : Fin s,
          k < 2 * (Finset.univ.filter fun j : Fin k => P (xorVec (sh i) u j) = true).card := by
  intro s k sh
  have hPnot : 3 * (Finset.univ.filter fun u : Fin m → Bool => (!P u) = true).card ≤ 2 ^ m := by
    have htot : (Finset.univ.filter fun u : Fin m → Bool => P u = true).card +
        (Finset.univ.filter fun u : Fin m → Bool => ¬ P u = true).card = 2 ^ m := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have heq : (Finset.univ.filter fun u : Fin m → Bool => (!P u) = true) =
        Finset.univ.filter fun u : Fin m → Bool => ¬ P u = true := by
      ext u; simp
    rw [heq]; omega
  obtain ⟨u, hu⟩ := lautemann_no (fun r => !P r) hPnot sh
  refine ⟨u, fun i => ?_⟩
  have hi := hu i
  have htot : (Finset.univ.filter fun j : Fin k => P (xorVec (sh i) u j) = true).card +
      (Finset.univ.filter fun j : Fin k => ¬ P (xorVec (sh i) u j) = true).card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have heq : (Finset.univ.filter fun j : Fin k => (!P (xorVec (sh i) u j)) = true) =
      Finset.univ.filter fun j : Fin k => ¬ P (xorVec (sh i) u j) = true := by
    ext j; simp
  rw [heq] at hi
  omega

private theorem am_shift_no {m : ℕ} (P : (Fin m → Bool) → Bool)
    (hP : 3 * (Finset.univ.filter fun u : Fin m → Bool => P u = true).card ≤ 2 ^ m) :
    let s := 13 * m + 1
    let k := 156 * m + 13
    ∃ sh : Fin s → Fin k → Fin m → Bool,
      ∀ u : Fin k → Fin m → Bool,
        ∃ i : Fin s,
          ¬ (k < 2 * (Finset.univ.filter fun j : Fin k => P (xorVec (sh i) u j) = true).card) := by
  intro s k
  have hPnot :
      3 * (Finset.univ.filter fun u : Fin m → Bool => (!P u) = true).card ≥ 2 * 2 ^ m := by
    have htot : (Finset.univ.filter fun u : Fin m → Bool => P u = true).card +
        (Finset.univ.filter fun u : Fin m → Bool => ¬ P u = true).card = 2 ^ m := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have heq : (Finset.univ.filter fun u : Fin m → Bool => (!P u) = true) =
        Finset.univ.filter fun u : Fin m → Bool => ¬ P u = true := by
      ext u; simp
    rw [heq]; omega
  obtain ⟨sh, hsh⟩ := lautemann_yes (fun r => !P r) hPnot
  refine ⟨sh, fun u => ?_⟩
  obtain ⟨i, hi⟩ := hsh u
  refine ⟨i, ?_⟩
  have htot : (Finset.univ.filter fun j : Fin k => P (xorVec (sh i) u j) = true).card +
      (Finset.univ.filter fun j : Fin k => ¬ P (xorVec (sh i) u j) = true).card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have heq : (Finset.univ.filter fun j : Fin k => (!P (xorVec (sh i) u j)) = true) =
      Finset.univ.filter fun j : Fin k => ¬ P (xorVec (sh i) u j) = true := by
    ext j; simp
  rw [heq] at hi
  omega

private theorem bitEncode_triple_listBool (x r w : List Bool) :
    bitEncode (x, r, w) =
      Converter.encFst x ++ false :: (Converter.encFst r ++ false :: Converter.encSnd w) := by
  have h1 : bitEncode (r, w) = Converter.encFst r ++ false :: Converter.encSnd w := by
    change delimit (bitEncode r) ++ bitEncode w = _
    rw [Converter.delimit_eq, Converter.bitEncode_list, Converter.bitEncode_list,
      Converter.flatMap_delimit_encSnd]
    simp
  change delimit (bitEncode x) ++ bitEncode (r, w) = _
  rw [Converter.delimit_eq, Converter.bitEncode_list, Converter.flatMap_delimit_encSnd, h1]
  simp

private def hornerCoeffsLen (d : ℕ) (p : Polynomial ℕ) : List ℕ :=
  ((List.range d).reverse).map p.coeff

private theorem hornerEval_coeffsLen {d : ℕ} {p : Polynomial ℕ} (hd : p.natDegree < d) (n : ℕ) :
    hornerEval (hornerCoeffsLen d p) 0 n = p.eval n := by
  unfold hornerCoeffsLen
  rw [hornerEval_range, zero_mul, zero_add]
  exact (Polynomial.eval_eq_sum_range' hd n).symm

/-! ### Polynomial-time AM `FinTM2` verifier -/

section AMTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive AMStk
  | inp | out | xStk | xBuf | w1Stk | w2Stk | uStk | uBuf | wStk | rStk
  | mStk | mBuf | qStk | qBuf | kStk | kBuf | sStk | yesStk | noStk
  deriving DecidableEq

private instance : Fintype AMStk where
  elems := {.inp, .out, .xStk, .xBuf, .w1Stk, .w2Stk, .uStk, .uBuf, .wStk, .rStk,
    .mStk, .mBuf, .qStk, .qBuf, .kStk, .kBuf, .sStk, .yesStk, .noStk}
  complete x := by cases x <;> simp

private inductive AMLab (d : ℕ)
  | readX | checkW1 | readW1 | checkW2 | readW2 | checkEnd
  | hPMulPop (i : Fin d) | hPMulCopy (i : Fin d) | hPMulRest (i : Fin d) | hPMove (i : Fin d)
  | hQMulPop (i : Fin d) | hQMulCopy (i : Fin d) | hQMulRest (i : Fin d) | hQMove (i : Fin d)
  | buildKS | restoreMInit
  | splitUK | splitUM | splitURestM | splitURestK | splitURev
  | shiftLoop | trialLoop | readW | readWBit | restQ | emitW
  | xorPop | restoreM | emitR | emitX | restoreX | readSubOut
  | restoreK | restoreU | cmpMaj | drainYes | clean (res : Bool) (idx : Fin 18)
  deriving DecidableEq

private def amLabList (d : ℕ) : List (AMLab d) :=
  [.readX, .checkW1, .readW1, .checkW2, .readW2, .checkEnd,
   .buildKS, .restoreMInit, .splitUK, .splitUM, .splitURestM, .splitURestK, .splitURev,
   .shiftLoop, .trialLoop, .readW, .readWBit, .restQ, .emitW,
   .xorPop, .restoreM, .emitR, .emitX, .restoreX, .readSubOut,
   .restoreK, .restoreU, .cmpMaj, .drainYes] ++
  (List.finRange d).map .hPMulPop ++ (List.finRange d).map .hPMulCopy ++
  (List.finRange d).map .hPMulRest ++ (List.finRange d).map .hPMove ++
  (List.finRange d).map .hQMulPop ++ (List.finRange d).map .hQMulCopy ++
  (List.finRange d).map .hQMulRest ++ (List.finRange d).map .hQMove ++
  (List.finRange 18).map (.clean false) ++ (List.finRange 18).map (.clean true)

private theorem mem_amLabList (d : ℕ) (l : AMLab d) : l ∈ amLabList d := by
  cases l with
  | hPMulPop i | hPMulCopy i | hPMulRest i | hPMove i
  | hQMulPop i | hQMulCopy i | hQMulRest i | hQMove i =>
      simp [amLabList, List.mem_finRange]
  | clean res idx =>
      cases res <;> simp [amLabList, List.mem_finRange]
  | _ => simp [amLabList]

private noncomputable instance (d : ℕ) : Fintype (AMLab d) :=
  Fintype.ofList (amLabList d) (mem_amLabList d)

private abbrev AMK (M : FinTM2) := M.K ⊕ AMStk
private abbrev AMΛ (M : FinTM2) (d : ℕ) := M.Λ ⊕ AMLab d
private abbrev AMσ (M : FinTM2) := M.σ × Option Bool × Bool
private abbrev AMΓ (M : FinTM2) : AMK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool

private def liftA (M : FinTM2) (d : ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (AMΓ M) (AMΛ M d) (AMσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftA M d q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftA M d q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftA M d q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftA M d q₁) (liftA M d q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .load f q => .load (fun s => (f s.1, s.2)) (liftA M d q)
  | .halt => .goto (fun _ => .inr .readSubOut)

private def pushN {K Λ σ : Type} {Γ : K → Type} :
    ℕ → (k : K) → Γ k → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, _, _, q => q
  | m + 1, k, c, q => .push k (fun _ => c) (pushN m k c q)

private def amCleanStk (idx : Fin 18) : AMStk :=
  match idx.1 with
  | 0 => .inp
  | 1 => .xStk
  | 2 => .xBuf
  | 3 => .w1Stk
  | 4 => .w2Stk
  | 5 => .uStk
  | 6 => .uBuf
  | 7 => .wStk
  | 8 => .rStk
  | 9 => .mStk
  | 10 => .mBuf
  | 11 => .qStk
  | 12 => .qBuf
  | 13 => .kStk
  | 14 => .kBuf
  | 15 => .sStk
  | 16 => .yesStk
  | _ => .noStk

private def amProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d) :
    AMΛ M d → TM2.Stmt (AMΓ M) (AMΛ M d) (AMσ M)
  | .inl l => liftA M d (M.m l)
  | .inr .readX =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .xStk) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readX)
        (.goto fun _ => .inr .checkW1)
  | .inr .checkW1 =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isNone)
        (.goto fun _ => .inr (.clean false 0))
        (.branch (fun s => s.2.1 == some true)
          (.pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
            .push (.inr .w1Stk) (fun s => s.2.1.getD false) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .goto fun _ => .inr .readW1)
          (.goto fun _ => .inr .checkW2))
  | .inr .readW1 =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .w1Stk) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readW1)
        (.goto fun _ => .inr .checkW2)
  | .inr .checkW2 =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isNone)
        (.goto fun _ => .inr (.clean false 0))
        (.branch (fun s => s.2.1 == some true)
          (.pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
            .push (.inr .w2Stk) (fun s => s.2.1.getD false) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .goto fun _ => .inr .readW2)
          (.goto fun _ => .inr .checkEnd))
  | .inr .readW2 =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .w2Stk) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readW2)
        (.goto fun _ => .inr .checkEnd)
  | .inr .checkEnd =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isNone)
        (.goto fun _ => .inr (.hPMulPop ⟨0, hd⟩))
        (.goto fun _ => .inr (.clean false 0))
  | .inr (.hPMulPop j) =>
      .pop (.inr .mStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr (.hPMulCopy j))
        (pushN (csP[j.1]'(hP.symm ▸ j.2)) (.inr .mBuf) true (.goto fun _ => .inr (.hPMove j)))
  | .inr (.hPMulCopy j) =>
      .pop (.inr .xStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xBuf) (fun s => s.2.1.getD false) <|
          .push (.inr .mBuf) (fun _ => true) (.goto fun _ => .inr (.hPMulCopy j)))
        (.goto fun _ => .inr (.hPMulRest j))
  | .inr (.hPMulRest j) =>
      .pop (.inr .xBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr (.hPMulRest j)))
        (.goto fun _ => .inr (.hPMulPop j))
  | .inr (.hPMove j) =>
      .pop (.inr .mBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mStk) (fun _ => true) (.goto fun _ => .inr (.hPMove j)))
        (.goto fun _ =>
          if h : j.1 + 1 < d then .inr (.hPMulPop ⟨j.1 + 1, h⟩)
          else .inr (.hQMulPop ⟨0, hd⟩))
  | .inr (.hQMulPop j) =>
      .pop (.inr .qStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr (.hQMulCopy j))
        (pushN (csQ[j.1]'(hQ.symm ▸ j.2)) (.inr .qBuf) true (.goto fun _ => .inr (.hQMove j)))
  | .inr (.hQMulCopy j) =>
      .pop (.inr .xStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xBuf) (fun s => s.2.1.getD false) <|
          .push (.inr .qBuf) (fun _ => true) (.goto fun _ => .inr (.hQMulCopy j)))
        (.goto fun _ => .inr (.hQMulRest j))
  | .inr (.hQMulRest j) =>
      .pop (.inr .xBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr (.hQMulRest j)))
        (.goto fun _ => .inr (.hQMulPop j))
  | .inr (.hQMove j) =>
      .pop (.inr .qBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .qStk) (fun _ => true) (.goto fun _ => .inr (.hQMove j)))
        (.goto fun _ =>
          if h : j.1 + 1 < d then .inr (.hQMulPop ⟨j.1 + 1, h⟩)
          else .inr .buildKS)
  | .inr .buildKS =>
      .pop (.inr .mStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mBuf) (fun _ => true) <|
          pushN 13 (.inr .sStk) true <|
          pushN 156 (.inr .kStk) true (.goto fun _ => .inr .buildKS))
        (pushN 1 (.inr .sStk) true <|
          pushN 13 (.inr .kStk) true (.goto fun _ => .inr .restoreMInit))
  | .inr .restoreMInit =>
      .pop (.inr .mBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mStk) (fun _ => true) (.goto fun _ => .inr .restoreMInit))
        (.goto fun _ => .inr .splitUK)
  | .inr .splitUK =>
      .pop (.inr .kStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .kBuf) (fun _ => true) (.goto fun _ => .inr .splitUM))
        (.goto fun _ => .inr .splitURestK)
  | .inr .splitUM =>
      .pop (.inr .mStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mBuf) (fun _ => true) <|
          .pop (.inr .w2Stk) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .uBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .splitUM))
        (.goto fun _ => .inr .splitURestM)
  | .inr .splitURestM =>
      .pop (.inr .mBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mStk) (fun _ => true) (.goto fun _ => .inr .splitURestM))
        (.goto fun _ => .inr .splitUK)
  | .inr .splitURestK =>
      .pop (.inr .kBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .kStk) (fun _ => true) (.goto fun _ => .inr .splitURestK))
        (.goto fun _ => .inr .splitURev)
  | .inr .splitURev =>
      .pop (.inr .uBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .uStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .splitURev))
        (.goto fun _ => .inr .shiftLoop)
  | .inr .shiftLoop =>
      .pop (.inr .sStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr .trialLoop)
        (.goto fun _ => .inr (.clean true 0))
  | .inr .trialLoop =>
      .pop (.inr .kStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .kBuf) (fun _ => true) (.goto fun _ => .inr .readW))
        (.load (fun s => (s.1, none, false)) (.goto fun _ => .inr .restoreK))
  | .inr .readW =>
      .pop (.inr .w2Stk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.goto fun _ => .inr .readWBit)
        (.goto fun _ => .inr .restQ)
  | .inr .readWBit =>
      .pop (.inr .w2Stk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.load (fun s => (s.1, s.2.1, s.2.1.getD false)) <|
          .pop (.inr .qStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
            (.push (.inr .qBuf) (fun _ => true) <|
              .push (.inr .wStk) (fun s => s.2.2) (.goto fun _ => .inr .readW))
            (.goto fun _ => .inr (.clean false 0)))
        (.goto fun _ => .inr .restQ)
  | .inr .restQ =>
      .pop (.inr .qBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .qStk) (fun _ => true) (.goto fun _ => .inr .restQ))
        (.goto fun _ => .inr .emitW)
  | .inr .emitW =>
      .pop (.inr .wStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitW))
        (.push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .xorPop))
  | .inr .xorPop =>
      .pop (.inr .mStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mBuf) (fun _ => true) <|
          .pop (.inr .w1Stk) (fun s o => (s.1, o, s.2.2)) <|
          .pop (.inr .uStk) (fun s o => (s.1, s.2.1, o.getD false)) <|
          .push (.inr .uBuf) (fun s => s.2.2) <|
          .push (.inr .rStk) (fun s => xor (s.2.1.getD false) s.2.2) <|
          .goto fun _ => .inr .xorPop)
        (.load (fun s => (s.1, none, false)) (.goto fun _ => .inr .restoreM))
  | .inr .restoreM =>
      .pop (.inr .mBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mStk) (fun _ => true) (.goto fun _ => .inr .restoreM))
        (.goto fun _ => .inr .emitR)
  | .inr .emitR =>
      .pop (.inr .rStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .goto fun _ => .inr .emitR)
        (.push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitX))
  | .inr .emitX =>
      .pop (.inr .xStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xBuf) (fun s => s.2.1.getD false) <|
          .push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .goto fun _ => .inr .emitX)
        (.goto fun _ => .inr .restoreX)
  | .inr .restoreX =>
      .pop (.inr .xBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restoreX))
        (.load (fun s => (s.1, none, false)) (.goto fun _ => .inl M.main))
  | .inr .readSubOut =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map eOut, false)) <|
        .branch (fun s => s.2.1 == some true)
          (.push (.inr .yesStk) (fun _ => true) (.goto fun _ => .inr .trialLoop))
          (.push (.inr .noStk) (fun _ => true) (.goto fun _ => .inr .trialLoop))
  | .inr .restoreK =>
      .pop (.inr .kBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .kStk) (fun _ => true) (.goto fun _ => .inr .restoreK))
        (.goto fun _ => .inr .restoreU)
  | .inr .restoreU =>
      .pop (.inr .uBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .uStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restoreU))
        (.goto fun _ => .inr .cmpMaj)
  | .inr .cmpMaj =>
      .pop (.inr .noStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .yesStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr .cmpMaj)
          (.goto fun _ => .inr (.clean false 0)))
        (.pop (.inr .yesStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr .drainYes)
          (.goto fun _ => .inr (.clean false 0)))
  | .inr .drainYes =>
      .pop (.inr .yesStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr .drainYes)
        (.goto fun _ => .inr .shiftLoop)
  | .inr (.clean res idx) =>
      .pop (.inr (amCleanStk idx)) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr (.clean res idx))
        (if h : idx.1 + 1 < 18 then
          .goto fun _ => .inr (.clean res ⟨idx.1 + 1, h⟩)
        else
          .push (.inr .out) (fun _ => res) (.load (fun s => (s.1, none, false)) .halt))

private noncomputable def amTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d) :
    FinTM2 where
  K := AMK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := AMΓ M
  Λ := AMΛ M d
  main := .inr .readX
  σ := AMσ M
  initialState := (M.initialState, none, false)
  m := amProg M eIn eOut d hd csP csQ hP hQ
private structure AMHost where
  inp : List Bool := []
  out : List Bool := []
  xStk : List Bool := []
  xBuf : List Bool := []
  w1Stk : List Bool := []
  w2Stk : List Bool := []
  uStk : List Bool := []
  uBuf : List Bool := []
  wStk : List Bool := []
  rStk : List Bool := []
  mStk : List Bool := []
  mBuf : List Bool := []
  qStk : List Bool := []
  qBuf : List Bool := []
  kStk : List Bool := []
  kBuf : List Bool := []
  sStk : List Bool := []
  yesStk : List Bool := []
  noStk : List Bool := []

private def AMHost.get (h : AMHost) : AMStk → List Bool
  | .inp => h.inp
  | .out => h.out
  | .xStk => h.xStk
  | .xBuf => h.xBuf
  | .w1Stk => h.w1Stk
  | .w2Stk => h.w2Stk
  | .uStk => h.uStk
  | .uBuf => h.uBuf
  | .wStk => h.wStk
  | .rStk => h.rStk
  | .mStk => h.mStk
  | .mBuf => h.mBuf
  | .qStk => h.qStk
  | .qBuf => h.qBuf
  | .kStk => h.kStk
  | .kBuf => h.kBuf
  | .sStk => h.sStk
  | .yesStk => h.yesStk
  | .noStk => h.noStk

private def AMHost.set (h : AMHost) (k : AMStk) (v : List Bool) : AMHost :=
  match k with
  | .inp => { h with inp := v }
  | .out => { h with out := v }
  | .xStk => { h with xStk := v }
  | .xBuf => { h with xBuf := v }
  | .w1Stk => { h with w1Stk := v }
  | .w2Stk => { h with w2Stk := v }
  | .uStk => { h with uStk := v }
  | .uBuf => { h with uBuf := v }
  | .wStk => { h with wStk := v }
  | .rStk => { h with rStk := v }
  | .mStk => { h with mStk := v }
  | .mBuf => { h with mBuf := v }
  | .qStk => { h with qStk := v }
  | .qBuf => { h with qBuf := v }
  | .kStk => { h with kStk := v }
  | .kBuf => { h with kBuf := v }
  | .sStk => { h with sStk := v }
  | .yesStk => { h with yesStk := v }
  | .noStk => { h with noStk := v }

private def aStk (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : AMHost) : ∀ k, List (AMΓ M k)
  | .inl k => S k
  | .inr s => h.get s

private theorem update_aStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : AMHost)
    (k : M.K) (v : List (M.Γ k)) :
    Function.update (aStk M S h) (.inl k) v = aStk M (Function.update S k v) h := by
  funext j
  rcases j with j | j
  · by_cases hj : j = k
    · subst hj; simp [aStk]
    · simp [aStk, Function.update_of_ne hj]
  · simp [aStk]

private theorem update_aStk_inr (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : AMHost)
    (s : AMStk) (v : List Bool) :
    Function.update (aStk M S h) (.inr s) v = aStk M S (h.set s v) := by
  funext j
  rcases j with j | j
  · simp [aStk]
  · cases s <;> cases j <;> simp [aStk, AMHost.get, AMHost.set]

private theorem AMHost.get_set (h : AMHost) (s t : AMStk) (v : List Bool) :
    (h.set s v).get t = if s = t then v else h.get t := by
  cases s <;> cases t <;> cases h <;> rfl

private theorem AMHost.set_set_self (h : AMHost) (s : AMStk) (u v : List Bool) :
    (h.set s u).set s v = h.set s v := by
  cases s <;> cases h <;> rfl

private theorem AMHost.set_get_self (h : AMHost) (s : AMStk) :
    h.set s (h.get s) = h := by
  cases s <;> cases h <;> rfl

private theorem amCleanStk_injective : Function.Injective amCleanStk := by
  intro a b h
  fin_cases a <;> fin_cases b <;> cases h <;> rfl

private theorem amCleanStk_ne_out (i : Fin 18) : amCleanStk i ≠ .out := by
  fin_cases i <;> decide

private theorem stepAux_pushN {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (m : ℕ) (k : K) (c : Γ k) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushN m k c q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate m c ++ S k)) := by
  induction m generalizing S with
  | zero => simp [pushN]
  | succ m ih =>
      simp only [pushN, TM2.stepAux, ih, Function.update_idem, Function.update_self]
      congr 2
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-! #### Subroutine embedding preserving all host stacks -/

private def labA (M : FinTM2) (d : ℕ) : Option M.Λ → AMΛ M d
  | some l => .inl l
  | none => .inr .readSubOut

private theorem stepAux_liftA (M : FinTM2) (d : ℕ) (h : AMHost)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (o : Option Bool × Bool) (S : ∀ k, List (M.Γ k)) :
    let res := TM2.stepAux q v S
    TM2.stepAux (liftA M d q) (v, o) (aStk M S h) =
      ⟨some (labA M d res.l), (res.var, o), aStk M res.stk h⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftA, TM2.stepAux, aStk, update_aStk_inl]
      exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
      simp only [liftA, TM2.stepAux, aStk]
      exact ih (f v (S k).head?) S
  | pop k f q ih =>
      simp only [liftA, TM2.stepAux, aStk, update_aStk_inl]
      exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | branch p q₁ q₂ ih₁ ih₂ =>
      simp only [liftA, TM2.stepAux]
      cases p v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f =>
      simp [liftA, TM2.stepAux, labA]
  | load f q ih =>
      simp only [liftA, TM2.stepAux]
      exact ih (f v) S
  | halt =>
      simp [liftA, TM2.stepAux, labA]

private def embA (M : FinTM2) (d : ℕ) (h : AMHost) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (AMΓ M) (AMΛ M d) (AMσ M) :=
  ⟨some (labA M d c.l), (c.var, none, false), aStk M c.stk h⟩

private theorem run_embA (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (h : AMHost) {n : ℕ} {c₁ c₂ : TM2.Cfg M.Γ M.Λ M.σ} (hrun : Run M.m n c₁ c₂) :
    Run (amProg M eIn eOut d hd csP csQ hP hQ) n (embA M d h c₁) (embA M d h c₂) := by
  refine TM2Composition.iter_sim (embA M d h) ?_ n c₁ c₂ hrun
  intro a b hstep
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hstep
  · simp only [TM2.step, Option.some.injEq] at hstep
    subst hstep
    simp only [embA, labA, TM2.step, amProg]
    rw [stepAux_liftA]
    rfl

/-! #### Run lemmas for each phase of `amProg` -/

private abbrev ARun (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d) :=
  Run (amProg M eIn eOut d hd csP csQ hP hQ)

private theorem clean_one_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (res : Bool) (idx : Fin 18) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ ((h.get (amCleanStk idx)).length + 1)
      ⟨some (.inr (.clean res idx)), (v, o), aStk M (fun _ => []) h⟩
      (if hlt : idx.1 + 1 < 18 then
        ⟨some (.inr (.clean res ⟨idx.1 + 1, hlt⟩)), (v, none, o.2),
          aStk M (fun _ => []) (h.set (amCleanStk idx) [])⟩
      else
        ⟨none, (v, none, false),
          aStk M (fun _ => []) ((h.set (amCleanStk idx) []).set .out (res :: h.out))⟩) := by
  induction hn : (h.get (amCleanStk idx)).length generalizing h o with
  | zero =>
      have hnil : h.get (amCleanStk idx) = [] := List.eq_nil_of_length_eq_zero hn
      have hset_nil : h.set (amCleanStk idx) [] = h := by
        rw [← hnil, AMHost.set_get_self]
      refine Run.single ?_
      split_ifs with hlt
      · simp only [amProg, TM2.stepAux, aStk, update_aStk_inr, hnil, hlt, hset_nil,
          List.head?_nil, Option.isSome_none, cond, List.tail_nil, ↓reduceDIte]
      · simp only [amProg, TM2.stepAux, aStk, update_aStk_inr, hnil, hlt, hset_nil,
          List.head?_nil, Option.isSome_none, cond, List.tail_nil, ↓reduceDIte]
        rfl
  | succ k ih =>
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_length_eq_add_one hn
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.clean res idx)), (v, o), aStk M (fun _ => []) h⟩ =
          some ⟨some (.inr (.clean res idx)), (v, some c, o.2),
            aStk M (fun _ => []) (h.set (amCleanStk idx) cs)⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, hcs]
      have hget' : (h.set (amCleanStk idx) cs).get (amCleanStk idx) = cs := by
        simp [AMHost.get_set]
      have hset' : (h.set (amCleanStk idx) cs).set (amCleanStk idx) [] =
          h.set (amCleanStk idx) [] := AMHost.set_set_self _ _ _ _
      have hout' : (h.set (amCleanStk idx) cs).out = h.out := by
        have hne := amCleanStk_ne_out idx
        have := AMHost.get_set h (amCleanStk idx) .out cs
        simpa [AMHost.get, hne] using this
      have hrec := ih (h.set (amCleanStk idx) cs) (some c, o.2)
        (by rw [hget']; rw [hcs, List.length_cons] at hn; omega)
      rw [hset', hout'] at hrec
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using Run.head h1 hrec

private def AMHost.cleanLen (h : AMHost) : ℕ :=
  (List.finRange 18).foldl (fun acc i => acc + (h.get (amCleanStk i)).length) 0

private theorem AMHost.cleanLen_eq (h : AMHost) :
    h.cleanLen = h.inp.length + h.xStk.length + h.xBuf.length + h.w1Stk.length +
      h.w2Stk.length + h.uStk.length + h.uBuf.length + h.wStk.length + h.rStk.length +
      h.mStk.length + h.mBuf.length + h.qStk.length + h.qBuf.length + h.kStk.length +
      h.kBuf.length + h.sStk.length + h.yesStk.length + h.noStk.length := by
  simp [AMHost.cleanLen, List.finRange, amCleanStk, AMHost.get]

private theorem foldl_add_congr {α : Type*} (L : List α) (f g : α → ℕ)
    (h : ∀ x ∈ L, f x = g x) (a : ℕ) :
    L.foldl (fun acc x => acc + f x) a = L.foldl (fun acc x => acc + g x) a := by
  induction L generalizing a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, h x (by simp)]
      exact ih (fun y hy => h y (by simp [hy])) _

private theorem clean_all_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (res : Bool) (h : AMHost) (hout : h.out = []) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (h.cleanLen + 18)
      ⟨some (.inr (.clean res 0)), (v, o), aStk M (fun _ => []) h⟩
      ⟨none, (v, none, false), aStk M (fun _ => []) { out := [res] }⟩ := by
  have step : ∀ (i : ℕ) (hi : i < 18) (h' : AMHost) (o' : Option Bool × Bool),
      h'.out = [] →
      (∀ j : Fin 18, j.1 < i → h'.get (amCleanStk j) = []) →
      ARun M eIn eOut d hd csP csQ hP hQ
        (((List.finRange 18).drop i).foldl (fun acc j => acc + (h'.get (amCleanStk j)).length) 0 +
          (18 - i))
        ⟨some (.inr (.clean res ⟨i, hi⟩)), (v, o'), aStk M (fun _ => []) h'⟩
        ⟨none, (v, none, false), aStk M (fun _ => []) { out := [res] }⟩ := by
    intro i
    induction hrem : 18 - i generalizing i with
    | zero => omega
    | succ r ih =>
        intro hi h' o' hout' hprev
        have h1 := clean_one_run M eIn eOut d hd csP csQ hP hQ res ⟨i, hi⟩ h' v o'
        have hdrop : (List.finRange 18).drop i = ⟨i, hi⟩ :: (List.finRange 18).drop (i + 1) := by
          have hget : (List.finRange 18)[i]'(by simp; omega) = ⟨i, hi⟩ := by simp
          rw [← hget, List.drop_eq_getElem_cons]
        have hfold_add : ∀ (l : List (Fin 18)) (a : ℕ) (f : Fin 18 → ℕ),
            l.foldl (fun acc j => acc + f j) a = a + l.foldl (fun acc j => acc + f j) 0 := by
          intro l; induction l with
          | nil => intro a f; simp
          | cons x xs ihf =>
              intro a f
              simp only [List.foldl_cons, Nat.zero_add]
              rw [ihf (a + f x) f, ihf (f x) f]
              omega
        by_cases hlt : i + 1 < 18
        · simp only [hlt, ↓reduceDIte] at h1
          set h'' := h'.set (amCleanStk ⟨i, hi⟩) []
          have hout'' : h''.out = [] := by
            have hne := amCleanStk_ne_out ⟨i, hi⟩
            have hget := AMHost.get_set h' (amCleanStk ⟨i, hi⟩) .out []
            simpa [h'', AMHost.get, hne, hout'] using hget
          have hprev'' : ∀ j : Fin 18, j.1 < i + 1 → h''.get (amCleanStk j) = [] := by
            intro j hj
            dsimp only [h'']
            rw [AMHost.get_set]
            by_cases hji : j.1 = i
            · have hjeq : amCleanStk ⟨i, hi⟩ = amCleanStk j :=
                congrArg amCleanStk (Fin.ext hji.symm)
              simp [hjeq]
            · have hne : amCleanStk ⟨i, hi⟩ ≠ amCleanStk j :=
                fun heq => hji (congrArg Fin.val (amCleanStk_injective heq)).symm
              simp only [hne, ↓reduceIte]
              exact hprev j (by omega)
          have hrec := ih (i + 1) (by omega) hlt h'' (none, o'.2) hout'' hprev''
          have hfold_eq :
              ((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h''.get (amCleanStk j)).length) 0 =
              ((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h'.get (amCleanStk j)).length) 0 := by
            refine foldl_add_congr _ _ _ (fun j hj => ?_) 0
            have hne_fin : (⟨i, hi⟩ : Fin 18) ≠ j := by
              intro heq; subst heq
              rw [List.mem_iff_getElem] at hj
              obtain ⟨idx, hidx, hval⟩ := hj
              have hval' := congrArg Fin.val hval
              simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast] at hval'
              omega
            have hne : amCleanStk ⟨i, hi⟩ ≠ amCleanStk j :=
              fun heq => hne_fin (amCleanStk_injective heq)
            simp [h'', AMHost.get_set, hne]
          rw [hdrop, List.foldl_cons, Nat.zero_add, hfold_add, ← hfold_eq]
          have htot := h1.trans hrec
          have hsteps : (h'.get (amCleanStk ⟨i, hi⟩)).length + 1 +
              (((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h''.get (amCleanStk j)).length) 0 + r) =
              (h'.get (amCleanStk ⟨i, hi⟩)).length +
              ((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h''.get (amCleanStk j)).length) 0 + (r + 1) := by omega
          simpa only [hsteps] using htot
        · simp only [hlt, ↓reduceDIte] at h1
          have hi17 : i = 17 := by omega
          subst hi17
          have hfin : (h'.set (amCleanStk ⟨17, hi⟩) []).set .out (res :: h'.out) =
              { out := [res] } := by
            have h0 := hprev ⟨0, by decide⟩ (by decide)
            have h1' := hprev ⟨1, by decide⟩ (by decide)
            have h2 := hprev ⟨2, by decide⟩ (by decide)
            have h3 := hprev ⟨3, by decide⟩ (by decide)
            have h4 := hprev ⟨4, by decide⟩ (by decide)
            have h5 := hprev ⟨5, by decide⟩ (by decide)
            have h6 := hprev ⟨6, by decide⟩ (by decide)
            have h7 := hprev ⟨7, by decide⟩ (by decide)
            have h8 := hprev ⟨8, by decide⟩ (by decide)
            have h9 := hprev ⟨9, by decide⟩ (by decide)
            have h10 := hprev ⟨10, by decide⟩ (by decide)
            have h11 := hprev ⟨11, by decide⟩ (by decide)
            have h12 := hprev ⟨12, by decide⟩ (by decide)
            have h13 := hprev ⟨13, by decide⟩ (by decide)
            have h14 := hprev ⟨14, by decide⟩ (by decide)
            have h15 := hprev ⟨15, by decide⟩ (by decide)
            have h16 := hprev ⟨16, by decide⟩ (by decide)
            cases h'
            simp only [amCleanStk, AMHost.get, AMHost.set] at *
            simp only [h0, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              hout']
          rw [hfin] at h1
          have hdrop18 : (List.finRange 18).drop 18 = [] := by simp
          rw [hdrop, hdrop18]
          have hr0 : r = 0 := by omega
          subst hr0
          simpa using h1
  simpa [AMHost.cleanLen] using step 0 (by omega) h o hout (fun _ hj => by omega)

private theorem readX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (x rest : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (x.length + 1)
      ⟨some (.inr .readX), (v, o),
        aStk M (fun _ => []) { h with inp := Converter.encFst x ++ false :: rest }⟩
      ⟨some (.inr .checkW1), (v, some false, o.2),
        aStk M (fun _ => []) { h with inp := rest, xStk := x.reverse ++ h.xStk }⟩ := by
  induction x generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
        AMHost.set]
  | cons b xs ih =>
      have hstep : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readX), (v, o),
            aStk M (fun _ => []) { h with inp := Converter.encFst (b :: xs) ++ false :: rest }⟩ =
          some ⟨some (.inr .readX), (v, some b, o.2),
            aStk M (fun _ => [])
              { h with inp := Converter.encFst xs ++ false :: rest, xStk := b :: h.xStk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
          AMHost.set]
      have hrec := ih { h with xStk := b :: h.xStk } (some b, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 xs.length, Nat.add_assoc] using Run.head hstep hrec

private theorem readW1_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w rest : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (w.length + 1)
      ⟨some (.inr .readW1), (v, o),
        aStk M (fun _ => []) { h with inp := Converter.encFst w ++ false :: rest }⟩
      ⟨some (.inr .checkW2), (v, some false, o.2),
        aStk M (fun _ => []) { h with inp := rest, w1Stk := w.reverse ++ h.w1Stk }⟩ := by
  induction w generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
        AMHost.set]
  | cons b ws ih =>
      have hstep : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW1), (v, o),
            aStk M (fun _ => []) { h with inp := Converter.encFst (b :: ws) ++ false :: rest }⟩ =
          some ⟨some (.inr .readW1), (v, some b, o.2),
            aStk M (fun _ => [])
              { h with inp := Converter.encFst ws ++ false :: rest, w1Stk := b :: h.w1Stk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
          AMHost.set]
      have hrec := ih { h with w1Stk := b :: h.w1Stk } (some b, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 ws.length, Nat.add_assoc] using Run.head hstep hrec

private theorem checkW1_cons_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w1 : List Bool) (ws : List (List Bool)) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (w1.length + 1)
      ⟨some (.inr .checkW1), (v, o),
        aStk M (fun _ => []) { h with inp := bitEncode (w1 :: ws) }⟩
      ⟨some (.inr .checkW2), (v, some false, o.2),
        aStk M (fun _ => []) { h with inp := bitEncode ws, w1Stk := w1.reverse ++ h.w1Stk }⟩ := by
  rw [bitEncode_list_listBool_cons]
  cases w1 with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
        AMHost.set]
  | cons b w1' =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .checkW1), (v, o),
            aStk M (fun _ => [])
              { h with inp := Converter.encFst (b :: w1') ++ false :: bitEncode ws }⟩ =
          some ⟨some (.inr .readW1), (v, some b, o.2),
            aStk M (fun _ => [])
              { h with
                inp := Converter.encFst w1' ++ false :: bitEncode ws,
                w1Stk := b :: h.w1Stk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
          AMHost.set]
      have h2 := readW1_run M eIn eOut d hd csP csQ hP hQ w1' (bitEncode ws)
        { h with w1Stk := b :: h.w1Stk } v (some b, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 w1'.length, Nat.add_assoc] using Run.head h1 h2

private theorem readW2_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w rest : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (w.length + 1)
      ⟨some (.inr .readW2), (v, o),
        aStk M (fun _ => []) { h with inp := Converter.encFst w ++ false :: rest }⟩
      ⟨some (.inr .checkEnd), (v, some false, o.2),
        aStk M (fun _ => []) { h with inp := rest, w2Stk := w.reverse ++ h.w2Stk }⟩ := by
  induction w generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
        AMHost.set]
  | cons b ws ih =>
      have hstep : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW2), (v, o),
            aStk M (fun _ => []) { h with inp := Converter.encFst (b :: ws) ++ false :: rest }⟩ =
          some ⟨some (.inr .readW2), (v, some b, o.2),
            aStk M (fun _ => [])
              { h with inp := Converter.encFst ws ++ false :: rest, w2Stk := b :: h.w2Stk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
          AMHost.set]
      have hrec := ih { h with w2Stk := b :: h.w2Stk } (some b, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 ws.length, Nat.add_assoc] using Run.head hstep hrec

private theorem checkW2_cons_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w2 : List Bool) (ws : List (List Bool)) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (w2.length + 1)
      ⟨some (.inr .checkW2), (v, o),
        aStk M (fun _ => []) { h with inp := bitEncode (w2 :: ws) }⟩
      ⟨some (.inr .checkEnd), (v, some false, o.2),
        aStk M (fun _ => []) { h with inp := bitEncode ws, w2Stk := w2.reverse ++ h.w2Stk }⟩ := by
  rw [bitEncode_list_listBool_cons]
  cases w2 with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
        AMHost.set]
  | cons b w2' =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .checkW2), (v, o),
            aStk M (fun _ => [])
              { h with inp := Converter.encFst (b :: w2') ++ false :: bitEncode ws }⟩ =
          some ⟨some (.inr .readW2), (v, some b, o.2),
            aStk M (fun _ => [])
              { h with
                inp := Converter.encFst w2' ++ false :: bitEncode ws,
                w2Stk := b :: h.w2Stk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, Converter.encFst, AMHost.get,
          AMHost.set]
      have h2 := readW2_run M eIn eOut d hd csP csQ hP hQ w2' (bitEncode ws)
        { h with w2Stk := b :: h.w2Stk } v (some b, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 w2'.length, Nat.add_assoc] using Run.head h1 h2

/-! #### Horner evaluation for `p` (`mStk`) and `q` (`qStk`) -/

private theorem hPMulCopy_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xs : List Bool) (b : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (xs.length + 1)
      ⟨some (.inr (.hPMulCopy j)), (v, o),
        aStk M (fun _ => []) { h with xStk := xs, mBuf := List.replicate b true }⟩
      ⟨some (.inr (.hPMulRest j)), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            xStk := [], xBuf := xs.reverse ++ h.xBuf,
            mBuf := List.replicate (xs.length + b) true }⟩ := by
  induction xs generalizing b h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMulCopy j)), (v, o),
            aStk M (fun _ => []) { h with xStk := c :: cs, mBuf := List.replicate b true }⟩ =
          some ⟨some (.inr (.hPMulCopy j)), (v, some c, o.2),
            aStk M (fun _ => [])
              { h with
                xStk := cs, xBuf := c :: h.xBuf,
                mBuf := List.replicate (b + 1) true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (b + 1) { h with xBuf := c :: h.xBuf } (some c, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc, show cs.length + (b + 1) = cs.length + 1 + b by
          omega] using Run.head h1 hrec

private theorem hPMulRest_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xb : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (xb.length + 1)
      ⟨some (.inr (.hPMulRest j)), (v, o), aStk M (fun _ => []) { h with xBuf := xb }⟩
      ⟨some (.inr (.hPMulPop j)), (v, none, o.2),
        aStk M (fun _ => []) { h with xBuf := [], xStk := xb.reverse ++ h.xStk }⟩ := by
  induction xb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMulRest j)), (v, o), aStk M (fun _ => []) { h with xBuf := c :: cs }⟩ =
          some ⟨some (.inr (.hPMulRest j)), (v, some c, o.2),
            aStk M (fun _ => []) { h with xBuf := cs, xStk := c :: h.xStk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have hrec := ih { h with xStk := c :: h.xStk } (some c, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec

private theorem hPMulPop_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (a b : ℕ) (h : AMHost) (hxB : h.xBuf = []) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (a * (2 * h.xStk.length + 3) + 1)
      ⟨some (.inr (.hPMulPop j)), (v, o),
        aStk M (fun _ => [])
          { h with mStk := List.replicate a true, mBuf := List.replicate b true }⟩
      ⟨some (.inr (.hPMove j)), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            mStk := [],
            mBuf := List.replicate (csP[j.1]'(hP.symm ▸ j.2) + a * h.xStk.length + b) true }⟩ := by
  induction a generalizing b o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero]
      refine Run.single ?_
      simp [amProg, TM2.stepAux, stepAux_pushN, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ a ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMulPop j)), (v, o),
            aStk M (fun _ => [])
              { h with mStk := List.replicate (a + 1) true, mBuf := List.replicate b true }⟩ =
          some ⟨some (.inr (.hPMulCopy j)), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with mStk := List.replicate a true, mBuf := List.replicate b true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have h2 := hPMulCopy_run M eIn eOut d hd csP csQ hP hQ j h.xStk b
        { h with mStk := List.replicate a true } v (some true, o.2)
      simp only [hxB, List.append_nil] at h2
      have h3 := hPMulRest_run M eIn eOut d hd csP csQ hP hQ j h.xStk.reverse
        { h with
          xStk := [], mStk := List.replicate a true,
          mBuf := List.replicate (h.xStk.length + b) true } v (none, o.2)
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
      have hst_eq0 : { h with
          xStk := h.xStk, xBuf := [], mStk := List.replicate a true,
          mBuf := List.replicate b true } =
          { h with mStk := List.replicate a true, mBuf := List.replicate b true } := by
        cases h; simp_all
      have hst_eq : { h with
          xStk := h.xStk, xBuf := [], mStk := List.replicate a true,
          mBuf := List.replicate (h.xStk.length + b) true } =
          { h with
            mStk := List.replicate a true,
            mBuf := List.replicate (h.xStk.length + b) true } := by
        cases h; simp_all
      rw [hst_eq0] at h2
      rw [hst_eq] at h3
      have h4 := ih (h.xStk.length + b) (none, o.2)
      have hcomb := (Run.head h1 (h2.trans h3)).trans h4
      have hsteps : (h.xStk.length + 1 + (h.xStk.length + 1) + 1) +
          (a * (2 * h.xStk.length + 3) + 1) = (a + 1) * (2 * h.xStk.length + 3) + 1 := by
        ring
      have hlen : csP[j.1]'(hP.symm ▸ j.2) + a * h.xStk.length + (h.xStk.length + b) =
          csP[j.1]'(hP.symm ▸ j.2) + (a + 1) * h.xStk.length + b := by
        ring
      simpa only [hsteps, hlen] using hcomb

private theorem hPMove_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (a b : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (b + 1)
      ⟨some (.inr (.hPMove j)), (v, o),
        aStk M (fun _ => [])
          { h with mStk := List.replicate a true, mBuf := List.replicate b true }⟩
      ⟨some (if hlt : j.1 + 1 < d then .inr (.hPMulPop ⟨j.1 + 1, hlt⟩)
          else .inr (.hQMulPop ⟨0, hd⟩)), (v, none, o.2),
        aStk M (fun _ => [])
          { h with mStk := List.replicate (b + a) true, mBuf := [] }⟩ := by
  induction b generalizing a o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ b ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMove j)), (v, o),
            aStk M (fun _ => [])
              { h with mStk := List.replicate a true, mBuf := List.replicate (b + 1) true }⟩ =
          some ⟨some (.inr (.hPMove j)), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with mStk := List.replicate (a + 1) true, mBuf := List.replicate b true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (a + 1) (some true, o.2)
      simpa only [show b + (a + 1) = b + 1 + a by omega, Nat.add_comm 1 b, Nat.add_assoc] using
        Run.head h1 hrec

private theorem hornerP_from_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (idx : ℕ) (hidx : idx < d) (acc : ℕ) (h : AMHost) (hxB : h.xBuf = []) (hmB : h.mBuf = [])
    (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (hornerSteps (csP.drop idx) acc h.xStk.length)
      ⟨some (.inr (.hPMulPop ⟨idx, hidx⟩)), (v, o),
        aStk M (fun _ => []) { h with mStk := List.replicate acc true }⟩
      ⟨some (.inr (.hQMulPop ⟨0, hd⟩)), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            mStk := List.replicate (hornerEval (csP.drop idx) acc h.xStk.length) true }⟩ := by
  induction hr : d - idx generalizing idx acc o with
  | zero => omega
  | succ r ih =>
      have hdrop : csP.drop idx = (csP[idx]'(hP.symm ▸ hidx)) :: csP.drop (idx + 1) :=
        List.drop_eq_getElem_cons (hP.symm ▸ hidx)
      rw [hdrop, hornerSteps, hornerEval]
      have h1 := hPMulPop_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩ acc 0 h hxB v o
      simp only [List.replicate_zero, Nat.add_zero] at h1
      have h1' : { h with mStk := List.replicate acc true, mBuf := [] } =
          { h with mStk := List.replicate acc true } := by cases h; simp_all
      rw [h1'] at h1
      have h2 := hPMove_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩ 0
        (csP[idx]'(hP.symm ▸ hidx) + acc * h.xStk.length) h v (none, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h2
      have h2' : { h with
            mStk := List.replicate (csP[idx]'(hP.symm ▸ hidx) + acc * h.xStk.length) true,
            mBuf := [] } =
          { h with
            mStk := List.replicate (acc * h.xStk.length + csP[idx]'(hP.symm ▸ hidx)) true } := by
        cases h; simp_all [Nat.add_comm]
      rw [h2'] at h2
      by_cases hnext : idx + 1 < d
      · simp only [hnext, ↓reduceDIte] at h2
        have h3 := ih (idx + 1) hnext (acc * h.xStk.length + csP[idx]'(hP.symm ▸ hidx)) (none, o.2)
          (by omega)
        have hcomb := (h1.trans h2).trans h3
        have hsteps : acc * (2 * h.xStk.length + 3) + 1 +
            (csP[idx]'(hP.symm ▸ hidx) + acc * h.xStk.length + 1) +
            hornerSteps (csP.drop (idx + 1)) (acc * h.xStk.length + csP[idx]'(hP.symm ▸ hidx))
              h.xStk.length =
            acc * (2 * h.xStk.length + 3) + 1 +
            (acc * h.xStk.length + csP[idx]'(hP.symm ▸ hidx) + 1) +
            hornerSteps (csP.drop (idx + 1)) (acc * h.xStk.length + csP[idx]'(hP.symm ▸ hidx))
              h.xStk.length := by omega
        simpa only [hsteps] using hcomb
      · simp only [hnext, ↓reduceDIte] at h2
        have hdrop_nil : csP.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop_nil, hornerSteps, hornerEval, Nat.add_zero]
        have hsteps : acc * (2 * h.xStk.length + 3) + 1 +
            (csP[idx]'(hP.symm ▸ hidx) + acc * h.xStk.length + 1) =
            acc * (2 * h.xStk.length + 3) + 1 +
            (acc * h.xStk.length + csP[idx]'(hP.symm ▸ hidx) + 1) := by omega
        simpa only [hsteps] using h1.trans h2

private theorem hQMulCopy_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xs : List Bool) (b : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (xs.length + 1)
      ⟨some (.inr (.hQMulCopy j)), (v, o),
        aStk M (fun _ => []) { h with xStk := xs, qBuf := List.replicate b true }⟩
      ⟨some (.inr (.hQMulRest j)), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            xStk := [], xBuf := xs.reverse ++ h.xBuf,
            qBuf := List.replicate (xs.length + b) true }⟩ := by
  induction xs generalizing b h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMulCopy j)), (v, o),
            aStk M (fun _ => []) { h with xStk := c :: cs, qBuf := List.replicate b true }⟩ =
          some ⟨some (.inr (.hQMulCopy j)), (v, some c, o.2),
            aStk M (fun _ => [])
              { h with
                xStk := cs, xBuf := c :: h.xBuf,
                qBuf := List.replicate (b + 1) true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (b + 1) { h with xBuf := c :: h.xBuf } (some c, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc, show cs.length + (b + 1) = cs.length + 1 + b by
          omega] using Run.head h1 hrec

private theorem hQMulRest_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xb : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (xb.length + 1)
      ⟨some (.inr (.hQMulRest j)), (v, o), aStk M (fun _ => []) { h with xBuf := xb }⟩
      ⟨some (.inr (.hQMulPop j)), (v, none, o.2),
        aStk M (fun _ => []) { h with xBuf := [], xStk := xb.reverse ++ h.xStk }⟩ := by
  induction xb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMulRest j)), (v, o), aStk M (fun _ => []) { h with xBuf := c :: cs }⟩ =
          some ⟨some (.inr (.hQMulRest j)), (v, some c, o.2),
            aStk M (fun _ => []) { h with xBuf := cs, xStk := c :: h.xStk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have hrec := ih { h with xStk := c :: h.xStk } (some c, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec

private theorem hQMulPop_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (a b : ℕ) (h : AMHost) (hxB : h.xBuf = []) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (a * (2 * h.xStk.length + 3) + 1)
      ⟨some (.inr (.hQMulPop j)), (v, o),
        aStk M (fun _ => [])
          { h with qStk := List.replicate a true, qBuf := List.replicate b true }⟩
      ⟨some (.inr (.hQMove j)), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            qStk := [],
            qBuf := List.replicate (csQ[j.1]'(hQ.symm ▸ j.2) + a * h.xStk.length + b) true }⟩ := by
  induction a generalizing b o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero]
      refine Run.single ?_
      simp [amProg, TM2.stepAux, stepAux_pushN, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ a ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMulPop j)), (v, o),
            aStk M (fun _ => [])
              { h with qStk := List.replicate (a + 1) true, qBuf := List.replicate b true }⟩ =
          some ⟨some (.inr (.hQMulCopy j)), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with qStk := List.replicate a true, qBuf := List.replicate b true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have h2 := hQMulCopy_run M eIn eOut d hd csP csQ hP hQ j h.xStk b
        { h with qStk := List.replicate a true } v (some true, o.2)
      simp only [hxB, List.append_nil] at h2
      have h3 := hQMulRest_run M eIn eOut d hd csP csQ hP hQ j h.xStk.reverse
        { h with
          xStk := [], qStk := List.replicate a true,
          qBuf := List.replicate (h.xStk.length + b) true } v (none, o.2)
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
      have hst_eq0 : { h with
          xStk := h.xStk, xBuf := [], qStk := List.replicate a true,
          qBuf := List.replicate b true } =
          { h with qStk := List.replicate a true, qBuf := List.replicate b true } := by
        cases h; simp_all
      have hst_eq : { h with
          xStk := h.xStk, xBuf := [], qStk := List.replicate a true,
          qBuf := List.replicate (h.xStk.length + b) true } =
          { h with
            qStk := List.replicate a true,
            qBuf := List.replicate (h.xStk.length + b) true } := by
        cases h; simp_all
      rw [hst_eq0] at h2
      rw [hst_eq] at h3
      have h4 := ih (h.xStk.length + b) (none, o.2)
      have hcomb := (Run.head h1 (h2.trans h3)).trans h4
      have hsteps : (h.xStk.length + 1 + (h.xStk.length + 1) + 1) +
          (a * (2 * h.xStk.length + 3) + 1) = (a + 1) * (2 * h.xStk.length + 3) + 1 := by
        ring
      have hlen : csQ[j.1]'(hQ.symm ▸ j.2) + a * h.xStk.length + (h.xStk.length + b) =
          csQ[j.1]'(hQ.symm ▸ j.2) + (a + 1) * h.xStk.length + b := by
        ring
      simpa only [hsteps, hlen] using hcomb

private theorem hQMove_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (a b : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (b + 1)
      ⟨some (.inr (.hQMove j)), (v, o),
        aStk M (fun _ => [])
          { h with qStk := List.replicate a true, qBuf := List.replicate b true }⟩
      ⟨some (if hlt : j.1 + 1 < d then .inr (.hQMulPop ⟨j.1 + 1, hlt⟩)
          else .inr .buildKS), (v, none, o.2),
        aStk M (fun _ => [])
          { h with qStk := List.replicate (b + a) true, qBuf := [] }⟩ := by
  induction b generalizing a o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ b ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMove j)), (v, o),
            aStk M (fun _ => [])
              { h with qStk := List.replicate a true, qBuf := List.replicate (b + 1) true }⟩ =
          some ⟨some (.inr (.hQMove j)), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with qStk := List.replicate (a + 1) true, qBuf := List.replicate b true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (a + 1) (some true, o.2)
      simpa only [show b + (a + 1) = b + 1 + a by omega, Nat.add_comm 1 b, Nat.add_assoc] using
        Run.head h1 hrec

private theorem hornerQ_from_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (idx : ℕ) (hidx : idx < d) (acc : ℕ) (h : AMHost) (hxB : h.xBuf = []) (hqB : h.qBuf = [])
    (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (hornerSteps (csQ.drop idx) acc h.xStk.length)
      ⟨some (.inr (.hQMulPop ⟨idx, hidx⟩)), (v, o),
        aStk M (fun _ => []) { h with qStk := List.replicate acc true }⟩
      ⟨some (.inr .buildKS), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            qStk := List.replicate (hornerEval (csQ.drop idx) acc h.xStk.length) true }⟩ := by
  induction hr : d - idx generalizing idx acc o with
  | zero => omega
  | succ r ih =>
      have hdrop : csQ.drop idx = (csQ[idx]'(hQ.symm ▸ hidx)) :: csQ.drop (idx + 1) :=
        List.drop_eq_getElem_cons (hQ.symm ▸ hidx)
      rw [hdrop, hornerSteps, hornerEval]
      have h1 := hQMulPop_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩ acc 0 h hxB v o
      simp only [List.replicate_zero, Nat.add_zero] at h1
      have h1' : { h with qStk := List.replicate acc true, qBuf := [] } =
          { h with qStk := List.replicate acc true } := by cases h; simp_all
      rw [h1'] at h1
      have h2 := hQMove_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩ 0
        (csQ[idx]'(hQ.symm ▸ hidx) + acc * h.xStk.length) h v (none, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h2
      have h2' : { h with
            qStk := List.replicate (csQ[idx]'(hQ.symm ▸ hidx) + acc * h.xStk.length) true,
            qBuf := [] } =
          { h with
            qStk := List.replicate (acc * h.xStk.length + csQ[idx]'(hQ.symm ▸ hidx)) true } := by
        cases h; simp_all [Nat.add_comm]
      rw [h2'] at h2
      by_cases hnext : idx + 1 < d
      · simp only [hnext, ↓reduceDIte] at h2
        have h3 := ih (idx + 1) hnext (acc * h.xStk.length + csQ[idx]'(hQ.symm ▸ hidx)) (none, o.2)
          (by omega)
        have hcomb := (h1.trans h2).trans h3
        have hsteps : acc * (2 * h.xStk.length + 3) + 1 +
            (csQ[idx]'(hQ.symm ▸ hidx) + acc * h.xStk.length + 1) +
            hornerSteps (csQ.drop (idx + 1)) (acc * h.xStk.length + csQ[idx]'(hQ.symm ▸ hidx))
              h.xStk.length =
            acc * (2 * h.xStk.length + 3) + 1 +
            (acc * h.xStk.length + csQ[idx]'(hQ.symm ▸ hidx) + 1) +
            hornerSteps (csQ.drop (idx + 1)) (acc * h.xStk.length + csQ[idx]'(hQ.symm ▸ hidx))
              h.xStk.length := by omega
        simpa only [hsteps] using hcomb
      · simp only [hnext, ↓reduceDIte] at h2
        have hdrop_nil : csQ.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop_nil, hornerSteps, hornerEval, Nat.add_zero]
        have hsteps : acc * (2 * h.xStk.length + 3) + 1 +
            (csQ[idx]'(hQ.symm ▸ hidx) + acc * h.xStk.length + 1) =
            acc * (2 * h.xStk.length + 3) + 1 +
            (acc * h.xStk.length + csQ[idx]'(hQ.symm ▸ hidx) + 1) := by omega
        simpa only [hsteps] using h1.trans h2

/-! #### `buildKS`, `restoreMInit`, and `splitU` -/

private theorem buildKS_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (m mb k s : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (m + 1)
      ⟨some (.inr .buildKS), (v, o),
        aStk M (fun _ => [])
          { h with
            mStk := List.replicate m true, mBuf := List.replicate mb true,
            kStk := List.replicate k true, sStk := List.replicate s true }⟩
      ⟨some (.inr .restoreMInit), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            mStk := [], mBuf := List.replicate (m + mb) true,
            kStk := List.replicate (156 * m + 13 + k) true,
            sStk := List.replicate (13 * m + 1 + s) true }⟩ := by
  induction m generalizing mb k s o with
  | zero =>
      refine Run.single ?_
      simp only [amProg, TM2.stepAux, stepAux_pushN, aStk, update_aStk_inr, AMHost.get, AMHost.set,
        List.replicate_zero, List.head?_nil, Option.isSome_none, cond, List.tail_nil,
        Nat.mul_zero, Nat.zero_add]
      rw [← List.replicate_add, ← List.replicate_add]
  | succ m ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .buildKS), (v, o),
            aStk M (fun _ => [])
              { h with
                mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true,
                kStk := List.replicate k true, sStk := List.replicate s true }⟩ =
          some ⟨some (.inr .buildKS), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with
                mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true,
                kStk := List.replicate (156 + k) true, sStk := List.replicate (13 + s) true }⟩ := by
        have hm_s : List.replicate (m + 1) true = true :: List.replicate m true :=
          List.replicate_succ
        have hmb_s : List.replicate (mb + 1) true = true :: List.replicate mb true :=
          List.replicate_succ
        rw [hm_s, hmb_s]
        simp only [TM2.step, amProg, TM2.stepAux, stepAux_pushN, aStk, update_aStk_inr, AMHost.get,
          AMHost.set, List.head?_cons, Option.isSome_some, cond, List.tail_cons]
        rw [← List.replicate_add, ← List.replicate_add]
      have hrec := ih (mb + 1) (156 + k) (13 + s) (some true, o.2)
      have hm1 : m + (mb + 1) = m + 1 + mb := by omega
      have hk1 : 156 * m + 13 + (156 + k) = 156 * (m + 1) + 13 + k := by omega
      have hs1 : 13 * m + 1 + (13 + s) = 13 * (m + 1) + 1 + s := by omega
      simpa only [hm1, hk1, hs1, Nat.add_comm 1 m, Nat.add_assoc] using Run.head h1 hrec

private theorem restoreMInit_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (mb m : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (mb + 1)
      ⟨some (.inr .restoreMInit), (v, o),
        aStk M (fun _ => [])
          { h with mStk := List.replicate m true, mBuf := List.replicate mb true }⟩
      ⟨some (.inr .splitUK), (v, none, o.2),
        aStk M (fun _ => []) { h with mStk := List.replicate (mb + m) true, mBuf := [] }⟩ := by
  induction mb generalizing m o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ mb ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreMInit), (v, o),
            aStk M (fun _ => [])
              { h with mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ =
          some ⟨some (.inr .restoreMInit), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (m + 1) (some true, o.2)
      simpa only [show mb + (m + 1) = mb + 1 + m by omega, Nat.add_comm 1 mb, Nat.add_assoc] using
        Run.head h1 hrec

private theorem splitUM_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (m mb : ℕ) (w2 : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (m + 1)
      ⟨some (.inr .splitUM), (v, o),
        aStk M (fun _ => [])
          { h with w2Stk := w2, mStk := List.replicate m true, mBuf := List.replicate mb true }⟩
      ⟨some (.inr .splitURestM), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            w2Stk := w2.drop m, uBuf := (takePad m w2).reverse ++ h.uBuf,
            mStk := [], mBuf := List.replicate (m + mb) true }⟩ := by
  induction m generalizing mb w2 h o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, takePad]
  | succ m ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .splitUM), (v, o),
            aStk M (fun _ => [])
              { h with
                w2Stk := w2, mStk := List.replicate (m + 1) true,
                mBuf := List.replicate mb true }⟩ =
          some ⟨some (.inr .splitUM), (v, w2.head?, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := w2.tail, uBuf := w2.head?.getD false :: h.uBuf,
                mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (mb + 1) w2.tail { h with uBuf := w2.head?.getD false :: h.uBuf }
        (w2.head?, o.2)
      have hcomb := Run.head h1 hrec
      have hdrop : w2.tail.drop m = w2.drop (m + 1) := by cases w2 <;> simp
      have hpad : (takePad m w2.tail).reverse ++ w2.head?.getD false :: h.uBuf =
          (takePad (m + 1) w2).reverse ++ h.uBuf := by
        cases w2 <;> simp [takePad, List.reverse_cons, List.append_assoc]
      have hm1 : m + (mb + 1) = m + 1 + mb := by omega
      simpa only [hdrop, hpad, hm1, Nat.add_comm 1 m, Nat.add_assoc] using hcomb

private theorem splitURestM_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (mb m : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (mb + 1)
      ⟨some (.inr .splitURestM), (v, o),
        aStk M (fun _ => [])
          { h with mStk := List.replicate m true, mBuf := List.replicate mb true }⟩
      ⟨some (.inr .splitUK), (v, none, o.2),
        aStk M (fun _ => []) { h with mStk := List.replicate (mb + m) true, mBuf := [] }⟩ := by
  induction mb generalizing m o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ mb ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .splitURestM), (v, o),
            aStk M (fun _ => [])
              { h with mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ =
          some ⟨some (.inr .splitURestM), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (m + 1) (some true, o.2)
      simpa only [show mb + (m + 1) = mb + 1 + m by omega, Nat.add_comm 1 mb, Nat.add_assoc] using
        Run.head h1 hrec

private theorem splitUK_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (k kb m : ℕ) (w2 : List Bool) (h : AMHost) (hmB : h.mBuf = []) (v : M.σ)
    (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (k * (2 * m + 3) + 1)
      ⟨some (.inr .splitUK), (v, o),
        aStk M (fun _ => [])
          { h with
            w2Stk := w2, mStk := List.replicate m true,
            kStk := List.replicate k true, kBuf := List.replicate kb true }⟩
      ⟨some (.inr .splitURestK), (v, none, o.2),
        aStk M (fun _ => [])
          { h with
            w2Stk := w2.drop (k * m), uBuf := (takePad (k * m) w2).reverse ++ h.uBuf,
            mStk := List.replicate m true, kStk := [], kBuf := List.replicate (k + kb) true }⟩ := by
  induction k generalizing kb w2 h o with
  | zero =>
      simp only [Nat.zero_mul, List.drop_zero, takePad, List.reverse_nil, List.nil_append,
        Nat.zero_add, List.replicate_zero]
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ k ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .splitUK), (v, o),
            aStk M (fun _ => [])
              { h with
                w2Stk := w2, mStk := List.replicate m true,
                kStk := List.replicate (k + 1) true, kBuf := List.replicate kb true }⟩ =
          some ⟨some (.inr .splitUM), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := w2, mStk := List.replicate m true,
                kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have h2 := splitUM_run M eIn eOut d hd csP csQ hP hQ m 0 w2
        { h with kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true }
        v (some true, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h2
      have hmB' : { h with
          w2Stk := w2, mStk := List.replicate m true, mBuf := [],
          kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true } =
          { h with
            w2Stk := w2, mStk := List.replicate m true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true } := by
        cases h; simp_all
      rw [hmB'] at h2
      have h3 := splitURestM_run M eIn eOut d hd csP csQ hP hQ m 0
        { h with
          w2Stk := w2.drop m, uBuf := (takePad m w2).reverse ++ h.uBuf,
          kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true }
        v (none, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h3
      have h4 := ih (kb + 1) (w2.drop m) { h with uBuf := (takePad m w2).reverse ++ h.uBuf } hmB
        (none, o.2)
      have hst_eq : { h with
          w2Stk := w2.drop m, uBuf := (takePad m w2).reverse ++ h.uBuf,
          mStk := List.replicate m true, mBuf := [], kStk := List.replicate k true,
          kBuf := List.replicate (kb + 1) true } =
          { h with
            w2Stk := w2.drop m, uBuf := (takePad m w2).reverse ++ h.uBuf,
            mStk := List.replicate m true, kStk := List.replicate k true,
            kBuf := List.replicate (kb + 1) true } := by
        cases h; simp_all
      rw [hst_eq] at h3
      have hcomb := (Run.head h1 (h2.trans h3)).trans h4
      have hdrop : (w2.drop m).drop (k * m) = w2.drop ((k + 1) * m) := by
        rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
      have hpad : (takePad (k * m) (w2.drop m)).reverse ++ ((takePad m w2).reverse ++ h.uBuf) =
          (takePad ((k + 1) * m) w2).reverse ++ h.uBuf := by
        rw [Nat.succ_mul, Nat.add_comm (k * m) m, takePad_add, List.reverse_append,
          List.append_assoc]
      have hsteps : (m + 1 + (m + 1) + 1) + (k * (2 * m + 3) + 1) =
          (k + 1) * (2 * m + 3) + 1 := by ring
      have hk1 : k + (kb + 1) = k + 1 + kb := by omega
      simpa only [hdrop, hpad, hsteps, hk1] using hcomb

private theorem splitURestK_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (kb k : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (kb + 1)
      ⟨some (.inr .splitURestK), (v, o),
        aStk M (fun _ => [])
          { h with kStk := List.replicate k true, kBuf := List.replicate kb true }⟩
      ⟨some (.inr .splitURev), (v, none, o.2),
        aStk M (fun _ => []) { h with kStk := List.replicate (kb + k) true, kBuf := [] }⟩ := by
  induction kb generalizing k o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ kb ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .splitURestK), (v, o),
            aStk M (fun _ => [])
              { h with kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true }⟩ =
          some ⟨some (.inr .splitURestK), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with kStk := List.replicate (k + 1) true, kBuf := List.replicate kb true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (k + 1) (some true, o.2)
      simpa only [show kb + (k + 1) = kb + 1 + k by omega, Nat.add_comm 1 kb, Nat.add_assoc] using
        Run.head h1 hrec

private theorem splitURev_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (ub : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (ub.length + 1)
      ⟨some (.inr .splitURev), (v, o), aStk M (fun _ => []) { h with uBuf := ub }⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2),
        aStk M (fun _ => []) { h with uBuf := [], uStk := ub.reverse ++ h.uStk }⟩ := by
  induction ub generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .splitURev), (v, o), aStk M (fun _ => []) { h with uBuf := c :: cs }⟩ =
          some ⟨some (.inr .splitURev), (v, some c, o.2),
            aStk M (fun _ => []) { h with uBuf := cs, uStk := c :: h.uStk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have hrec := ih { h with uStk := c :: h.uStk } (some c, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec
/-! #### Trial body: `readW`, `restQ`, `emitW`, `xorPop`, `emitR`, `emitX` -/

private theorem readW_ok_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (l : List Bool) (rem used : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool)
    (hle : (readDelim l).1.length ≤ rem) :
    ∃ steps ≤ 2 * (readDelim l).1.length + 2, ∃ o' : Option Bool × Bool,
      ARun M eIn eOut d hd csP csQ hP hQ steps
        ⟨some (.inr .readW), (v, o),
          aStk M (fun _ => [])
            { h with
              w2Stk := l, qStk := List.replicate rem true,
              qBuf := List.replicate used true }⟩
        ⟨some (.inr .restQ), (v, o'),
          aStk M (fun _ => [])
            { h with
              w2Stk := (readDelim l).2, wStk := (readDelim l).1.reverse ++ h.wStk,
              qStk := List.replicate (rem - (readDelim l).1.length) true,
              qBuf := List.replicate (used + (readDelim l).1.length) true }⟩ := by
  match l with
  | [] =>
      refine ⟨1, by simp [readDelim], (none, o.2), Run.single ?_⟩
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, readDelim]
  | false :: t =>
      refine ⟨1, by simp [readDelim], (some false, o.2), Run.single ?_⟩
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, readDelim]
  | [true] =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW), (v, o),
            aStk M (fun _ => [])
              { h with
                w2Stk := [true], qStk := List.replicate rem true,
                qBuf := List.replicate used true }⟩ =
          some ⟨some (.inr .readWBit), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := [], qStk := List.replicate rem true,
                qBuf := List.replicate used true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have h2 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readWBit), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := [], qStk := List.replicate rem true,
                qBuf := List.replicate used true }⟩ =
          some ⟨some (.inr .restQ), (v, none, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := [], qStk := List.replicate rem true,
                qBuf := List.replicate used true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      refine ⟨2, by simp [readDelim], (none, o.2), ?_⟩
      simpa only [readDelim, List.length_nil, Nat.sub_zero, Nat.add_zero, List.reverse_nil,
        List.nil_append] using
        Run.head h1 (Run.single (Option.some.inj (by simpa [TM2.step] using h2)))
  | true :: c :: t =>
      simp only [readDelim, List.length_cons] at hle ⊢
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW), (v, o),
            aStk M (fun _ => [])
              { h with
                w2Stk := true :: c :: t, qStk := List.replicate (rem' + 1) true,
                qBuf := List.replicate used true }⟩ =
          some ⟨some (.inr .readWBit), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := c :: t, qStk := List.replicate (rem' + 1) true,
                qBuf := List.replicate used true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have h2 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readWBit), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := c :: t, qStk := List.replicate (rem' + 1) true,
                qBuf := List.replicate used true }⟩ =
          some ⟨some (.inr .readW), (v, some true, c),
            aStk M (fun _ => [])
              { h with
                w2Stk := t, wStk := c :: h.wStk, qStk := List.replicate rem' true,
                qBuf := List.replicate (used + 1) true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      obtain ⟨s', hs', o', hrec⟩ := readW_ok_run M eIn eOut d hd csP csQ hP hQ t rem' (used + 1)
        { h with wStk := c :: h.wStk } v (some true, c) (by omega)
      refine ⟨s' + 2, by omega, o', ?_⟩
      have hcomb := Run.head h1 (Run.head h2 hrec)
      have hsub : rem' - (readDelim t).1.length = rem' + 1 - ((readDelim t).1.length + 1) := by
        omega
      have hadd : used + 1 + (readDelim t).1.length = used + ((readDelim t).1.length + 1) := by
        omega
      have hst : 1 + (1 + s') = s' + 2 := by omega
      simpa only [hsub, hadd, hst, List.reverse_cons, List.append_assoc, List.singleton_append]
        using hcomb
termination_by l.length

private theorem readW_fail_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (l : List Bool) (rem used : ℕ) (h : AMHost) (hout : h.out = []) (v : M.σ)
    (o : Option Bool × Bool) (hgt : rem < (readDelim l).1.length) :
    ∃ steps ≤ 2 * rem + 2 +
        ({ h with
          w2Stk := l, qStk := List.replicate rem true,
          qBuf := List.replicate used true } : AMHost).cleanLen + 18,
      ARun M eIn eOut d hd csP csQ hP hQ steps
        ⟨some (.inr .readW), (v, o),
          aStk M (fun _ => [])
            { h with
              w2Stk := l, qStk := List.replicate rem true,
              qBuf := List.replicate used true }⟩
        ⟨none, (v, none, false), aStk M (fun _ => []) { out := [false] }⟩ := by
  match l with
  | [] => simp [readDelim] at hgt
  | false :: _ => simp [readDelim] at hgt
  | [true] => simp [readDelim] at hgt
  | true :: c :: t =>
      simp only [readDelim, List.length_cons] at hgt
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW), (v, o),
            aStk M (fun _ => [])
              { h with
                w2Stk := true :: c :: t, qStk := List.replicate rem true,
                qBuf := List.replicate used true }⟩ =
          some ⟨some (.inr .readWBit), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with
                w2Stk := c :: t, qStk := List.replicate rem true,
                qBuf := List.replicate used true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      cases rem with
      | zero =>
          have h2 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .readWBit), (v, some true, o.2),
                aStk M (fun _ => [])
                  { h with w2Stk := c :: t, qStk := [], qBuf := List.replicate used true }⟩ =
              some ⟨some (.inr (.clean false 0)), (v, none, c),
                aStk M (fun _ => [])
                  { h with w2Stk := t, qStk := [], qBuf := List.replicate used true }⟩ := by
            simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
          have h3 := clean_all_run M eIn eOut d hd csP csQ hP hQ false
            { h with w2Stk := t, qStk := [], qBuf := List.replicate used true } hout v (none, c)
          have hcl : ({ h with
              w2Stk := t, qStk := [],
              qBuf := List.replicate used true } : AMHost).cleanLen ≤
              ({ h with
              w2Stk := true :: c :: t, qStk := List.replicate 0 true,
              qBuf := List.replicate used true } : AMHost).cleanLen := by
            simp only [AMHost.cleanLen_eq, List.length_cons, List.length_replicate, List.length_nil]
            omega
          exact ⟨_, by omega, Run.head h1 (Run.head h2 h3)⟩
      | succ rem' =>
          have h2 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .readWBit), (v, some true, o.2),
                aStk M (fun _ => [])
                  { h with
                    w2Stk := c :: t, qStk := List.replicate (rem' + 1) true,
                    qBuf := List.replicate used true }⟩ =
              some ⟨some (.inr .readW), (v, some true, c),
                aStk M (fun _ => [])
                  { h with
                    w2Stk := t, wStk := c :: h.wStk, qStk := List.replicate rem' true,
                    qBuf := List.replicate (used + 1) true }⟩ := by
            simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
              List.replicate_succ]
          obtain ⟨s', hs', hrec⟩ := readW_fail_run M eIn eOut d hd csP csQ hP hQ t rem' (used + 1)
            { h with wStk := c :: h.wStk } hout v (some true, c) (by omega)
          simp only [AMHost.cleanLen_eq, List.length_cons, List.length_replicate] at hs'
          refine ⟨_, ?_, Run.head h1 (Run.head h2 hrec)⟩
          simp only [AMHost.cleanLen_eq, List.length_cons, List.length_replicate]
          omega
termination_by l.length

private theorem restQ_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (qb q : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (qb + 1)
      ⟨some (.inr .restQ), (v, o),
        aStk M (fun _ => [])
          { h with qStk := List.replicate q true, qBuf := List.replicate qb true }⟩
      ⟨some (.inr .emitW), (v, none, o.2),
        aStk M (fun _ => []) { h with qStk := List.replicate (qb + q) true, qBuf := [] }⟩ := by
  induction qb generalizing q o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ qb ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restQ), (v, o),
            aStk M (fun _ => [])
              { h with qStk := List.replicate q true, qBuf := List.replicate (qb + 1) true }⟩ =
          some ⟨some (.inr .restQ), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with qStk := List.replicate (q + 1) true, qBuf := List.replicate qb true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (q + 1) (some true, o.2)
      simpa only [show qb + (q + 1) = qb + 1 + q by omega, Nat.add_comm 1 qb, Nat.add_assoc] using
        Run.head h1 hrec

private theorem emitW_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (ws : List Bool) (acc : List (M.Γ M.k₀)) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (ws.length + 1)
      ⟨some (.inr .emitW), (v, o),
        aStk M (Function.update (fun _ => []) M.k₀ acc) { h with wStk := ws }⟩
      ⟨some (.inr .xorPop), (v, none, o.2),
        aStk M (Function.update (fun _ => []) M.k₀
          (eIn false :: (Converter.encSnd ws.reverse).map eIn ++ acc))
          { h with wStk := [] }⟩ := by
  induction ws generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inl, update_aStk_inr, AMHost.get,
        AMHost.set, Converter.encSnd]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .emitW), (v, o),
            aStk M (Function.update (fun _ => []) M.k₀ acc) { h with wStk := c :: cs }⟩ =
          some ⟨some (.inr .emitW), (v, some c, o.2),
            aStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn c :: eIn false :: acc))
              { h with wStk := cs }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inl, update_aStk_inr, AMHost.get,
          AMHost.set]
      have hrec := ih (eIn true :: eIn c :: eIn false :: acc) (some c, o.2)
      have hacc : eIn false :: (Converter.encSnd cs.reverse).map eIn ++
          (eIn true :: eIn c :: eIn false :: acc) =
          eIn false :: (Converter.encSnd (c :: cs).reverse).map eIn ++ acc := by
        simp [Converter.encSnd, List.reverse_cons, List.flatMap_append, List.map_append,
          List.append_assoc]
      rw [hacc] at hrec
      simpa only [List.length_cons, Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec

private theorem xorPop_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (m mb : ℕ) (S : ∀ k, List (M.Γ k)) (w1 u : List Bool) (h : AMHost) (v : M.σ)
    (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (m + 1)
      ⟨some (.inr .xorPop), (v, o),
        aStk M S
          { h with
            w1Stk := w1, uStk := u, mStk := List.replicate m true,
            mBuf := List.replicate mb true }⟩
      ⟨some (.inr .restoreM), (v, none, false),
        aStk M S
          { h with
            w1Stk := w1.drop m, uStk := u.drop m,
            uBuf := (takePad m u).reverse ++ h.uBuf,
            rStk := (xorList (takePad m w1) (takePad m u)).reverse ++ h.rStk,
            mStk := [], mBuf := List.replicate (m + mb) true }⟩ := by
  induction m generalizing mb w1 u h o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, takePad,
        xorList]
  | succ m ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .xorPop), (v, o),
            aStk M S
              { h with
                w1Stk := w1, uStk := u, mStk := List.replicate (m + 1) true,
                mBuf := List.replicate mb true }⟩ =
          some ⟨some (.inr .xorPop), (v, w1.head?, u.head?.getD false),
            aStk M S
              { h with
                w1Stk := w1.tail, uStk := u.tail,
                uBuf := u.head?.getD false :: h.uBuf,
                rStk := xor (w1.head?.getD false) (u.head?.getD false) :: h.rStk,
                mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (mb + 1) w1.tail u.tail
        { h with
          uBuf := u.head?.getD false :: h.uBuf,
          rStk := xor (w1.head?.getD false) (u.head?.getD false) :: h.rStk }
        (w1.head?, u.head?.getD false)
      have hdw1 : w1.tail.drop m = w1.drop (m + 1) := by cases w1 <;> simp
      have hdu : u.tail.drop m = u.drop (m + 1) := by cases u <;> simp
      have hpu : (takePad m u.tail).reverse ++ u.head?.getD false :: h.uBuf =
          (takePad (m + 1) u).reverse ++ h.uBuf := by
        cases u <;> simp [takePad, List.reverse_cons, List.append_assoc]
      have hxr : (xorList (takePad m w1.tail) (takePad m u.tail)).reverse ++
          xor (w1.head?.getD false) (u.head?.getD false) :: h.rStk =
          (xorList (takePad (m + 1) w1) (takePad (m + 1) u)).reverse ++ h.rStk := by
        cases w1 <;> cases u <;> simp [takePad, xorList, List.reverse_cons, List.append_assoc]
      have hm1 : m + (mb + 1) = m + 1 + mb := by omega
      simpa only [hdw1, hdu, hpu, hxr, hm1, Nat.add_comm 1 m, Nat.add_assoc] using Run.head h1 hrec

private theorem restoreM_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (mb m : ℕ) (S : ∀ k, List (M.Γ k)) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (mb + 1)
      ⟨some (.inr .restoreM), (v, o),
        aStk M S { h with mStk := List.replicate m true, mBuf := List.replicate mb true }⟩
      ⟨some (.inr .emitR), (v, none, o.2),
        aStk M S { h with mStk := List.replicate (mb + m) true, mBuf := [] }⟩ := by
  induction mb generalizing m o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ mb ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreM), (v, o),
            aStk M S
              { h with mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ =
          some ⟨some (.inr .restoreM), (v, some true, o.2),
            aStk M S
              { h with mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (m + 1) (some true, o.2)
      simpa only [show mb + (m + 1) = mb + 1 + m by omega, Nat.add_comm 1 mb, Nat.add_assoc] using
        Run.head h1 hrec

private theorem emitR_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (rs : List Bool) (acc : List (M.Γ M.k₀)) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (rs.length + 1)
      ⟨some (.inr .emitR), (v, o),
        aStk M (Function.update (fun _ => []) M.k₀ acc) { h with rStk := rs }⟩
      ⟨some (.inr .emitX), (v, none, o.2),
        aStk M (Function.update (fun _ => []) M.k₀
          (eIn false :: (Converter.encFst rs.reverse).map eIn ++ acc))
          { h with rStk := [] }⟩ := by
  induction rs generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inl, update_aStk_inr, AMHost.get,
        AMHost.set, Converter.encFst]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .emitR), (v, o),
            aStk M (Function.update (fun _ => []) M.k₀ acc) { h with rStk := c :: cs }⟩ =
          some ⟨some (.inr .emitR), (v, some c, o.2),
            aStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn true :: eIn true :: eIn c :: eIn true :: eIn false :: acc))
              { h with rStk := cs }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inl, update_aStk_inr, AMHost.get,
          AMHost.set]
      have hrec := ih (eIn true :: eIn true :: eIn true :: eIn c :: eIn true :: eIn false :: acc)
        (some c, o.2)
      have hacc : eIn false :: (Converter.encFst cs.reverse).map eIn ++
          (eIn true :: eIn true :: eIn true :: eIn c :: eIn true :: eIn false :: acc) =
          eIn false :: (Converter.encFst (c :: cs).reverse).map eIn ++ acc := by
        simp [Converter.encFst, List.reverse_cons, List.flatMap_append, List.map_append,
          List.append_assoc]
      rw [hacc] at hrec
      simpa only [List.length_cons, Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec

private theorem emitX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (xs : List Bool) (acc : List (M.Γ M.k₀)) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (xs.length + 1)
      ⟨some (.inr .emitX), (v, o),
        aStk M (Function.update (fun _ => []) M.k₀ acc) { h with xStk := xs }⟩
      ⟨some (.inr .restoreX), (v, none, o.2),
        aStk M (Function.update (fun _ => []) M.k₀
          ((Converter.encFst xs.reverse).map eIn ++ acc))
          { h with xStk := [], xBuf := xs.reverse ++ h.xBuf }⟩ := by
  induction xs generalizing acc h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inl, update_aStk_inr, AMHost.get,
        AMHost.set, Converter.encFst]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .emitX), (v, o),
            aStk M (Function.update (fun _ => []) M.k₀ acc) { h with xStk := c :: cs }⟩ =
          some ⟨some (.inr .emitX), (v, some c, o.2),
            aStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn true :: eIn true :: eIn c :: eIn true :: eIn false :: acc))
              { h with xStk := cs, xBuf := c :: h.xBuf }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inl, update_aStk_inr, AMHost.get,
          AMHost.set]
      have hrec := ih (eIn true :: eIn true :: eIn true :: eIn c :: eIn true :: eIn false :: acc)
        { h with xBuf := c :: h.xBuf } (some c, o.2)
      have hacc : (Converter.encFst cs.reverse).map eIn ++
          (eIn true :: eIn true :: eIn true :: eIn c :: eIn true :: eIn false :: acc) =
          (Converter.encFst (c :: cs).reverse).map eIn ++ acc := by
        simp [Converter.encFst, List.reverse_cons, List.flatMap_append, List.map_append,
          List.append_assoc]
      rw [hacc] at hrec
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec

private theorem restoreX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (xb : List Bool) (S : ∀ k, List (M.Γ k)) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (xb.length + 1)
      ⟨some (.inr .restoreX), (v, o), aStk M S { h with xBuf := xb }⟩
      ⟨some (.inl M.main), (v, none, false),
        aStk M S { h with xBuf := [], xStk := xb.reverse ++ h.xStk }⟩ := by
  induction xb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreX), (v, o), aStk M S { h with xBuf := c :: cs }⟩ =
          some ⟨some (.inr .restoreX), (v, some c, o.2),
            aStk M S { h with xBuf := cs, xStk := c :: h.xStk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have hrec := ih { h with xStk := c :: h.xStk } (some c, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec

/-! #### `trialLoop`, `restoreK`, `restoreU`, `cmpMaj`, `drainYes`, and `shiftLoop` -/

private theorem trialLoop_run {R : List Bool × List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (x : List Bool) (m b k kb yes no : ℕ) (w1 u ws : List Bool) (h : AMHost)
    (hout : h.out = []) (hx : h.xStk = x.reverse) (hxB : h.xBuf = []) (hwS : h.wStk = [])
    (hrS : h.rStk = []) (hmB : h.mBuf = []) (hqB : h.qBuf = [])
    (o : Option Bool × Bool) :
    let M := hR.tm
    let eIn := hR.inputAlphabet.symm
    let eOut := hR.outputAlphabet
    let T := hR.time.eval (6 * x.length + 6 * m + 3 * b + 2)
    let perTrial := 4 * b + 4 * m + 2 * x.length + 14 + T
    let h0 : AMHost := { h with
      w1Stk := w1, w2Stk := ws, uStk := u,
      mStk := List.replicate m true, qStk := List.replicate b true,
      kStk := List.replicate k true, kBuf := List.replicate kb true,
      yesStk := List.replicate yes true, noStk := List.replicate no true }
    match amTrialTally R x m b k w1 u ws yes no with
    | none =>
        ∃ steps ≤ k * perTrial + h0.cleanLen + 25,
          ARun M eIn eOut d hd csP csQ hP hQ steps
            ⟨some (.inr .trialLoop), (M.initialState, o), aStk M (fun _ => []) h0⟩
            ⟨none, (M.initialState, none, false), aStk M (fun _ => []) { out := [false] }⟩
    | some (y', n', ws') =>
        ws'.length ≤ ws.length ∧
        ∃ steps ≤ k * perTrial + 1,
          ARun M eIn eOut d hd csP csQ hP hQ steps
            ⟨some (.inr .trialLoop), (M.initialState, o), aStk M (fun _ => []) h0⟩
            ⟨some (.inr .restoreK), (M.initialState, none, false),
              aStk M (fun _ => [])
                { h with
                  w1Stk := w1.drop (k * m), w2Stk := ws', uStk := u.drop (k * m),
                  uBuf := (takePad (k * m) u).reverse ++ h.uBuf,
                  mStk := List.replicate m true, qStk := List.replicate b true,
                  kStk := [], kBuf := List.replicate (k + kb) true,
                  yesStk := List.replicate y' true, noStk := List.replicate n' true }⟩ := by
  induction k generalizing kb yes no w1 u ws h o with
  | zero =>
      intro M eIn eOut T perTrial h0
      simp only [amTrialTally, Nat.zero_mul, List.drop_zero, takePad, List.reverse_nil,
        List.nil_append, Nat.zero_add]
      refine ⟨le_rfl, 1, by omega, Run.single ?_⟩
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, h0]
  | succ k ih =>
      intro M eIn eOut T perTrial h0
      have hstep1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .trialLoop), (M.initialState, o), aStk M (fun _ => []) h0⟩ =
          some ⟨some (.inr .readW), (M.initialState, some true, o.2),
            aStk M (fun _ => [])
              { h with
                w1Stk := w1, w2Stk := ws, uStk := u,
                mStk := List.replicate m true, qStk := List.replicate b true,
                kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
                yesStk := List.replicate yes true, noStk := List.replicate no true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, h0,
          List.replicate_succ]
      simp only [amTrialTally]
      set rw := readDelim ws with hrw
      by_cases hlen : b < rw.1.length
      · simp only [hlen, ↓reduceIte]
        obtain ⟨sFail, hsFail, hFail⟩ := readW_fail_run M eIn eOut d hd csP csQ hP hQ ws b 0
          { h with
            w1Stk := w1, uStk := u, mStk := List.replicate m true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true }
          hout M.initialState (some true, o.2) (by rw [← hrw]; exact hlen)
        have hqB_eq : { h with
            w1Stk := w1, w2Stk := ws, uStk := u,
            mStk := List.replicate m true, qStk := List.replicate b true, qBuf := [],
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } =
            { h with
              w1Stk := w1, w2Stk := ws, uStk := u,
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
              yesStk := List.replicate yes true, noStk := List.replicate no true } := by
          cases h; simp_all
        simp only [List.replicate_zero] at hFail hsFail
        rw [hqB_eq] at hFail hsFail
        have hcl : ({ h with
            w1Stk := w1, w2Stk := ws, uStk := u,
            mStk := List.replicate m true, qStk := List.replicate b true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true,
            noStk := List.replicate no true } : AMHost).cleanLen =
            h0.cleanLen := by
          simp only [AMHost.cleanLen_eq, h0, List.length_replicate]
          omega
        refine ⟨sFail + 1, ?_, Run.head hstep1 hFail⟩
        dsimp only [perTrial]
        rw [Nat.succ_mul]
        omega
      · simp only [hlen, ↓reduceIte]
        obtain ⟨sRead, hsRead, o1, hRead⟩ := readW_ok_run M eIn eOut d hd csP csQ hP hQ ws b 0
          { h with
            w1Stk := w1, uStk := u, mStk := List.replicate m true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true }
          M.initialState (some true, o.2) (by rw [← hrw]; omega)
        simp only [List.replicate_zero, Nat.zero_add, ← hrw, hwS, List.append_nil] at hRead hsRead
        have hqB_eq : { h with
            w1Stk := w1, w2Stk := ws, uStk := u, wStk := [],
            mStk := List.replicate m true, qStk := List.replicate b true, qBuf := [],
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } =
            { h with
              w1Stk := w1, w2Stk := ws, uStk := u,
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
              yesStk := List.replicate yes true, noStk := List.replicate no true } := by
          cases h; simp_all
        rw [hqB_eq] at hRead
        have hRestQ := restQ_run M eIn eOut d hd csP csQ hP hQ rw.1.length (b - rw.1.length)
          { h with
            w1Stk := w1, w2Stk := rw.2, uStk := u, wStk := rw.1.reverse,
            mStk := List.replicate m true, kStk := List.replicate k true,
            kBuf := List.replicate (kb + 1) true, yesStk := List.replicate yes true,
            noStk := List.replicate no true } M.initialState o1
        have hqsum : rw.1.length + (b - rw.1.length) = b := by omega
        rw [hqsum] at hRestQ
        have hqB_eq2 : { h with
            w1Stk := w1, w2Stk := rw.2, uStk := u, wStk := rw.1.reverse,
            mStk := List.replicate m true, qStk := List.replicate b true, qBuf := [],
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } =
            { h with
              w1Stk := w1, w2Stk := rw.2, uStk := u, wStk := rw.1.reverse,
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
              yesStk := List.replicate yes true, noStk := List.replicate no true } := by
          cases h; simp_all
        rw [hqB_eq2] at hRestQ
        have hEmitW := emitW_run M eIn eOut d hd csP csQ hP hQ rw.1.reverse []
          { h with
            w1Stk := w1, w2Stk := rw.2, uStk := u,
            mStk := List.replicate m true, qStk := List.replicate b true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true }
          M.initialState (none, o1.2)
        have hupd0 : Function.update (fun j : M.K => ([] : List (M.Γ j))) M.k₀ [] =
            fun _ => [] :=
          Function.update_eq_self M.k₀ (fun j : M.K => ([] : List (M.Γ j)))
        simp only [hupd0, List.length_reverse, List.reverse_reverse, List.append_nil] at hEmitW
        have hwS_eq : { h with
            w1Stk := w1, w2Stk := rw.2, uStk := u, wStk := [],
            mStk := List.replicate m true, qStk := List.replicate b true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } =
            { h with
              w1Stk := w1, w2Stk := rw.2, uStk := u,
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
              yesStk := List.replicate yes true, noStk := List.replicate no true } := by
          cases h; simp_all
        rw [hwS_eq] at hEmitW
        set S1 : ∀ j, List (M.Γ j) :=
          Function.update (fun _ => []) M.k₀ (eIn false :: (Converter.encSnd rw.1).map eIn)
        have hXor := xorPop_run M eIn eOut d hd csP csQ hP hQ m 0 S1 w1 u
          { h with
            w2Stk := rw.2, qStk := List.replicate b true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true }
          M.initialState (none, o1.2)
        simp only [List.replicate_zero, Nat.add_zero, hrS, List.append_nil] at hXor
        have hmB_eq : { h with
            w1Stk := w1, w2Stk := rw.2, uStk := u, rStk := [],
            mStk := List.replicate m true, mBuf := [], qStk := List.replicate b true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } =
            { h with
              w1Stk := w1, w2Stk := rw.2, uStk := u,
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
              yesStk := List.replicate yes true, noStk := List.replicate no true } := by
          cases h; simp_all
        rw [hmB_eq] at hXor
        set r := xorList (takePad m w1) (takePad m u)
        have hRestM := restoreM_run M eIn eOut d hd csP csQ hP hQ m 0 S1
          { h with
            w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
            uBuf := (takePad m u).reverse ++ h.uBuf, rStk := r.reverse,
            qStk := List.replicate b true, kStk := List.replicate k true,
            kBuf := List.replicate (kb + 1) true, yesStk := List.replicate yes true,
            noStk := List.replicate no true } M.initialState (none, false)
        simp only [List.replicate_zero, Nat.add_zero] at hRestM
        have hmB_eq2 : { h with
            w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
            uBuf := (takePad m u).reverse ++ h.uBuf, rStk := r.reverse,
            mStk := List.replicate m true, mBuf := [], qStk := List.replicate b true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } =
            { h with
              w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
              uBuf := (takePad m u).reverse ++ h.uBuf, rStk := r.reverse,
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
              yesStk := List.replicate yes true, noStk := List.replicate no true } := by
          cases h; simp_all
        rw [hmB_eq2] at hRestM
        have hEmitR := emitR_run M eIn eOut d hd csP csQ hP hQ r.reverse
          (eIn false :: (Converter.encSnd rw.1).map eIn)
          { h with
            w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
            uBuf := (takePad m u).reverse ++ h.uBuf, mStk := List.replicate m true,
            qStk := List.replicate b true, kStk := List.replicate k true,
            kBuf := List.replicate (kb + 1) true, yesStk := List.replicate yes true,
            noStk := List.replicate no true } M.initialState (none, false)
        have hlen_r : r.length = m := by
          dsimp only [r]
          rw [length_xorList (by rw [length_takePad, length_takePad]), length_takePad]
        simp only [List.length_reverse, List.reverse_reverse, hlen_r] at hEmitR
        have hrS_eq : { h with
            w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
            uBuf := (takePad m u).reverse ++ h.uBuf, rStk := [],
            mStk := List.replicate m true, qStk := List.replicate b true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } =
            { h with
              w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
              uBuf := (takePad m u).reverse ++ h.uBuf, mStk := List.replicate m true,
              qStk := List.replicate b true, kStk := List.replicate k true,
              kBuf := List.replicate (kb + 1) true, yesStk := List.replicate yes true,
              noStk := List.replicate no true } := by
          cases h; simp_all
        rw [hrS_eq] at hEmitR
        set hMid : AMHost := { h with
          w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
          uBuf := (takePad m u).reverse ++ h.uBuf, mStk := List.replicate m true,
          qStk := List.replicate b true, kStk := List.replicate k true,
          kBuf := List.replicate (kb + 1) true, yesStk := List.replicate yes true,
          noStk := List.replicate no true }
        have hEmitX := emitX_run M eIn eOut d hd csP csQ hP hQ x.reverse
          (eIn false :: (Converter.encFst r).map eIn ++
            (eIn false :: (Converter.encSnd rw.1).map eIn))
          hMid M.initialState (none, false)
        simp only [List.length_reverse, List.reverse_reverse] at hEmitX
        have hx_eq : { hMid with xStk := x.reverse } = hMid := by
          dsimp only [hMid]; cases h; simp_all
        have hxB_mid : hMid.xBuf = [] := hxB
        rw [hx_eq, hxB_mid, List.append_nil] at hEmitX
        have hRestX := restoreX_run M eIn eOut d hd csP csQ hP hQ x
          (Function.update (fun _ => []) M.k₀
            ((Converter.encFst x).map eIn ++
              (eIn false :: (Converter.encFst r).map eIn ++
                (eIn false :: (Converter.encSnd rw.1).map eIn))))
          { hMid with xStk := [] } M.initialState (none, false)
        simp only [List.append_nil] at hRestX
        have hMid_rest : { hMid with xStk := x.reverse, xBuf := [] } = hMid := by
          dsimp only [hMid]; cases h; simp_all
        rw [hMid_rest] at hRestX
        have hsub_in : ((Converter.encFst x).map eIn ++
            (eIn false :: (Converter.encFst r).map eIn ++
              (eIn false :: (Converter.encSnd rw.1).map eIn))) =
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
              (x, r, rw.1)).map eIn := by
          change _ = (bitEncode (x, r, rw.1)).map eIn
          rw [bitEncode_triple_listBool]
          simp [List.map_append]
        rw [hsub_in] at hEmitX hRestX
        obtain ⟨⟨sSub, hSubRun⟩, hsSub_le⟩ := hR.outputsFun (x, r, rw.1)
        have hSubEmb := run_embA M eIn eOut d hd csP csQ hP hQ hMid hSubRun
        have hinit_eq : embA M d hMid
            (initList M (((BitstringEncoding.toEncoding
              (α := List Bool × List Bool × List Bool)).encode (x, r, rw.1)).map eIn)) =
            ⟨some (.inl M.main), (M.initialState, none, false),
              aStk M (Function.update (fun _ => []) M.k₀
                (((BitstringEncoding.toEncoding
                  (α := List Bool × List Bool × List Bool)).encode (x, r, rw.1)).map eIn))
                hMid⟩ := by
          unfold embA initList labA
          congr 1; funext j; rcases j with j | j
          · by_cases hj : j = M.k₀
            · subst hj; simp [aStk]
            · simp [aStk, hj]
          · simp [aStk]
        have hhalt_eq : embA M d hMid
            (haltList M (((BitstringEncoding.toEncoding (α := Bool)).encode
              (R (x, r, rw.1))).map hR.outputAlphabet.symm)) =
            ⟨some (.inr .readSubOut), (M.initialState, none, false),
              aStk M (Function.update (fun _ => []) M.k₁
                [hR.outputAlphabet.symm (R (x, r, rw.1))]) hMid⟩ := by
          unfold embA haltList labA
          congr 1; funext j; rcases j with j | j
          · by_cases hj : j = M.k₁
            · subst hj
              have hbe : (BitstringEncoding.toEncoding (α := Bool)).encode (R (x, r, rw.1)) =
                  [R (x, r, rw.1)] := rfl
              simp [aStk, hbe]
            · simp [aStk, hj]
          · simp [aStk]
        change ARun M eIn eOut d hd csP csQ hP hQ sSub
          (embA M d hMid (initList M (((BitstringEncoding.toEncoding
            (α := List Bool × List Bool × List Bool)).encode (x, r, rw.1)).map eIn)))
          (embA M d hMid (haltList M (((BitstringEncoding.toEncoding (α := Bool)).encode
            (R (x, r, rw.1))).map hR.outputAlphabet.symm))) at hSubEmb
        rw [hinit_eq, hhalt_eq] at hSubEmb
        have hlen_in : ((BitstringEncoding.toEncoding
            (α := List Bool × List Bool × List Bool)).encode (x, r, rw.1)).length ≤
            6 * x.length + 6 * m + 3 * b + 2 := by
          change (bitEncode (x, r, rw.1)).length ≤ _
          rw [bitEncode_triple_listBool, List.length_append, List.length_cons, List.length_append,
            List.length_cons]
          have h1 : (Converter.encFst x).length = 6 * x.length := by
            simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
              List.map_const', List.sum_replicate, smul_eq_mul]; omega
          have h2 : (Converter.encFst r).length = 6 * r.length := by
            simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
              List.map_const', List.sum_replicate, smul_eq_mul]; omega
          have h3 : (Converter.encSnd rw.1).length = 3 * rw.1.length := by
            simp only [Converter.encSnd, List.length_flatMap, List.length_cons, List.length_nil,
              List.map_const', List.sum_replicate, smul_eq_mul]; omega
          omega
        have hsSub_bd : sSub ≤ T :=
          hsSub_le.trans (TM2Composition.eval_mono hR.time hlen_in)
        have hpre : ARun M eIn eOut d hd csP csQ hP hQ
            (sRead + 1 + (rw.1.length + 1) + (rw.1.length + 1) + (m + 1) + (m + 1) + (m + 1) +
              (x.length + 1) + (x.length + 1) + sSub)
            ⟨some (.inr .trialLoop), (M.initialState, o), aStk M (fun _ => []) h0⟩
            ⟨some (.inr .readSubOut), (M.initialState, none, false),
              aStk M (Function.update (fun _ => []) M.k₁
                [hR.outputAlphabet.symm (R (x, r, rw.1))]) hMid⟩ :=
          ((((((((Run.head hstep1 hRead).trans hRestQ).trans hEmitW).trans hXor).trans
            hRestM).trans hEmitR).trans hEmitX).trans hRestX).trans hSubEmb
        have hws_le : rw.2.length ≤ ws.length := length_readDelim_snd_le ws
        have hStepOut : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
            ⟨some (.inr .readSubOut), (M.initialState, none, false),
              aStk M (Function.update (fun _ => []) M.k₁
                [hR.outputAlphabet.symm (R (x, r, rw.1))]) hMid⟩ =
            some ⟨some (.inr .trialLoop), (M.initialState, some (R (x, r, rw.1)), false),
              aStk M (fun _ => [])
                (if R (x, r, rw.1) = true then
                  { hMid with yesStk := List.replicate (yes + 1) true }
                else
                  { hMid with noStk := List.replicate (no + 1) true })⟩ := by
          cases hRv : R (x, r, rw.1) <;>
            simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inl, update_aStk_inr,
              AMHost.get, AMHost.set, eOut, hMid, List.replicate_succ]
        split_ifs with hRv
        · simp only [hRv, ↓reduceIte] at hpre hStepOut
          have hrec := ih (kb + 1) (yes + 1) no (w1.drop m) (u.drop m) rw.2
            { h with uBuf := (takePad m u).reverse ++ h.uBuf } hout hx hxB hwS hrS hmB hqB
            (some true, false)
          dsimp only at hrec
          have hdw1 : (w1.drop m).drop (k * m) = w1.drop ((k + 1) * m) := by
            rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
          have hdu : (u.drop m).drop (k * m) = u.drop ((k + 1) * m) := by
            rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
          have hpu : (takePad (k * m) (u.drop m)).reverse ++ ((takePad m u).reverse ++ h.uBuf) =
              (takePad ((k + 1) * m) u).reverse ++ h.uBuf := by
            rw [Nat.succ_mul, Nat.add_comm (k * m) m, takePad_add, List.reverse_append,
              List.append_assoc]
          have hk1 : k + (kb + 1) = k + 1 + kb := by omega
          cases ht : amTrialTally R x m b k (w1.drop m) (u.drop m) rw.2 (yes + 1) no with
          | none =>
              rw [ht] at hrec
              obtain ⟨sRec, hsRec, hRecRun⟩ := hrec
              have hcl_rec : ({ h with
                  w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
                  uBuf := (takePad m u).reverse ++ h.uBuf, mStk := List.replicate m true,
                  qStk := List.replicate b true, kStk := List.replicate k true,
                  kBuf := List.replicate (kb + 1) true, yesStk := List.replicate (yes + 1) true,
                  noStk := List.replicate no true } : AMHost).cleanLen ≤
                  h0.cleanLen + m + 1 := by
                simp only [AMHost.cleanLen_eq, h0, List.length_drop, List.length_append,
                  List.length_reverse, length_takePad, List.length_replicate]
                omega
              refine ⟨_, ?_, hpre.trans (Run.head hStepOut hRecRun)⟩
              dsimp only [perTrial, T] at hsRec hsSub_bd ⊢
              rw [Nat.succ_mul]
              omega
          | some res =>
              rcases res with ⟨y', n', ws'⟩
              rw [ht] at hrec
              obtain ⟨hws'_le, sRec, hsRec, hRecRun⟩ := hrec
              have htot := hpre.trans (Run.head hStepOut hRecRun)
              refine ⟨hws'_le.trans hws_le, _, ?_,
                by simpa only [hdw1, hdu, hpu, hk1] using htot⟩
              dsimp only [perTrial, T] at hsRec hsSub_bd ⊢
              rw [Nat.succ_mul]
              omega
        · have hRvF : R (x, r, rw.1) = false := Bool.eq_false_iff.mpr hRv
          simp only [hRvF, Bool.false_eq_true, ↓reduceIte] at hpre hStepOut
          have hrec := ih (kb + 1) yes (no + 1) (w1.drop m) (u.drop m) rw.2
            { h with uBuf := (takePad m u).reverse ++ h.uBuf } hout hx hxB hwS hrS hmB hqB
            (some false, false)
          dsimp only at hrec
          have hdw1 : (w1.drop m).drop (k * m) = w1.drop ((k + 1) * m) := by
            rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
          have hdu : (u.drop m).drop (k * m) = u.drop ((k + 1) * m) := by
            rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
          have hpu : (takePad (k * m) (u.drop m)).reverse ++ ((takePad m u).reverse ++ h.uBuf) =
              (takePad ((k + 1) * m) u).reverse ++ h.uBuf := by
            rw [Nat.succ_mul, Nat.add_comm (k * m) m, takePad_add, List.reverse_append,
              List.append_assoc]
          have hk1 : k + (kb + 1) = k + 1 + kb := by omega
          cases ht : amTrialTally R x m b k (w1.drop m) (u.drop m) rw.2 yes (no + 1) with
          | none =>
              rw [ht] at hrec
              obtain ⟨sRec, hsRec, hRecRun⟩ := hrec
              have hcl_rec : ({ h with
                  w1Stk := w1.drop m, w2Stk := rw.2, uStk := u.drop m,
                  uBuf := (takePad m u).reverse ++ h.uBuf, mStk := List.replicate m true,
                  qStk := List.replicate b true, kStk := List.replicate k true,
                  kBuf := List.replicate (kb + 1) true, yesStk := List.replicate yes true,
                  noStk := List.replicate (no + 1) true } : AMHost).cleanLen ≤
                  h0.cleanLen + m + 1 := by
                simp only [AMHost.cleanLen_eq, h0, List.length_drop, List.length_append,
                  List.length_reverse, length_takePad, List.length_replicate]
                omega
              refine ⟨_, ?_, hpre.trans (Run.head hStepOut hRecRun)⟩
              dsimp only [perTrial, T] at hsRec hsSub_bd ⊢
              rw [Nat.succ_mul]
              omega
          | some res =>
              rcases res with ⟨y', n', ws'⟩
              rw [ht] at hrec
              obtain ⟨hws'_le, sRec, hsRec, hRecRun⟩ := hrec
              have htot := hpre.trans (Run.head hStepOut hRecRun)
              refine ⟨hws'_le.trans hws_le, _, ?_,
                by simpa only [hdw1, hdu, hpu, hk1] using htot⟩
              dsimp only [perTrial, T] at hsRec hsSub_bd ⊢
              rw [Nat.succ_mul]
              omega

private theorem restoreK_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (kb k : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (kb + 1)
      ⟨some (.inr .restoreK), (v, o),
        aStk M (fun _ => [])
          { h with kStk := List.replicate k true, kBuf := List.replicate kb true }⟩
      ⟨some (.inr .restoreU), (v, none, o.2),
        aStk M (fun _ => []) { h with kStk := List.replicate (kb + k) true, kBuf := [] }⟩ := by
  induction kb generalizing k o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ kb ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreK), (v, o),
            aStk M (fun _ => [])
              { h with kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true }⟩ =
          some ⟨some (.inr .restoreK), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with kStk := List.replicate (k + 1) true, kBuf := List.replicate kb true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih (k + 1) (some true, o.2)
      simpa only [show kb + (k + 1) = kb + 1 + k by omega, Nat.add_comm 1 kb, Nat.add_assoc] using
        Run.head h1 hrec

private theorem restoreU_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (ub : List Bool) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (ub.length + 1)
      ⟨some (.inr .restoreU), (v, o), aStk M (fun _ => []) { h with uBuf := ub }⟩
      ⟨some (.inr .cmpMaj), (v, none, o.2),
        aStk M (fun _ => []) { h with uBuf := [], uStk := ub.reverse ++ h.uStk }⟩ := by
  induction ub generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | cons c cs ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreU), (v, o), aStk M (fun _ => []) { h with uBuf := c :: cs }⟩ =
          some ⟨some (.inr .restoreU), (v, some c, o.2),
            aStk M (fun _ => []) { h with uBuf := cs, uStk := c :: h.uStk }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have hrec := ih { h with uStk := c :: h.uStk } (some c, o.2)
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 cs.length, Nat.add_assoc] using Run.head h1 hrec

private theorem drainYes_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (y : ℕ) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (y + 1)
      ⟨some (.inr .drainYes), (v, o),
        aStk M (fun _ => []) { h with yesStk := List.replicate y true }⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2),
        aStk M (fun _ => []) { h with yesStk := [] }⟩ := by
  induction y generalizing o with
  | zero =>
      refine Run.single ?_
      simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
  | succ y ih =>
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .drainYes), (v, o),
            aStk M (fun _ => []) { h with yesStk := List.replicate (y + 1) true }⟩ =
          some ⟨some (.inr .drainYes), (v, some true, o.2),
            aStk M (fun _ => []) { h with yesStk := List.replicate y true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      simpa only [Nat.add_comm 1 y, Nat.add_assoc] using Run.head h1 (ih (some true, o.2))

private theorem cmpMaj_gt_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (y n : ℕ) (hgt : n < y) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (y + 1)
      ⟨some (.inr .cmpMaj), (v, o),
        aStk M (fun _ => [])
          { h with yesStk := List.replicate y true, noStk := List.replicate n true }⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2),
        aStk M (fun _ => []) { h with yesStk := [], noStk := [] }⟩ := by
  induction n generalizing y o with
  | zero =>
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .cmpMaj), (v, o),
            aStk M (fun _ => [])
              { h with yesStk := List.replicate (y' + 1) true, noStk := [] }⟩ =
          some ⟨some (.inr .drainYes), (v, some true, o.2),
            aStk M (fun _ => []) { h with yesStk := List.replicate y' true, noStk := [] }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have h2 := drainYes_run M eIn eOut d hd csP csQ hP hQ y' { h with noStk := [] } v
        (some true, o.2)
      simpa only [List.replicate_zero, Nat.add_comm 1 y', Nat.add_assoc] using Run.head h1 h2
  | succ n ih =>
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .cmpMaj), (v, o),
            aStk M (fun _ => [])
              { h with
                yesStk := List.replicate (y' + 1) true,
                noStk := List.replicate (n + 1) true }⟩ =
          some ⟨some (.inr .cmpMaj), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with yesStk := List.replicate y' true, noStk := List.replicate n true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih y' (by omega) (some true, o.2)
      simpa only [Nat.add_comm 1 y', Nat.add_assoc] using Run.head h1 hrec

private theorem cmpMaj_le_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (y n : ℕ) (hle : y ≤ n) (h : AMHost) (v : M.σ) (o : Option Bool × Bool) :
    ARun M eIn eOut d hd csP csQ hP hQ (y + 1)
      ⟨some (.inr .cmpMaj), (v, o),
        aStk M (fun _ => [])
          { h with yesStk := List.replicate y true, noStk := List.replicate n true }⟩
      ⟨some (.inr (.clean false 0)), (v, none, o.2),
        aStk M (fun _ => [])
          { h with yesStk := [], noStk := List.replicate (n - y - 1) true }⟩ := by
  induction y generalizing n o with
  | zero =>
      cases n with
      | zero =>
          refine Run.single ?_
          simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      | succ n =>
          refine Run.single ?_
          simp [amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
            List.replicate_succ]
  | succ y ih =>
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .cmpMaj), (v, o),
            aStk M (fun _ => [])
              { h with
                yesStk := List.replicate (y + 1) true,
                noStk := List.replicate (n' + 1) true }⟩ =
          some ⟨some (.inr .cmpMaj), (v, some true, o.2),
            aStk M (fun _ => [])
              { h with yesStk := List.replicate y true, noStk := List.replicate n' true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set,
          List.replicate_succ]
      have hrec := ih n' (by omega) (some true, o.2)
      have hsub : n' - y - 1 = n' + 1 - (y + 1) - 1 := by omega
      simpa only [hsub, Nat.add_comm 1 y, Nat.add_assoc] using Run.head h1 hrec

private theorem shiftLoop_run {R : List Bool × List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (x : List Bool) (m b k s : ℕ) (w1 u ws : List Bool) (hu_len : u.length = k * m)
    (o : Option Bool × Bool) :
    let M := hR.tm
    let eIn := hR.inputAlphabet.symm
    let eOut := hR.outputAlphabet
    let T := hR.time.eval (6 * x.length + 6 * m + 3 * b + 2)
    let perTrial := 4 * b + 4 * m + 2 * x.length + 14 + T
    let perShift := k * perTrial + 2 * k + k * m + 5
    let h0 : AMHost := {
      xStk := x.reverse, w1Stk := w1, w2Stk := ws, uStk := u,
      mStk := List.replicate m true, qStk := List.replicate b true,
      kStk := List.replicate k true, sStk := List.replicate s true }
    ∃ steps ≤ s * perShift + h0.cleanLen + 30,
      ARun M eIn eOut d hd csP csQ hP hQ steps
        ⟨some (.inr .shiftLoop), (M.initialState, o), aStk M (fun _ => []) h0⟩
        ⟨none, (M.initialState, none, false),
          aStk M (fun _ => []) { out := [amShiftEval R x m b k s w1 u ws] }⟩ := by
  induction s generalizing w1 ws o with
  | zero =>
      intro M eIn eOut T perTrial perShift h0
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .shiftLoop), (M.initialState, o), aStk M (fun _ => []) h0⟩ =
          some ⟨some (.inr (.clean true 0)), (M.initialState, none, o.2),
            aStk M (fun _ => []) h0⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, h0]
      have h2 := clean_all_run M eIn eOut d hd csP csQ hP hQ true h0 rfl M.initialState (none, o.2)
      exact ⟨_, by omega, Run.head h1 h2⟩
  | succ s ih =>
      intro M eIn eOut T perTrial perShift h0
      have h1 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .shiftLoop), (M.initialState, o), aStk M (fun _ => []) h0⟩ =
          some ⟨some (.inr .trialLoop), (M.initialState, some true, o.2),
            aStk M (fun _ => []) { h0 with sStk := List.replicate s true }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set, h0,
          List.replicate_succ]
      have hTrial := trialLoop_run hR d hd csP csQ hP hQ x m b k 0 0 0 w1 u ws
        { xStk := x.reverse, sStk := List.replicate s true } rfl rfl rfl rfl rfl rfl rfl
        (some true, o.2)
      dsimp only at hTrial
      simp only [List.replicate_zero] at hTrial
      simp only [amShiftEval]
      cases ht : amTrialTally R x m b k w1 u ws 0 0 with
      | none =>
          rw [ht] at hTrial
          obtain ⟨sT, hsT, hTRun⟩ := hTrial
          have hcl : ({
              xStk := x.reverse, w1Stk := w1, w2Stk := ws, uStk := u,
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, kBuf := [], sStk := List.replicate s true,
              yesStk := [], noStk := [] } : AMHost).cleanLen ≤ h0.cleanLen := by
            simp only [AMHost.cleanLen_eq, h0, List.length_replicate, List.length_nil]
            omega
          refine ⟨_, ?_, Run.head h1 hTRun⟩
          dsimp only [perShift, perTrial, T] at hsT ⊢
          rw [Nat.succ_mul]
          omega
      | some res =>
          rcases res with ⟨yes, no, ws'⟩
          rw [ht] at hTrial
          obtain ⟨hws'_le, sT, hsT, hTRun⟩ := hTrial
          have hsum := (amTrialTally_le_card_exists R x m b k w1 u ws 0 0 yes no ws' ht).1
          have hudrop : u.drop (k * m) = [] := List.drop_eq_nil_of_le (by omega)
          have hupad : takePad (k * m) u = u := takePad_eq_self hu_len
          simp only [hudrop, hupad, List.append_nil, Nat.add_zero] at hTRun
          have hRestK := restoreK_run M eIn eOut d hd csP csQ hP hQ k 0
            {
              xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := ws', uBuf := u.reverse,
              mStk := List.replicate m true, qStk := List.replicate b true,
              sStk := List.replicate s true, yesStk := List.replicate yes true,
              noStk := List.replicate no true } M.initialState (none, false)
          simp only [List.replicate_zero, Nat.add_zero] at hRestK
          have hRestU := restoreU_run M eIn eOut d hd csP csQ hP hQ u.reverse
            {
              xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := ws',
              mStk := List.replicate m true, qStk := List.replicate b true,
              kStk := List.replicate k true, sStk := List.replicate s true,
              yesStk := List.replicate yes true, noStk := List.replicate no true }
            M.initialState (none, false)
          simp only [List.length_reverse, List.reverse_reverse, List.append_nil, hu_len] at hRestU
          dsimp only
          split_ifs with hgt
          · have hCmp := cmpMaj_gt_run M eIn eOut d hd csP csQ hP hQ yes no hgt
              {
                xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := ws', uStk := u,
                mStk := List.replicate m true, qStk := List.replicate b true,
                kStk := List.replicate k true, sStk := List.replicate s true }
              M.initialState (none, false)
            obtain ⟨sRec, hsRec, hRecRun⟩ := ih (w1.drop (k * m)) ws' (none, false)
            have hcl : ({
                xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := ws', uStk := u,
                mStk := List.replicate m true, qStk := List.replicate b true,
                kStk := List.replicate k true, sStk := List.replicate s true } : AMHost).cleanLen ≤
                h0.cleanLen := by
              simp only [AMHost.cleanLen_eq, h0, List.length_drop, List.length_replicate,
                List.length_nil]
              omega
            refine ⟨_, ?_, (((Run.head h1 hTRun).trans hRestK).trans hRestU).trans
              (hCmp.trans hRecRun)⟩
            dsimp only [perShift, perTrial, T] at hsT hsRec ⊢
            rw [Nat.succ_mul]
            omega
          · have hCmp := cmpMaj_le_run M eIn eOut d hd csP csQ hP hQ yes no (by omega)
              {
                xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := ws', uStk := u,
                mStk := List.replicate m true, qStk := List.replicate b true,
                kStk := List.replicate k true, sStk := List.replicate s true }
              M.initialState (none, false)
            have hCln := clean_all_run M eIn eOut d hd csP csQ hP hQ false
              {
                xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := ws', uStk := u,
                mStk := List.replicate m true, qStk := List.replicate b true,
                kStk := List.replicate k true, sStk := List.replicate s true,
                noStk := List.replicate (no - yes - 1) true } rfl M.initialState (none, false)
            have hcl : ({
                xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := ws', uStk := u,
                mStk := List.replicate m true, qStk := List.replicate b true,
                kStk := List.replicate k true, sStk := List.replicate s true,
                noStk := List.replicate (no - yes - 1) true } : AMHost).cleanLen ≤
                h0.cleanLen + (no - yes) := by
              simp only [AMHost.cleanLen_eq, h0, List.length_drop, List.length_replicate,
                List.length_nil]
              omega
            refine ⟨_, ?_, (((Run.head h1 hTRun).trans hRestK).trans hRestU).trans
              (hCmp.trans hCln)⟩
            dsimp only [perShift, perTrial, T] at hsT ⊢
            rw [Nat.succ_mul]
            omega

/-! #### Full machine run and polynomial time bound -/

private noncomputable def amTimePoly (p q QP QQ Tsub : Polynomial ℕ) : Polynomial ℕ :=
  let sP := Polynomial.C 13 * p + Polynomial.C 1
  let kP := Polynomial.C 156 * p + Polynomial.C 13
  let tComp := Tsub.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 6 * p +
    Polynomial.C 3 * q + Polynomial.C 2)
  let perTrial := Polynomial.C 4 * q + Polynomial.C 4 * p + Polynomial.C 2 * Polynomial.X +
    Polynomial.C 14 + tComp
  let perShift := kP * perTrial + Polynomial.C 2 * kP + kP * p + Polynomial.C 5
  Polynomial.C 12 * Polynomial.X + QP + QQ + sP * perShift +
    Polynomial.C 4 * (kP * p) + Polynomial.C 5 * kP + Polynomial.C 4 * p +
    q + sP + Polynomial.C 120

private theorem amTM_full_run (p q : Polynomial ℕ)
    {R : List Bool × List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (QP QQ : Polynomial ℕ)
    (d : ℕ) (hd : 0 < d) (hdP : p.natDegree < d) (hdQ : q.natDegree < d)
    (hQP : ∀ n, hornerSteps (hornerCoeffsLen d p) 0 n ≤ QP.eval n)
    (hQQ : ∀ n, hornerSteps (hornerCoeffsLen d q) 0 n ≤ QQ.eval n)
    (x : List Bool) (ws : List (List Bool)) :
    let csP := hornerCoeffsLen d p
    let csQ := hornerCoeffsLen d q
    have hP : csP.length = d := by simp [csP, hornerCoeffsLen]
    have hQ : csQ.length = d := by simp [csQ, hornerCoeffsLen]
    let N := ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
      (x, ws)).length
    ∃ steps ≤ (amTimePoly p q QP QQ hR.time).eval N,
      ARun hR.tm hR.inputAlphabet.symm hR.outputAlphabet d hd csP csQ hP hQ steps
        (initList (amTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet d hd csP csQ hP hQ)
          ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, ws)))
        (haltList (amTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet d hd csP csQ hP hQ)
          [amVerifier p q R (x, ws)]) := by
  intro csP csQ hP hQ N
  let M := hR.tm
  let eIn := hR.inputAlphabet.symm
  let eOut := hR.outputAlphabet
  have henc_in : (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
      (x, ws) = Converter.encFst x ++ false :: bitEncode ws :=
    bitEncode_pair_listBool_list x ws
  have hN_eq : N = 6 * x.length + 1 + (bitEncode ws).length := by
    change ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
      (x, ws)).length = _
    rw [henc_in, List.length_append, List.length_cons]
    simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have hxN : x.length ≤ N := by omega
  have hinit : initList (amTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet d hd csP csQ hP hQ)
      ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, ws)) =
      ⟨some (.inr .readX), (M.initialState, none, false),
        aStk M (fun _ => []) { inp := Converter.encFst x ++ false :: bitEncode ws }⟩ := by
    unfold initList; rw [henc_in]; congr 1; funext j
    rcases j with j | j
    · simp [amTM, aStk]
    · cases j
      · simp [amTM, aStk, AMHost.get]; rfl
      all_goals simp [amTM, aStk, AMHost.get]
  have hhalt : ∀ res : Bool,
      haltList (amTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet d hd csP csQ hP hQ) [res] =
      ⟨none, (M.initialState, none, false), aStk M (fun _ => []) { out := [res] }⟩ := by
    intro res; unfold haltList; congr 1; funext j
    rcases j with j | j
    · simp [amTM, aStk]
    · cases j
      · simp [amTM, aStk, AMHost.get]
      · simp [amTM, aStk, AMHost.get]; rfl
      all_goals simp [amTM, aStk, AMHost.get]
  have hpoly_ge_base : 12 * N + 120 ≤ (amTimePoly p q QP QQ hR.time).eval N := by
    simp only [amTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    omega
  rw [hinit]
  have h1 := readX_run M eIn eOut d hd csP csQ hP hQ x (bitEncode ws) {} M.initialState
    (none, false)
  simp only [List.append_nil] at h1
  cases ws with
  | nil =>
      have h2 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .checkW1), (M.initialState, some false, false),
            aStk M (fun _ => []) { inp := [], xStk := x.reverse }⟩ =
          some ⟨some (.inr (.clean false 0)), (M.initialState, none, false),
            aStk M (fun _ => []) { inp := [], xStk := x.reverse }⟩ := by
        simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
      have h3 := clean_all_run M eIn eOut d hd csP csQ hP hQ false
        { inp := [], xStk := x.reverse } rfl M.initialState (none, false)
      simp only [amVerifier, hhalt]
      refine ⟨_, ?_, h1.trans (Run.head h2 h3)⟩
      simp only [AMHost.cleanLen_eq, List.length_nil, List.length_reverse]
      omega
  | cons w1 ws1 =>
      have hlen_w1 : (Converter.encFst w1).length = 6 * w1.length := by
        simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
          List.map_const', List.sum_replicate, smul_eq_mul]
        omega
      have hw1_bd : w1.length ≤ N := by
        rw [hN_eq, bitEncode_list_listBool_cons, List.length_append, List.length_cons, hlen_w1]
        omega
      have h2 := checkW1_cons_run M eIn eOut d hd csP csQ hP hQ w1 ws1
        { xStk := x.reverse } M.initialState (some false, false)
      simp only [List.append_nil] at h2
      cases ws1 with
      | nil =>
          have h3 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .checkW2), (M.initialState, some false, false),
                aStk M (fun _ => []) { inp := [], xStk := x.reverse, w1Stk := w1.reverse }⟩ =
              some ⟨some (.inr (.clean false 0)), (M.initialState, none, false),
                aStk M (fun _ => []) { inp := [], xStk := x.reverse, w1Stk := w1.reverse }⟩ := by
            simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
          have h4 := clean_all_run M eIn eOut d hd csP csQ hP hQ false
            { inp := [], xStk := x.reverse, w1Stk := w1.reverse } rfl M.initialState (none, false)
          simp only [amVerifier, hhalt]
          refine ⟨_, ?_, (h1.trans h2).trans (Run.head h3 h4)⟩
          simp only [AMHost.cleanLen_eq, List.length_nil, List.length_reverse]
          omega
      | cons w2 ws2 =>
          have hlen_w2 : (Converter.encFst w2).length = 6 * w2.length := by
            simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
              List.map_const', List.sum_replicate, smul_eq_mul]
            omega
          have hw2_bd : w2.length ≤ N := by
            rw [hN_eq, bitEncode_list_listBool_cons, bitEncode_list_listBool_cons,
              List.length_append, List.length_cons, List.length_append, List.length_cons,
              hlen_w1, hlen_w2]
            omega
          have h3 := checkW2_cons_run M eIn eOut d hd csP csQ hP hQ w2 ws2
            { xStk := x.reverse, w1Stk := w1.reverse } M.initialState (some false, false)
          simp only [List.append_nil] at h3
          cases ws2 with
          | nil =>
              have h4 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
                  ⟨some (.inr .checkEnd), (M.initialState, some false, false),
                    aStk M (fun _ => [])
                      {
                        inp := [], xStk := x.reverse, w1Stk := w1.reverse,
                        w2Stk := w2.reverse }⟩ =
                  some ⟨some (.inr (.hPMulPop ⟨0, hd⟩)), (M.initialState, none, false),
                    aStk M (fun _ => [])
                      {
                        inp := [], xStk := x.reverse, w1Stk := w1.reverse,
                        w2Stk := w2.reverse }⟩ := by
                simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
              have h5 := hornerP_from_run M eIn eOut d hd csP csQ hP hQ 0 hd 0
                { xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse } rfl rfl
                M.initialState (none, false)
              simp only [List.drop_zero, List.length_reverse, List.replicate_zero] at h5
              set m := p.eval x.length
              rw [show hornerEval csP 0 x.length = m from hornerEval_coeffsLen hdP x.length] at h5
              have h6 := hornerQ_from_run M eIn eOut d hd csP csQ hP hQ 0 hd 0
                {
                  xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse,
                  mStk := List.replicate m true } rfl rfl M.initialState (none, false)
              simp only [List.drop_zero, List.length_reverse, List.replicate_zero] at h6
              set b := q.eval x.length
              rw [show hornerEval csQ 0 x.length = b from hornerEval_coeffsLen hdQ x.length] at h6
              have h7 := buildKS_run M eIn eOut d hd csP csQ hP hQ m 0 0 0
                {
                  xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse,
                  qStk := List.replicate b true } M.initialState (none, false)
              simp only [Nat.add_zero, List.replicate_zero] at h7
              have h8 := restoreMInit_run M eIn eOut d hd csP csQ hP hQ m 0
                {
                  xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse,
                  qStk := List.replicate b true, kStk := List.replicate (156 * m + 13) true,
                  sStk := List.replicate (13 * m + 1) true } M.initialState (none, false)
              simp only [Nat.add_zero, List.replicate_zero] at h8
              have h9 := splitUK_run M eIn eOut d hd csP csQ hP hQ (156 * m + 13) 0 m w2.reverse
                {
                  xStk := x.reverse, w1Stk := w1.reverse, qStk := List.replicate b true,
                  sStk := List.replicate (13 * m + 1) true } rfl M.initialState (none, false)
              simp only [Nat.add_zero, List.replicate_zero, List.append_nil] at h9
              have h10 := splitURestK_run M eIn eOut d hd csP csQ hP hQ (156 * m + 13) 0
                {
                  xStk := x.reverse, w1Stk := w1.reverse,
                  w2Stk := w2.reverse.drop ((156 * m + 13) * m),
                  uBuf := (takePad ((156 * m + 13) * m) w2.reverse).reverse,
                  mStk := List.replicate m true, qStk := List.replicate b true,
                  sStk := List.replicate (13 * m + 1) true } M.initialState (none, false)
              simp only [Nat.add_zero, List.replicate_zero] at h10
              have h11 := splitURev_run M eIn eOut d hd csP csQ hP hQ
                (takePad ((156 * m + 13) * m) w2.reverse).reverse
                {
                  xStk := x.reverse, w1Stk := w1.reverse,
                  w2Stk := w2.reverse.drop ((156 * m + 13) * m),
                  mStk := List.replicate m true, qStk := List.replicate b true,
                  kStk := List.replicate (156 * m + 13) true,
                  sStk := List.replicate (13 * m + 1) true } M.initialState (none, false)
              simp only [List.length_reverse, List.reverse_reverse, length_takePad,
                List.append_nil] at h11
              obtain ⟨sLoop, hsLoop, h12⟩ := shiftLoop_run hR d hd csP csQ hP hQ x m b
                (156 * m + 13) (13 * m + 1) w1.reverse (takePad ((156 * m + 13) * m) w2.reverse)
                (w2.reverse.drop ((156 * m + 13) * m)) (length_takePad _ _) (none, false)
              have hfull := ((((((((((h1.trans h2).trans h3).trans (Run.head h4 h5)).trans
                h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12)
              simp only [amVerifier, hhalt]
              refine ⟨_, ?_, hfull⟩
              have hmN : m ≤ p.eval N := TM2Composition.eval_mono p hxN
              have hbN : b ≤ q.eval N := TM2Composition.eval_mono q hxN
              have hQPN : hornerSteps csP 0 x.length ≤ QP.eval N :=
                (hQP x.length).trans (TM2Composition.eval_mono QP hxN)
              have hQQN : hornerSteps csQ 0 x.length ≤ QQ.eval N :=
                (hQQ x.length).trans (TM2Composition.eval_mono QQ hxN)
              have hTN : hR.time.eval (6 * x.length + 6 * m + 3 * b + 2) ≤
                  hR.time.eval (6 * N + 6 * p.eval N + 3 * q.eval N + 2) :=
                TM2Composition.eval_mono hR.time (by omega)
              have hkN : 156 * m + 13 ≤ 156 * p.eval N + 13 := by omega
              have hsN : 13 * m + 1 ≤ 13 * p.eval N + 1 := by omega
              have hkmN : (156 * m + 13) * m ≤ (156 * p.eval N + 13) * p.eval N :=
                Nat.mul_le_mul hkN hmN
              have hsplit_bd : (156 * m + 13) * (2 * m + 3) ≤
                  2 * ((156 * p.eval N + 13) * p.eval N) + 3 * (156 * p.eval N + 13) := by
                have : (156 * m + 13) * (2 * m + 3) =
                    2 * ((156 * m + 13) * m) + 3 * (156 * m + 13) := by ring
                omega
              have hperN :
                  (156 * m + 13) * (4 * b + 4 * m + 2 * x.length + 14 +
                    hR.time.eval (6 * x.length + 6 * m + 3 * b + 2)) +
                    2 * (156 * m + 13) + (156 * m + 13) * m + 5 ≤
                  (156 * p.eval N + 13) * (4 * q.eval N + 4 * p.eval N + 2 * N + 14 +
                    hR.time.eval (6 * N + 6 * p.eval N + 3 * q.eval N + 2)) +
                    2 * (156 * p.eval N + 13) + (156 * p.eval N + 13) * p.eval N + 5 := by
                have hinner : 4 * b + 4 * m + 2 * x.length + 14 +
                    hR.time.eval (6 * x.length + 6 * m + 3 * b + 2) ≤
                    4 * q.eval N + 4 * p.eval N + 2 * N + 14 +
                    hR.time.eval (6 * N + 6 * p.eval N + 3 * q.eval N + 2) := by omega
                have hprod := Nat.mul_le_mul hkN hinner
                omega
              have hsperN :
                  (13 * m + 1) * ((156 * m + 13) * (4 * b + 4 * m + 2 * x.length + 14 +
                    hR.time.eval (6 * x.length + 6 * m + 3 * b + 2)) +
                    2 * (156 * m + 13) + (156 * m + 13) * m + 5) ≤
                  (13 * p.eval N + 1) * ((156 * p.eval N + 13) *
                    (4 * q.eval N + 4 * p.eval N + 2 * N + 14 +
                    hR.time.eval (6 * N + 6 * p.eval N + 3 * q.eval N + 2)) +
                    2 * (156 * p.eval N + 13) + (156 * p.eval N + 13) * p.eval N + 5) :=
                Nat.mul_le_mul hsN hperN
              simp only [AMHost.cleanLen_eq, List.length_nil, List.length_reverse,
                List.length_drop, length_takePad, List.length_replicate] at hsLoop
              simp only [amTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, Polynomial.eval_comp]
              omega
          | cons w3 ws3 =>
              have hne_enc : bitEncode (w3 :: ws3) ≠ [] := by
                rw [bitEncode_list_listBool_cons]
                cases w3 <;> simp [Converter.encFst]
              obtain ⟨b3, rest3, hrest3⟩ := List.exists_cons_of_ne_nil hne_enc
              have hrest3_len : rest3.length ≤ N := by
                have hlen_ws : (bitEncode (w3 :: ws3)).length ≤ N := by
                  have h1' : (bitEncode (w1 :: w2 :: w3 :: ws3)).length =
                      (Converter.encFst w1).length + 1 +
                        ((Converter.encFst w2).length + 1 + (bitEncode (w3 :: ws3)).length) := by
                    rw [bitEncode_list_listBool_cons, bitEncode_list_listBool_cons]
                    simp only [List.length_append, List.length_cons]
                    omega
                  omega
                rw [hrest3, List.length_cons] at hlen_ws
                omega
              have h4 : TM2.step (amProg M eIn eOut d hd csP csQ hP hQ)
                  ⟨some (.inr .checkEnd), (M.initialState, some false, false),
                    aStk M (fun _ => [])
                      {
                        inp := b3 :: rest3, xStk := x.reverse, w1Stk := w1.reverse,
                        w2Stk := w2.reverse }⟩ =
                  some ⟨some (.inr (.clean false 0)), (M.initialState, some b3, false),
                    aStk M (fun _ => [])
                      {
                        inp := rest3, xStk := x.reverse, w1Stk := w1.reverse,
                        w2Stk := w2.reverse }⟩ := by
                simp [TM2.step, amProg, TM2.stepAux, aStk, update_aStk_inr, AMHost.get, AMHost.set]
              have h5 := clean_all_run M eIn eOut d hd csP csQ hP hQ false
                { inp := rest3, xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse }
                rfl M.initialState (some b3, false)
              rw [hrest3] at h3
              simp only [amVerifier, hhalt]
              refine ⟨_, ?_, ((h1.trans h2).trans h3).trans (Run.head h4 h5)⟩
              simp only [AMHost.cleanLen_eq, List.length_nil, List.length_reverse]
              omega

private theorem isPolyTime_amVerifier (p q : Polynomial ℕ)
    {R : List Bool × List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (amVerifier p q R) := by
  obtain ⟨hRc⟩ := hR
  let d := max p.natDegree q.natDegree + 1
  have hd : 0 < d := by omega
  have hdP : p.natDegree < d := by omega
  have hdQ : q.natDegree < d := by omega
  have hP : (hornerCoeffsLen d p).length = d := by simp [hornerCoeffsLen]
  have hQ : (hornerCoeffsLen d q).length = d := by simp [hornerCoeffsLen]
  obtain ⟨QP, hQP⟩ := exists_poly_hornerSteps (hornerCoeffsLen d p) 0
  obtain ⟨QQ, hQQ⟩ := exists_poly_hornerSteps (hornerCoeffsLen d q) 0
  have hQP' : ∀ n, hornerSteps (hornerCoeffsLen d p) 0 n ≤ QP.eval n := by
    intro n; simpa using hQP n
  have hQQ' : ∀ n, hornerSteps (hornerCoeffsLen d q) 0 n ≤ QQ.eval n := by
    intro n; simpa using hQQ n
  refine ⟨{
    tm := amTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
      (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := amTimePoly p q QP QQ hRc.time
    outputsFun := fun inp => by
      have hex := amTM_full_run p q hRc QP QQ d hd hdP hdQ hQP' hQQ' inp.1 inp.2
      refine ⟨⟨hex.choose, ?_⟩, hex.choose_spec.1⟩
      have hrun := hex.choose_spec.2
      have hmi : (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
          inp).map (Equiv.refl Bool).symm : List Bool) =
          (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
            (inp.1, inp.2) := by
        simp
      have hmo : (([amVerifier p q R inp].map (Equiv.refl Bool).symm) : List Bool) =
          [amVerifier p q R (inp.1, inp.2)] := rfl
      change ARun hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
        (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ hex.choose
        (initList (amTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
          (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ)
          ((((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode inp).map
            (Equiv.refl Bool).symm) : List Bool))
        (haltList (amTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
          (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ)
          (([amVerifier p q R inp].map (Equiv.refl Bool).symm) : List Bool))
      rw [hmi, hmo]
      exact hrun
  }⟩

end AMTM

/-! ### Main theorem: `AM ⊆ PiK 2` -/

/-- **AM is contained in $\Pi_2^p$ (Babai).** Every decision problem in the Arthur–Merlin class
$\mathsf{AM}$ lies in $\Pi_2^p$, the second universal level of the polynomial hierarchy.

Source: L. Babai, "Trading group theory for
randomness", Proceedings of the Seventeenth Annual ACM Symposium on Theory of Computing
(STOC 1985), 421-429; see also O. Goldreich and D. Zuckerman and the set lower-bound
protocol of Goldwasser-Sipser. -/
public theorem am_subset_pi2 :
    AM ⊆ PiK 2 := by
  classical
  rintro L ⟨p, q, R, hR, hLR⟩
  let sP : Polynomial ℕ := Polynomial.C 13 * p + Polynomial.C 1
  let kP : Polynomial ℕ := Polynomial.C 156 * p + Polynomial.C 13
  let B : Polynomial ℕ := sP * (kP * p) + kP * p + sP * (kP * (Polynomial.C 2 * q + Polynomial.C 1))
  refine ⟨B, amVerifier p q R, isPolyTime_amVerifier p q hR, fun x => ?_⟩
  simp only [AltQuant]
  set m := p.eval x.length
  set b := q.eval x.length
  let s := 13 * m + 1
  let k := 156 * m + 13
  have hB_eval : B.eval x.length = s * (k * m) + k * m + s * (k * (2 * b + 1)) := by
    simp [B, sP, kP, m, b, s, k]
  let P : (Fin m → Bool) → Bool := fun r =>
    decide (∃ w : List Bool, w.length ≤ b ∧ R (x, List.ofFn r, w) = true)
  have hP_card : (Finset.univ.filter fun r : Fin m → Bool => P r = true).card =
      Set.ncard {r : Fin m → Bool | ∃ w : List Bool, w.length ≤ b ∧
        R (x, List.ofFn r, w) = true} := by
    rw [← card_filter_eq_ncard]
    refine congrArg Finset.card ?_
    ext r; simp [P]
  constructor
  · intro hLx w1 _
    have hyes := (hLR x).1 hLx
    rw [← hP_card] at hyes
    obtain ⟨u, hu⟩ := am_shift_yes P hyes (unflatShifts s k m w1.reverse)
    let ws : Fin s → Fin k → List Bool := fun i j =>
      if h : ∃ w : List Bool, w.length ≤ b ∧
          R (x, List.ofFn (xorVec (unflatShifts s k m w1.reverse i) u j), w) = true then
        Classical.choose h
      else []
    have hws_len : ∀ i j, (ws i j).length ≤ b := by
      intro i j; dsimp only [ws]
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · simp
    let W2 : List Bool := flatBlock u ++ flatWitnessGrid ws
    refine ⟨W2.reverse, ?_, ?_⟩
    · rw [List.length_reverse, hB_eval]
      dsimp only [W2]
      rw [List.length_append, length_flatBlock]
      have hgrid := length_flatWitnessGrid_le ws hws_len
      dsimp only [s, k] at hgrid ⊢
      omega
    · simp only [amVerifier, List.reverse_reverse]
      have htp : takePad (k * m) W2 = flatBlock u := by
        dsimp only [W2]
        rw [← length_flatBlock u, takePad_append_of_length]
      have hdp : W2.drop (k * m) = flatWitnessGrid ws := by
        dsimp only [W2]
        exact List.drop_left' (length_flatBlock u)
      change amShiftEval R x m b k s w1.reverse (takePad (k * m) W2) (W2.drop (k * m)) = true
      rw [htp, hdp]
      refine amShiftEval_flatWitnessGrid R x m b k s w1.reverse (flatBlock u) ws hws_len fun i => ?_
      rw [unflatBlock_flatBlock]
      have hsub : (Finset.univ.filter fun j : Fin k => P (xorVec (unflatShifts s k m w1.reverse i)
          u j) = true) ⊆
          (Finset.univ.filter fun j : Fin k =>
            R (x, List.ofFn (xorVec (unflatShifts s k m w1.reverse i) u j), ws i j) = true) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq] at hj ⊢
        dsimp only [ws]
        simp only [hj, ↓reduceDIte]
        exact (Classical.choose_spec hj).2
      have hle := Finset.card_le_card hsub
      have hi : k < 2 * (Finset.univ.filter fun j : Fin k =>
          P (xorVec (unflatShifts s k m w1.reverse i) u j) = true).card := hu i
      omega
  · intro hall
    by_contra hLx
    have hLf : L x = false := Bool.eq_false_iff.mpr hLx
    have hno := (hLR x).2 hLf
    rw [← hP_card] at hno
    obtain ⟨sh, hsh⟩ := am_shift_no P hno
    let w1 := (flatShifts sh).reverse
    have hw1_len : w1.length ≤ B.eval x.length := by
      rw [hB_eval]
      dsimp only [w1]
      rw [List.length_reverse, length_flatShifts]
      dsimp only [s, k]
      omega
    obtain ⟨w2, _, hw2_ok⟩ := hall w1 hw1_len
    simp only [amVerifier] at hw2_ok
    have hrev : w1.reverse = flatShifts sh := List.reverse_reverse _
    change amShiftEval R x m b k s w1.reverse (takePad (k * m) w2.reverse)
      (w2.reverse.drop (k * m)) = true at hw2_ok
    rw [hrev] at hw2_ok
    have himp := amShiftEval_eq_true_imp R x m b k s (flatShifts sh)
      (takePad (k * m) w2.reverse) (w2.reverse.drop (k * m)) hw2_ok
    rw [unflatShifts_flatShifts] at himp
    obtain ⟨i, hi⟩ := hsh (unflatBlock k m (takePad (k * m) w2.reverse))
    have himp_i := himp i
    have hfilt : (Finset.univ.filter fun j : Fin k =>
        ∃ w : List Bool, w.length ≤ b ∧
          R (x, List.ofFn (xorVec (sh i)
            (unflatBlock k m (takePad (k * m) w2.reverse)) j), w) = true) =
        (Finset.univ.filter fun j : Fin k =>
          P (xorVec (sh i) (unflatBlock k m (takePad (k * m) w2.reverse)) j) = true) := by
      ext j; simp [P]
    rw [hfilt] at himp_i
    exact hi himp_i

end MetaMathlibExt.Complexity.KeyTheorems.AMSubsetPi2
