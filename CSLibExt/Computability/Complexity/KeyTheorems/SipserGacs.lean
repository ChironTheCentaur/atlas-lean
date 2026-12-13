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
# Sipser-Gács-Lautemann: BPP is in Sigma_2 and Pi_2

Every bounded-error probabilistic polynomial-time language lies in `Σ₂^p ∩ Π₂^p`.
For a `BPP` verifier `R` using `m = p(|x|)` random bits, amplifying via majority vote over
`k = 156 * m + 13` independent trials drives the error probability below `2 ^ (-(13 * m + 1))`
by a multiplicative-weight bound (`2 * 8 ^ 6 < 9 ^ 6`). With `s = 13 * m + 1` XOR shifts over
`{0, 1}^{k * m}`, yes-instances have a covering shift tuple (`2 ^ (k * m) < 2 ^ (s * s)`) while
no-instances leave an uncovered string for every shift tuple (`s < 2 ^ s`).

A deterministic polynomial-time `FinTM2` verifier evaluates `m = p(|x|)` in unary by Horner's
rule, checks the `s` XOR shifts on zero-padded witness strings `w₁` and `w₂`, and decides the
majority vote on each shift, placing `BPP ⊆ Σ₂^p`. Complement closure of `BPP` then yields
`BPP ⊆ Π₂^p`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SipserGacs

open Turing Function Polynomial
open Cslib.Complexity.Classes Cslib.Complexity.DenseSAT
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program

/-! ### Padding, XOR, and pure Lautemann verifier specification -/

private def takePad : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, [] => false :: takePad n []
  | n + 1, b :: l => b :: takePad n l

@[simp]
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
          simp only [Nat.succ_add, takePad, List.drop_nil, List.cons_append]
          rw [ih [], List.drop_nil]
      | cons c l =>
          simp only [Nat.succ_add, takePad, List.drop_succ_cons, List.cons_append]
          rw [ih l]

private theorem takePad_append_of_length (l₁ l₂ : List Bool) :
    takePad l₁.length (l₁ ++ l₂) = l₁ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp [takePad, ih]

private theorem takePad_eq_self {n : ℕ} {l : List Bool} (h : l.length = n) :
    takePad n l = l := by
  subst h
  simpa using takePad_append_of_length l []

private theorem takePad_takePad_append (n : ℕ) (l : List Bool) :
    takePad n (takePad n l ++ l.drop n) = takePad n l := by
  have h := takePad_append_of_length (takePad n l) (l.drop n)
  rwa [length_takePad] at h

private theorem takePad_drop_of_takePad_eq {a b N : ℕ} {l₁ l₂ : List Bool}
    (hab : a + b ≤ N) (h : takePad N l₁ = takePad N l₂) :
    takePad b (l₁.drop a) = takePad b (l₂.drop a) := by
  have hsplit : N = a + (b + (N - (a + b))) := by omega
  rw [hsplit, takePad_add, takePad_add, takePad_add, takePad_add] at h
  exact (List.append_inj (List.append_inj h (by simp)).2 (by simp)).1

private def xorList : List Bool → List Bool → List Bool
  | a :: as, b :: bs => xor a b :: xorList as bs
  | _, _ => []

@[simp]
private theorem length_xorList {a b : List Bool} (h : a.length = b.length) :
    (xorList a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [xorList]
  | cons x a ih =>
      cases b with
      | nil => simp at h
      | cons y b =>
          simp only [List.length_cons] at h
          simp [xorList, ih (b := b) (by omega)]

private theorem xorList_append {a₁ a₂ b₁ b₂ : List Bool} (h : a₁.length = b₁.length) :
    xorList (a₁ ++ a₂) (b₁ ++ b₂) = xorList a₁ b₁ ++ xorList a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
      cases b₁ with
      | nil => rfl
      | cons _ _ => simp at h
  | cons x a₁ ih =>
      cases b₁ with
      | nil => simp at h
      | cons y b₁ =>
          simp only [List.length_cons] at h
          simp [xorList, ih (b₁ := b₁) (by omega)]

private def trialTally (R : List Bool × List Bool → Bool) (x : List Bool) (m : ℕ) :
    ℕ → List Bool → List Bool → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, y, n => (y, n)
  | k + 1, w1, w2, y, n =>
      let r := (xorList (takePad m w1) (takePad m w2)).reverse
      if R (x, r) then
        trialTally R x m k (w1.drop m) (w2.drop m) (y + 1) n
      else
        trialTally R x m k (w1.drop m) (w2.drop m) y (n + 1)

private theorem trialTally_shift (R : List Bool × List Bool → Bool) (x : List Bool) (m k : ℕ)
    (w1 w2 : List Bool) (y n : ℕ) :
    trialTally R x m k w1 w2 y n =
      (y + (trialTally R x m k w1 w2 0 0).1, n + (trialTally R x m k w1 w2 0 0).2) := by
  induction k generalizing w1 w2 y n with
  | zero => simp [trialTally]
  | succ k ih =>
      simp only [trialTally]
      split_ifs
      · rw [ih _ _ (y + 1) n, ih _ _ 1 0]
        exact Prod.ext (by simp; omega) (by simp)
      · rw [ih _ _ y (n + 1), ih _ _ 0 1]
        exact Prod.ext (by simp) (by simp; omega)

private theorem trialTally_sum (R : List Bool × List Bool → Bool) (x : List Bool) (m k : ℕ)
    (w1 w2 : List Bool) (y n : ℕ) :
    (trialTally R x m k w1 w2 y n).1 + (trialTally R x m k w1 w2 y n).2 = y + n + k := by
  induction k generalizing w1 w2 y n with
  | zero => simp [trialTally]
  | succ k ih =>
      simp only [trialTally]
      split_ifs <;> rw [ih] <;> omega

private theorem trialTally_congr_takePad (R : List Bool × List Bool → Bool) (x : List Bool)
    (m k : ℕ) (w1 w1' w2 w2' : List Bool) (y n : ℕ)
    (h1 : takePad (k * m) w1 = takePad (k * m) w1')
    (h2 : takePad (k * m) w2 = takePad (k * m) w2') :
    trialTally R x m k w1 w2 y n = trialTally R x m k w1' w2' y n := by
  induction k generalizing w1 w1' w2 w2' y n with
  | zero => simp [trialTally]
  | succ k ih =>
      have hk : (k + 1) * m = m + k * m := by ring
      rw [hk, takePad_add, takePad_add] at h1 h2
      have hlen1 : (takePad m w1).length = (takePad m w1').length := by simp
      have hlen2 : (takePad m w2).length = (takePad m w2').length := by simp
      obtain ⟨h1a, h1b⟩ := List.append_inj h1 hlen1
      obtain ⟨h2a, h2b⟩ := List.append_inj h2 hlen2
      simp only [trialTally, h1a, h2a]
      split_ifs
      · exact ih _ _ _ _ _ _ h1b h2b
      · exact ih _ _ _ _ _ _ h1b h2b

private def shiftEval (R : List Bool × List Bool → Bool) (x : List Bool) (m k : ℕ) :
    ℕ → List Bool → List Bool → Bool
  | 0, _, _ => false
  | s + 1, w1, w2 =>
      let res := trialTally R x m k w1 w2 0 0
      if res.2 < res.1 then true
      else shiftEval R x m k s (w1.drop (k * m)) (takePad (k * m) w2 ++ w2.drop (k * m))

private def lautVerifier (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) :
    List Bool × List (List Bool) → Bool
  | (x, [w1, w2]) =>
      let m := p.eval x.length
      shiftEval R x m (156 * m + 13) (13 * m + 1) w1.reverse w2.reverse
  | _ => false

/-! ### Flattening between vectors and bitstrings -/

private def flatBlock {k m : ℕ} (v : Fin k → Fin m → Bool) : List Bool :=
  ((List.finRange k).map fun j => (List.ofFn (v j)).reverse).flatten

private theorem length_flatBlock {k m : ℕ} (v : Fin k → Fin m → Bool) :
    (flatBlock v).length = k * m := by
  unfold flatBlock
  rw [List.length_flatten, List.map_map]
  have h : List.map (List.length ∘ fun j : Fin k => (List.ofFn (v j)).reverse)
      (List.finRange k) = List.replicate k m := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [h, List.sum_replicate, smul_eq_mul]

private def flatShifts {s k m : ℕ} (sh : Fin s → Fin k → Fin m → Bool) : List Bool :=
  ((List.finRange s).map fun i => flatBlock (sh i)).flatten

private theorem length_flatShifts {s k m : ℕ} (sh : Fin s → Fin k → Fin m → Bool) :
    (flatShifts sh).length = s * (k * m) := by
  unfold flatShifts
  rw [List.length_flatten, List.map_map]
  have h : List.map (List.length ∘ fun i : Fin s => flatBlock (sh i)) (List.finRange s) =
      List.replicate s (k * m) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [length_flatBlock]
  rw [h, List.sum_replicate, smul_eq_mul]

private def unflatBlock (k m : ℕ) (w : List Bool) : Fin k → Fin m → Bool :=
  fun j idx => ((takePad m (w.drop (j.1 * m))).reverse).getD idx.1 false

private theorem list_ofFn_unflatBlock (k m : ℕ) (w : List Bool) (j : Fin k) :
    List.ofFn (unflatBlock k m w j) = (takePad m (w.drop (j.1 * m))).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, unflatBlock, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem h2, Option.getD_some]

private def unflatShifts (s k m : ℕ) (w : List Bool) : Fin s → Fin k → Fin m → Bool :=
  fun i => unflatBlock k m (w.drop (i.1 * (k * m)))

private def xorVec {k m : ℕ} (u v : Fin k → Fin m → Bool) : Fin k → Fin m → Bool :=
  fun j idx => xor (u j idx) (v j idx)

private theorem flatBlock_cons {k m : ℕ} (v : Fin (k + 1) → Fin m → Bool) :
    flatBlock v = (List.ofFn (v 0)).reverse ++ flatBlock (fun j : Fin k => v j.succ) := by
  simp [flatBlock, List.finRange_succ, List.map_cons, List.flatten_cons, List.map_map,
    Function.comp_def]

private theorem flatShifts_cons {s k m : ℕ} (sh : Fin (s + 1) → Fin k → Fin m → Bool) :
    flatShifts sh = flatBlock (sh 0) ++ flatShifts (fun i : Fin s => sh i.succ) := by
  simp [flatShifts, List.finRange_succ, List.map_cons, List.flatten_cons, List.map_map,
    Function.comp_def]

private theorem xorList_reverse_ofFn {m : ℕ} (a b : Fin m → Bool) :
    (xorList (List.ofFn a).reverse (List.ofFn b).reverse).reverse =
      List.ofFn (fun i => xor (a i) (b i)) := by
  have hrev : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
      (xorList l₁.reverse l₂.reverse).reverse = xorList l₁ l₂ := by
    intro l₁ l₂ hlen
    induction l₁ generalizing l₂ with
    | nil => cases l₂ <;> simp [xorList] at hlen ⊢
    | cons x l₁ ih =>
        cases l₂ with
        | nil => simp at hlen
        | cons y l₂ =>
            simp only [List.length_cons] at hlen
            have h' : l₁.length = l₂.length := by omega
            simp only [List.reverse_cons]
            rw [xorList_append (by simp [h']), List.reverse_append, ih l₂ h']
            simp [xorList]
  rw [hrev _ _ (by simp)]
  apply List.ext_getElem
  · rw [length_xorList (by simp)]; simp
  · intro i h1 h2
    have him : i < m := by simpa using h2
    have hget : ∀ (l₁ l₂ : List Bool) (i : ℕ) (hl : l₁.length = l₂.length) (hi : i < l₁.length),
        (xorList l₁ l₂)[i]'(by rw [length_xorList hl]; exact hi) =
          xor (l₁[i]'hi) (l₂[i]'(hl ▸ hi)) := by
      intro l₁ l₂ i hl hi
      induction l₁ generalizing l₂ i with
      | nil => simp at hi
      | cons x l₁ ih =>
          cases l₂ with
          | nil => simp at hl
          | cons y l₂ =>
              cases i with
              | zero => rfl
              | succ i =>
                  simp only [List.length_cons] at hl hi
                  exact ih l₂ i (by omega) (by omega)
    rw [hget _ _ i (by simp) (by simpa using him)]
    simp

private theorem trialTally_eq_card_unflat (R : List Bool × List Bool → Bool) (x : List Bool)
    (k m : ℕ) (w1 w2 : List Bool) :
    (trialTally R x m k w1 w2 0 0).1 =
      (Finset.univ.filter fun j : Fin k =>
        R (x, List.ofFn (xorVec (unflatBlock k m w1) (unflatBlock k m w2) j)) = true).card := by
  induction k generalizing w1 w2 with
  | zero => simp [trialTally]
  | succ k ih =>
      have h0 : (xorList (takePad m w1) (takePad m w2)).reverse =
          List.ofFn (xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m w2) 0) := by
        have hu1 := list_ofFn_unflatBlock (k + 1) m w1 0
        have hu2 := list_ofFn_unflatBlock (k + 1) m w2 0
        simp only [Fin.val_zero, zero_mul, List.drop_zero] at hu1 hu2
        have h1' : takePad m w1 = (List.ofFn (unflatBlock (k + 1) m w1 0)).reverse := by
          rw [hu1, List.reverse_reverse]
        have h2' : takePad m w2 = (List.ofFn (unflatBlock (k + 1) m w2 0)).reverse := by
          rw [hu2, List.reverse_reverse]
        rw [h1', h2']
        exact xorList_reverse_ofFn _ _
      have hsucc : ∀ j : Fin k,
          xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m w2) j.succ =
            xorVec (unflatBlock k m (w1.drop m)) (unflatBlock k m (w2.drop m)) j := by
        intro j; funext idx
        simp only [xorVec, unflatBlock, Fin.val_succ, List.drop_drop,
          show (j.1 + 1) * m = m + j.1 * m by ring]
      have hcard : (Finset.univ.filter fun j : Fin (k + 1) =>
            R (x, List.ofFn (xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m w2) j)) =
              true).card =
          (if R (x, List.ofFn (xorVec (unflatBlock (k + 1) m w1)
              (unflatBlock (k + 1) m w2) 0)) = true then 1 else 0) +
          (Finset.univ.filter fun j : Fin k =>
            R (x, List.ofFn (xorVec (unflatBlock k m (w1.drop m))
              (unflatBlock k m (w2.drop m)) j)) = true).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
        congr 1
        simp only [hsucc]
      rw [hcard, ← ih (w1.drop m) (w2.drop m)]
      simp only [trialTally, h0]
      split_ifs with hR
      · rw [trialTally_shift]
      · rw [trialTally_shift]

private theorem shiftEval_eq_exists_unflat (R : List Bool × List Bool → Bool) (x : List Bool)
    (s k m : ℕ) (w1 w2 : List Bool) :
    shiftEval R x m k s w1 w2 = true ↔
      ∃ i : Fin s,
        k < 2 * (Finset.univ.filter fun j : Fin k =>
          R (x, List.ofFn (xorVec (unflatShifts s k m w1 i)
            (unflatBlock k m w2) j)) = true).card := by
  induction s generalizing w1 w2 with
  | zero =>
      simp [shiftEval]
  | succ s ih =>
      simp only [shiftEval]
      have hsum := trialTally_sum R x m k w1 w2 0 0
      have hcard0 := trialTally_eq_card_unflat R x k m w1 w2
      have hsh0 : unflatShifts (s + 1) k m w1 0 = unflatBlock k m w1 := by
        funext j idx; simp [unflatShifts]
      have hshSucc : ∀ i : Fin s,
          unflatShifts (s + 1) k m w1 i.succ = unflatShifts s k m (w1.drop (k * m)) i := by
        intro i; funext j idx
        simp only [unflatShifts, unflatBlock, Fin.val_succ, List.drop_drop,
          show (i.1 + 1) * (k * m) + j.1 * m = k * m + i.1 * (k * m) + j.1 * m by ring]
      have hw2eq : unflatBlock k m (takePad (k * m) w2 ++ w2.drop (k * m)) =
          unflatBlock k m w2 := by
        funext j idx
        have hj : j.1 * m + m ≤ k * m := by
          have := j.2
          calc j.1 * m + m = (j.1 + 1) * m := by ring
            _ ≤ k * m := Nat.mul_le_mul_right m this
        have hdrop := takePad_drop_of_takePad_eq hj (takePad_takePad_append (k * m) w2)
        simp [unflatBlock, hdrop]
      split_ifs with hlt
      · constructor
        · intro _
          refine ⟨0, ?_⟩
          rw [hsh0, ← hcard0]
          omega
        · intro _; rfl
      · rw [ih (w1.drop (k * m)) (takePad (k * m) w2 ++ w2.drop (k * m))]
        simp only [hw2eq]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i.succ, ?_⟩
          rwa [hshSucc i]
        · rintro ⟨i, hi⟩
          revert hi
          refine Fin.cases ?_ (fun i' => ?_) i <;> intro hi
          · rw [hsh0, ← hcard0] at hi
            omega
          · rw [hshSucc i'] at hi
            exact ⟨i', hi⟩

private theorem unflatBlock_flatBlock {k m : ℕ} (v : Fin k → Fin m → Bool) :
    unflatBlock k m (flatBlock v) = v := by
  induction k with
  | zero => funext j; exact Fin.elim0 j
  | succ k ih =>
      funext j idx
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [flatBlock_cons]
        have htake : takePad m ((List.ofFn (v 0)).reverse ++
            flatBlock (fun j : Fin k => v j.succ)) = (List.ofFn (v 0)).reverse := by
          have h := takePad_append_of_length (List.ofFn (v 0)).reverse
            (flatBlock (fun j : Fin k => v j.succ))
          simpa using h
        simp only [unflatBlock, Fin.val_zero, zero_mul, List.drop_zero, htake, List.reverse_reverse,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
      · have hdrop : (flatBlock v).drop ((j'.succ).1 * m) =
            (flatBlock (fun j : Fin k => v j.succ)).drop (j'.1 * m) := by
          rw [flatBlock_cons, show (j'.succ).1 * m = m + j'.1 * m by simp; ring,
            ← List.drop_drop, List.drop_left' (by simp)]
        have := congrFun (congrFun (ih (fun j : Fin k => v j.succ)) j') idx
        simpa only [unflatBlock, hdrop] using this

private theorem unflatShifts_flatShifts {s k m : ℕ} (sh : Fin s → Fin k → Fin m → Bool) :
    unflatShifts s k m (flatShifts sh) = sh := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
      funext i j idx
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [flatShifts_cons]
        have htake : takePad (k * m)
            (flatBlock (sh 0) ++ flatShifts (fun i : Fin s => sh i.succ)) =
            takePad (k * m) (flatBlock (sh 0)) := by
          rw [takePad_eq_self (length_flatBlock (sh 0))]
          have h := takePad_append_of_length (flatBlock (sh 0))
            (flatShifts (fun i : Fin s => sh i.succ))
          rwa [length_flatBlock] at h
        have hblk : unflatBlock k m
            (flatBlock (sh 0) ++ flatShifts (fun i : Fin s => sh i.succ)) =
            unflatBlock k m (flatBlock (sh 0)) := by
          funext j' idx'
          have hj : j'.1 * m + m ≤ k * m := by
            have := j'.2
            calc j'.1 * m + m = (j'.1 + 1) * m := by ring
              _ ≤ k * m := Nat.mul_le_mul_right m this
          have hb := takePad_drop_of_takePad_eq hj htake
          simp [unflatBlock, hb]
        simp only [unflatShifts, Fin.val_zero, zero_mul, List.drop_zero, hblk,
          unflatBlock_flatBlock]
      · have hdrop : (flatShifts sh).drop ((i'.succ).1 * (k * m)) =
            (flatShifts (fun i : Fin s => sh i.succ)).drop (i'.1 * (k * m)) := by
          rw [flatShifts_cons, show (i'.succ).1 * (k * m) = k * m + i'.1 * (k * m) by simp; ring,
            ← List.drop_drop, List.drop_left' (length_flatBlock _)]
        have := congrFun (congrFun (congrFun (ih (fun i : Fin s => sh i.succ)) i') j) idx
        simpa only [unflatShifts, hdrop] using this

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

/-! ### Small `TM2` for Boolean negation -/

private inductive NotStk | inp | out
  deriving DecidableEq

private instance : Fintype NotStk where
  elems := ⟨↑[NotStk.inp, .out], by decide⟩
  complete k := by cases k <;> decide

private inductive NotLab | main
  deriving DecidableEq

private instance : Fintype NotLab where
  elems := ⟨↑[NotLab.main], by decide⟩
  complete l := by cases l; decide

private def notProg : NotLab → TM2.Stmt (fun _ : NotStk => Bool) NotLab (Option Bool)
  | .main =>
      .pop .inp (fun _ o => o) <|
        .push .out (fun s => !(s.getD false)) (.load (fun _ => none) .halt)

private def notTM : FinTM2 where
  K := NotStk
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := NotLab
  main := .main
  σ := Option Bool
  initialState := none
  m := notProg

private theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  refine ⟨{
    tm := notTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun b => by
      refine ⟨⟨1, ?_⟩, by simp⟩
      have hi : initList notTM ([b].map (Equiv.refl Bool).symm) =
          ⟨some .main, none, fun k => match k with | .inp => [b] | .out => []⟩ := by
        unfold initList; congr 1; funext k; cases k
        · simp [notTM]; rfl
        · simp [notTM]
      have ho : haltList notTM ([!b].map (Equiv.refl Bool).symm) =
          ⟨none, none, fun k => match k with | .inp => [] | .out => [!b]⟩ := by
        unfold haltList; congr 1; funext k; cases k
        · simp [notTM]
        · simp [notTM]; rfl
      change Run notProg 1 (initList notTM ([b].map (Equiv.refl Bool).symm))
        (haltList notTM ([!b].map (Equiv.refl Bool).symm))
      rw [hi, ho]
      refine Run.single ?_
      simp only [notProg, TM2.stepAux]
      congr 1; funext k; cases k <;> (simp [Function.update]; rfl)
  }⟩

/-! ### Polynomial-time Lautemann `FinTM2` verifier -/

section LautTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive LStk
  | inp | out | xStk | xBuf | w1Stk | w2Stk | w2Buf
  | mStk | mBuf | kStk | kBuf | sStk | yesStk | noStk
  deriving DecidableEq

private instance : Fintype LStk where
  elems := ⟨↑[LStk.inp, .out, .xStk, .xBuf, .w1Stk, .w2Stk, .w2Buf,
    .mStk, .mBuf, .kStk, .kBuf, .sStk, .yesStk, .noStk], by decide⟩
  complete k := by cases k <;> decide

private inductive LLab (d : ℕ)
  | readX | checkW1 | readW1 | checkW2 | readW2 | checkEnd
  | hMulPop (j : Fin d) | hMulCopy (j : Fin d) | hMulRest (j : Fin d) | hMove (j : Fin d)
  | buildKS | restoreMInit
  | shiftLoop | trialLoop | xorEmit | restoreM | emitX | restoreX | readSubOut
  | restoreK | restoreW2 | cmpMaj | drainNo
  | clean (res : Bool) (idx : Fin 13)
  deriving DecidableEq

private def lLabList (d : ℕ) : List (LLab d) :=
  [.readX, .checkW1, .readW1, .checkW2, .readW2, .checkEnd,
   .buildKS, .restoreMInit, .shiftLoop, .trialLoop, .xorEmit, .restoreM,
   .emitX, .restoreX, .readSubOut, .restoreK, .restoreW2, .cmpMaj, .drainNo] ++
  (List.finRange d).map .hMulPop ++
  (List.finRange d).map .hMulCopy ++
  (List.finRange d).map .hMulRest ++
  (List.finRange d).map .hMove ++
  (List.finRange 13).map (.clean false) ++
  (List.finRange 13).map (.clean true)

private theorem mem_lLabList (d : ℕ) (l : LLab d) : l ∈ lLabList d := by
  cases l with
  | clean res idx =>
      cases res <;> simp [lLabList, List.mem_finRange]
  | _ => simp [lLabList, List.mem_finRange]

private noncomputable instance (d : ℕ) : Fintype (LLab d) :=
  Fintype.ofList (lLabList d) (mem_lLabList d)

private abbrev LautK (M : FinTM2) := M.K ⊕ LStk

@[reducible] private def LautΓ (M : FinTM2) : LautK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool

private abbrev LautΛ (M : FinTM2) (d : ℕ) := M.Λ ⊕ LLab d

private abbrev Lautσ (M : FinTM2) := M.σ × Option Bool × Bool

private def liftL (M : FinTM2) (d : ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (LautΓ M) (LautΛ M d) (Lautσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftL M d q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftL M d q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftL M d q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftL M d q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftL M d q₁) (liftL M d q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .readSubOut)

private def pushN {K Λ σ : Type} {Γ : K → Type} :
    ℕ → (k : K) → Γ k → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, _, _, q => q
  | m + 1, k, c, q => .push k (fun _ => c) (pushN m k c q)

private def lCleanStk : Fin 13 → LStk
  | 0 => .inp
  | 1 => .xStk
  | 2 => .xBuf
  | 3 => .w1Stk
  | 4 => .w2Stk
  | 5 => .w2Buf
  | 6 => .mStk
  | 7 => .mBuf
  | 8 => .kStk
  | 9 => .kBuf
  | 10 => .sStk
  | 11 => .yesStk
  | 12 => .noStk

private def lautProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List ℕ) (hcs : 0 < cs.length) :
    LautΛ M cs.length → TM2.Stmt (LautΓ M) (LautΛ M cs.length) (Lautσ M)
  | .inl l => liftL M cs.length (M.m l)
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
        (.goto fun _ => .inr (.hMulPop ⟨0, hcs⟩))
        (.goto fun _ => .inr (.clean false 0))
  | .inr (.hMulPop j) =>
      .pop (.inr .mStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr (.hMulCopy j))
        (pushN (cs[j.1]'j.2) (.inr .mBuf) true (.goto fun _ => .inr (.hMove j)))
  | .inr (.hMulCopy j) =>
      .pop (.inr .xStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xBuf) (fun s => s.2.1.getD false) <|
          .push (.inr .mBuf) (fun _ => true) (.goto fun _ => .inr (.hMulCopy j)))
        (.goto fun _ => .inr (.hMulRest j))
  | .inr (.hMulRest j) =>
      .pop (.inr .xBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr (.hMulRest j)))
        (.goto fun _ => .inr (.hMulPop j))
  | .inr (.hMove j) =>
      .pop (.inr .mBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mStk) (fun _ => true) (.goto fun _ => .inr (.hMove j)))
        (.goto fun _ =>
          if h : j.1 + 1 < cs.length then .inr (.hMulPop ⟨j.1 + 1, h⟩)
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
        (.goto fun _ => .inr .shiftLoop)
  | .inr .shiftLoop =>
      .pop (.inr .sStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr .trialLoop)
        (.goto fun _ => .inr (.clean false 0))
  | .inr .trialLoop =>
      .pop (.inr .kStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .kBuf) (fun _ => true) (.goto fun _ => .inr .xorEmit))
        (.load (fun s => (s.1, none, false)) (.goto fun _ => .inr .restoreK))
  | .inr .xorEmit =>
      .pop (.inr .mStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mBuf) (fun _ => true) <|
          .pop (.inr .w1Stk) (fun s o => (s.1, o, s.2.2)) <|
          .pop (.inr .w2Stk) (fun s o => (s.1, s.2.1, o.getD false)) <|
          .push (.inr .w2Buf) (fun s => s.2.2) <|
          .push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun s => eIn (xor (s.2.1.getD false) s.2.2)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .goto fun _ => .inr .xorEmit)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .load (fun s => (s.1, none, false)) (.goto fun _ => .inr .restoreM))
  | .inr .restoreM =>
      .pop (.inr .mBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mStk) (fun _ => true) (.goto fun _ => .inr .restoreM))
        (.goto fun _ => .inr .emitX)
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
        (.goto fun _ => .inr .restoreW2)
  | .inr .restoreW2 =>
      .pop (.inr .w2Buf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .w2Stk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restoreW2))
        (.goto fun _ => .inr .cmpMaj)
  | .inr .cmpMaj =>
      .pop (.inr .noStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .yesStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr .cmpMaj)
          (.goto fun _ => .inr .drainNo))
        (.pop (.inr .yesStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr (.clean true 0))
          (.goto fun _ => .inr .shiftLoop))
  | .inr .drainNo =>
      .pop (.inr .noStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr .drainNo)
        (.goto fun _ => .inr .shiftLoop)
  | .inr (.clean res idx) =>
      .pop (.inr (lCleanStk idx)) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr (.clean res idx))
        (if h : idx.1 + 1 < 13 then
          .goto fun _ => .inr (.clean res ⟨idx.1 + 1, h⟩)
        else
          .push (.inr .out) (fun _ => res) (.load (fun s => (s.1, none, false)) .halt))

private noncomputable def lautTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List ℕ) (hcs : 0 < cs.length) : FinTM2 where
  K := LautK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := LautΓ M
  Λ := LautΛ M cs.length
  main := .inr .readX
  σ := Lautσ M
  initialState := (M.initialState, none, false)
  m := lautProg M eIn eOut cs hcs

private def lStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk : List Bool) :
    ∀ k, List (LautΓ M k)
  | .inl k => S k
  | .inr .inp => inp
  | .inr .out => out
  | .inr .xStk => xStk
  | .inr .xBuf => xBuf
  | .inr .w1Stk => w1Stk
  | .inr .w2Stk => w2Stk
  | .inr .w2Buf => w2Buf
  | .inr .mStk => mStk
  | .inr .mBuf => mBuf
  | .inr .kStk => kStk
  | .inr .kBuf => kBuf
  | .inr .sStk => sStk
  | .inr .yesStk => yesStk
  | .inr .noStk => noStk

private theorem update_lStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk : List Bool)
    (k : M.K) (l : List (M.Γ k)) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inl k) l =
      lStk M (update S k l) inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk
        yesStk noStk := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [lStk]
    · simp [lStk, h]
  · cases j <;> rfl

private theorem update_lStk_inp (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .inp) l =
      lStk M S l out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_out (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .out) l =
      lStk M S inp l xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_xStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .xStk) l =
      lStk M S inp out l xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_xBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .xBuf) l =
      lStk M S inp out xStk l w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_w1Stk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .w1Stk) l =
      lStk M S inp out xStk xBuf l w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_w2Stk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .w2Stk) l =
      lStk M S inp out xStk xBuf w1Stk l w2Buf mStk mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_w2Buf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .w2Buf) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk l mStk mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_mStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .mStk) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf l mBuf kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_mBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .mBuf) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk l kStk kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_kStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .kStk) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf l kBuf sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_kBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .kBuf) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk l sStk yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_sStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .sStk) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf l yesStk noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_yesStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .yesStk) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk l noStk := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_lStk_noStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk l : List Bool) :
    update (lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk)
        (.inr .noStk) l =
      lStk M S inp out xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk l := by
  funext j; rcases j with j | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem stepAux_pushN {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (m : ℕ) (k : K) (c : Γ k) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushN m k c q) v S = TM2.stepAux q v (update S k (List.replicate m c ++ S k)) := by
  induction m generalizing S with
  | zero => simp [pushN]
  | succ m ih =>
      simp only [pushN, TM2.stepAux, ih, Function.update_idem, Function.update_self]
      congr 2
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-! #### Subroutine embedding preserving all host stacks -/

private def labL (M : FinTM2) (d : ℕ) : Option M.Λ → LautΛ M d
  | some l => .inl l
  | none => .inr .readSubOut

private def embStk (M : FinTM2) (H : LStk → List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k, List (LautΓ M k)
  | .inl k => S k
  | .inr j => H j

private theorem update_embStk_inl (M : FinTM2) (H : LStk → List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    update (embStk M H S) (.inl k) l = embStk M H (update S k l) := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [embStk]
    · simp [embStk, h]
  · rfl

private theorem stepAux_liftL (M : FinTM2) (d : ℕ) (H : LStk → List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) (o : Option Bool × Bool) :
    TM2.stepAux (liftL M d q) (v, o) (embStk M H S) =
      ⟨some (labL M d (TM2.stepAux q v S).l), ((TM2.stepAux q v S).var, o),
        embStk M H (TM2.stepAux q v S).stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftL, TM2.stepAux]
      rw [show embStk M H S (.inl k) = S k from rfl, update_embStk_inl, ih]
  | peek k f q ih =>
      simp only [liftL, TM2.stepAux]
      rw [show embStk M H S (.inl k) = S k from rfl, ih]
  | pop k f q ih =>
      simp only [liftL, TM2.stepAux]
      rw [show embStk M H S (.inl k) = S k from rfl, update_embStk_inl, ih]
  | load a q ih =>
      simp only [liftL, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [liftL, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [liftL, TM2.stepAux, labL]
  | halt => simp [liftL, TM2.stepAux, labL]

private def embL (M : FinTM2) (d : ℕ) (H : LStk → List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (LautΓ M) (LautΛ M d) (Lautσ M) :=
  ⟨some (labL M d c.l), (c.var, none, false), embStk M H c.stk⟩

private theorem run_embL (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List ℕ) (hcs : 0 < cs.length) (H : LStk → List Bool)
    {s : ℕ} {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : Run M.m s c c') :
    Run (lautProg M eIn eOut cs hcs) s (embL M cs.length H c) (embL M cs.length H c') := by
  refine TM2Composition.iter_sim (embL M cs.length H) ?_ s c c' h
  intro a b hstep
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hstep
  · simp only [TM2.step, Option.some.injEq] at hstep
    subst hstep
    simp only [embL, labL, TM2.step, lautProg]
    rw [stepAux_liftL]
    rfl

/-! #### Exact run lemmas for every phase of `lautTM` -/

section LautRuns

variable (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
  (cs : List ℕ) (hcs : 0 < cs.length)

private abbrev LRun := Run (lautProg M eIn eOut cs hcs)

private theorem clean_one_run (res : Bool) (idx : Fin 13) (v : M.σ)
    (S : ∀ k, List (LautΓ M k)) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs ((S (.inr (lCleanStk idx))).length + 1)
      ⟨some (.inr (.clean res idx)), (v, o), S⟩
      (if h : idx.1 + 1 < 13 then
        ⟨some (.inr (.clean res ⟨idx.1 + 1, h⟩)), (v, none, o.2),
          update S (.inr (lCleanStk idx)) []⟩
      else
        ⟨none, (v, none, false), update (update S (.inr (lCleanStk idx)) []) (.inr .out)
          (res :: S (.inr .out))⟩) := by
  induction hl : S (.inr (lCleanStk idx)) generalizing S o with
  | nil =>
      split_ifs with h
      · refine Run.single ?_
        have hu : update S (.inr (lCleanStk idx)) [] = S := by
          funext k; by_cases hk : k = .inr (lCleanStk idx)
          · subst hk; simp [hl]
          · simp [hk]
        simp [lautProg, TM2.stepAux, hl, h, hu]
      · refine Run.single ?_
        have hu : update S (.inr (lCleanStk idx)) [] = S := by
          funext k; by_cases hk : k = .inr (lCleanStk idx)
          · subst hk; simp [hl]
          · simp [hk]
        have hne : LStk.out ≠ lCleanStk idx := by fin_cases idx <;> decide
        simp [lautProg, TM2.stepAux, hl, h, hu, hne]
  | cons b t ih =>
      have hrec := ih (update S (.inr (lCleanStk idx)) t) (some b, o.2) (by simp)
      simp only [Function.update_idem] at hrec
      have hne : (Sum.inr LStk.out : LautK M) ≠ .inr (lCleanStk idx) := by
        intro heq
        have : LStk.out = lCleanStk idx := Sum.inr.inj heq
        fin_cases idx <;> cases this
      simp only [update_of_ne hne] at hrec
      refine Run.head ?_ hrec
      simp [TM2.step, lautProg, TM2.stepAux, hl]

private theorem clean_all_run (res : Bool) (v : M.σ) (o : Option Bool × Bool)
    (inp xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk yesStk noStk : List Bool) :
    LRun M eIn eOut cs hcs
      (inp.length + xStk.length + xBuf.length + w1Stk.length + w2Stk.length + w2Buf.length +
        mStk.length + mBuf.length + kStk.length + kBuf.length + sStk.length +
        yesStk.length + noStk.length + 13)
      ⟨some (.inr (.clean res 0)), (v, o),
        lStk M (fun _ => []) inp [] xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk
          yesStk noStk⟩
      ⟨none, (v, none, false),
        lStk M (fun _ => []) [] [res] [] [] [] [] [] [] [] [] [] [] [] []⟩ := by
  have h0 := clean_one_run M eIn eOut cs hcs res 0 v
    (lStk M (fun _ => []) inp [] xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk
      yesStk noStk) o
  have h1 := clean_one_run M eIn eOut cs hcs res 1 v
    (lStk M (fun _ => []) [] [] xStk xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h2 := clean_one_run M eIn eOut cs hcs res 2 v
    (lStk M (fun _ => []) [] [] [] xBuf w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h3 := clean_one_run M eIn eOut cs hcs res 3 v
    (lStk M (fun _ => []) [] [] [] [] w1Stk w2Stk w2Buf mStk mBuf kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h4 := clean_one_run M eIn eOut cs hcs res 4 v
    (lStk M (fun _ => []) [] [] [] [] [] w2Stk w2Buf mStk mBuf kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h5 := clean_one_run M eIn eOut cs hcs res 5 v
    (lStk M (fun _ => []) [] [] [] [] [] [] w2Buf mStk mBuf kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h6 := clean_one_run M eIn eOut cs hcs res 6 v
    (lStk M (fun _ => []) [] [] [] [] [] [] [] mStk mBuf kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h7 := clean_one_run M eIn eOut cs hcs res 7 v
    (lStk M (fun _ => []) [] [] [] [] [] [] [] [] mBuf kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h8 := clean_one_run M eIn eOut cs hcs res 8 v
    (lStk M (fun _ => []) [] [] [] [] [] [] [] [] [] kStk kBuf sStk
      yesStk noStk) (none, o.2)
  have h9 := clean_one_run M eIn eOut cs hcs res 9 v
    (lStk M (fun _ => []) [] [] [] [] [] [] [] [] [] [] kBuf sStk
      yesStk noStk) (none, o.2)
  have h10 := clean_one_run M eIn eOut cs hcs res 10 v
    (lStk M (fun _ => []) [] [] [] [] [] [] [] [] [] [] [] sStk
      yesStk noStk) (none, o.2)
  have h11 := clean_one_run M eIn eOut cs hcs res 11 v
    (lStk M (fun _ => []) [] [] [] [] [] [] [] [] [] [] [] [] yesStk noStk) (none, o.2)
  have h12 := clean_one_run M eIn eOut cs hcs res 12 v
    (lStk M (fun _ => []) [] [] [] [] [] [] [] [] [] [] [] [] [] noStk) (none, o.2)
  simp only [lCleanStk, lStk, update_lStk_inp, update_lStk_xStk, update_lStk_xBuf,
    update_lStk_w1Stk, update_lStk_w2Stk, update_lStk_w2Buf, update_lStk_mStk,
    update_lStk_mBuf, update_lStk_kStk, update_lStk_kBuf, update_lStk_sStk,
    update_lStk_yesStk, update_lStk_noStk, update_lStk_out,
    show (0 : Fin 13).1 = 0 from rfl, show (1 : Fin 13).1 = 1 from rfl,
    show (2 : Fin 13).1 = 2 from rfl, show (3 : Fin 13).1 = 3 from rfl,
    show (4 : Fin 13).1 = 4 from rfl, show (5 : Fin 13).1 = 5 from rfl,
    show (6 : Fin 13).1 = 6 from rfl, show (7 : Fin 13).1 = 7 from rfl,
    show (8 : Fin 13).1 = 8 from rfl, show (9 : Fin 13).1 = 9 from rfl,
    show (10 : Fin 13).1 = 10 from rfl, show (11 : Fin 13).1 = 11 from rfl,
    show (12 : Fin 13).1 = 12 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact (((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans
    h7).trans h8).trans h9).trans h10).trans h11).trans h12 |>.of_eq (by omega)

/-! ##### Input parsing runs -/

private theorem readX_run (x rest xStk : List Bool) (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (x.length + 1)
      ⟨some (.inr .readX), (v, o),
        lStk M (fun _ => []) (Converter.encFst x ++ false :: rest) [] xStk [] [] [] [] [] [] []
          [] [] [] []⟩
      ⟨some (.inr .checkW1), (v, some false, o.2),
        lStk M (fun _ => []) rest [] (x.reverse ++ xStk) [] [] [] [] [] [] [] [] [] [] []⟩ := by
  induction x generalizing xStk o with
  | nil =>
      exact Run.single (by
        simp [lautProg, TM2.stepAux, lStk, update_lStk_inp, Converter.encFst])
  | cons b x ih =>
      have h := ih (b :: xStk) (some b, o.2)
      simp only [Converter.encFst, List.flatMap_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp, update_lStk_xStk]

private theorem readW1_run (w rest xStk w1Stk : List Bool) (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (w.length + 1)
      ⟨some (.inr .readW1), (v, o),
        lStk M (fun _ => []) (Converter.encFst w ++ false :: rest) [] xStk [] w1Stk [] [] [] []
          [] [] [] [] []⟩
      ⟨some (.inr .checkW2), (v, some false, o.2),
        lStk M (fun _ => []) rest [] xStk [] (w.reverse ++ w1Stk) [] [] [] [] [] [] [] [] []⟩ := by
  induction w generalizing w1Stk o with
  | nil =>
      exact Run.single (by
        simp [lautProg, TM2.stepAux, lStk, update_lStk_inp, Converter.encFst])
  | cons b w ih =>
      have h := ih (b :: w1Stk) (some b, o.2)
      simp only [Converter.encFst, List.flatMap_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp, update_lStk_w1Stk]

private theorem checkW1_cons_run (w : List Bool) (ws : List (List Bool)) (xStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (w.length + 1)
      ⟨some (.inr .checkW1), (v, o),
        lStk M (fun _ => []) (bitEncode (w :: ws)) [] xStk [] [] [] [] [] [] [] [] [] [] []⟩
      ⟨some (.inr .checkW2), (v, some false, o.2),
        lStk M (fun _ => []) (bitEncode ws) [] xStk [] w.reverse [] [] [] [] [] [] [] [] []⟩ := by
  rw [bitEncode_list_listBool_cons]
  cases w with
  | nil =>
      exact Run.single (by
        simp [lautProg, TM2.stepAux, lStk, update_lStk_inp, Converter.encFst])
  | cons b w =>
      have h := readW1_run M eIn eOut cs hcs w (bitEncode ws) xStk [b] v (some b, o.2)
      simp only [Converter.encFst, List.flatMap_cons, List.reverse_cons,
        List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp, update_lStk_w1Stk]

private theorem readW2_run (w rest xStk w1Stk w2Stk : List Bool) (v : M.σ)
    (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (w.length + 1)
      ⟨some (.inr .readW2), (v, o),
        lStk M (fun _ => []) (Converter.encFst w ++ false :: rest) [] xStk [] w1Stk w2Stk [] []
          [] [] [] [] [] []⟩
      ⟨some (.inr .checkEnd), (v, some false, o.2),
        lStk M (fun _ => []) rest [] xStk [] w1Stk (w.reverse ++ w2Stk) [] [] [] [] [] [] []
          []⟩ := by
  induction w generalizing w2Stk o with
  | nil =>
      exact Run.single (by
        simp [lautProg, TM2.stepAux, lStk, update_lStk_inp, Converter.encFst])
  | cons b w ih =>
      have h := ih (b :: w2Stk) (some b, o.2)
      simp only [Converter.encFst, List.flatMap_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp, update_lStk_w2Stk]

private theorem checkW2_cons_run (w : List Bool) (ws : List (List Bool)) (xStk w1Stk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (w.length + 1)
      ⟨some (.inr .checkW2), (v, o),
        lStk M (fun _ => []) (bitEncode (w :: ws)) [] xStk [] w1Stk [] [] [] [] [] [] [] [] []⟩
      ⟨some (.inr .checkEnd), (v, some false, o.2),
        lStk M (fun _ => []) (bitEncode ws) [] xStk [] w1Stk w.reverse [] [] [] [] [] [] []
          []⟩ := by
  rw [bitEncode_list_listBool_cons]
  cases w with
  | nil =>
      exact Run.single (by
        simp [lautProg, TM2.stepAux, lStk, update_lStk_inp, Converter.encFst])
  | cons b w =>
      have h := readW2_run M eIn eOut cs hcs w (bitEncode ws) xStk w1Stk [b] v (some b, o.2)
      simp only [Converter.encFst, List.flatMap_cons, List.reverse_cons,
        List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp, update_lStk_w2Stk]

/-! ##### Horner unary evaluation and parameter building runs -/

private theorem hMulCopy_run (j : Fin cs.length) (xStk xBuf w1Stk w2Stk mStk mBuf : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (xStk.length + 1)
      ⟨some (.inr (.hMulCopy j)), (v, o),
        lStk M (fun _ => []) [] [] xStk xBuf w1Stk w2Stk [] mStk mBuf [] [] [] [] []⟩
      ⟨some (.inr (.hMulRest j)), (v, none, o.2),
        lStk M (fun _ => []) [] [] [] (xStk.reverse ++ xBuf) w1Stk w2Stk [] mStk
          (List.replicate xStk.length true ++ mBuf) [] [] [] [] []⟩ := by
  induction xStk generalizing xBuf mBuf o with
  | nil =>
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_xStk])
  | cons b xStk ih =>
      have h := ih (b :: xBuf) (true :: mBuf) (some b, o.2)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, List.replicate_succ'] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_xStk, update_lStk_xBuf,
        update_lStk_mBuf]

private theorem hMulRest_run (j : Fin cs.length) (xBuf xStk w1Stk w2Stk mStk mBuf : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (xBuf.length + 1)
      ⟨some (.inr (.hMulRest j)), (v, o),
        lStk M (fun _ => []) [] [] xStk xBuf w1Stk w2Stk [] mStk mBuf [] [] [] [] []⟩
      ⟨some (.inr (.hMulPop j)), (v, none, o.2),
        lStk M (fun _ => []) [] [] (xBuf.reverse ++ xStk) [] w1Stk w2Stk [] mStk mBuf
          [] [] [] [] []⟩ := by
  induction xBuf generalizing xStk o with
  | nil =>
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_xBuf])
  | cons b xBuf ih =>
      have h := ih (b :: xStk) (some b, o.2)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_xBuf, update_lStk_xStk]

private theorem hMulPop_run (j : Fin cs.length) (acc : ℕ) (xStk w1Stk w2Stk mBuf : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (acc * (2 * xStk.length + 3) + 1)
      ⟨some (.inr (.hMulPop j)), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] (List.replicate acc true) mBuf
          [] [] [] [] []⟩
      ⟨some (.inr (.hMove j)), (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] []
          (List.replicate (acc * xStk.length + cs[j.1]'j.2) true ++ mBuf) [] [] [] [] []⟩ := by
  induction acc generalizing mBuf o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero]
      refine Run.single ?_
      simp [lautProg, TM2.stepAux, lStk, update_lStk_mStk, stepAux_pushN, update_lStk_mBuf]
  | succ acc ih =>
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr (.hMulPop j)), (v, o),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] (true :: List.replicate acc true)
              mBuf [] [] [] [] []⟩ =
          some ⟨some (.inr (.hMulCopy j)), (v, some true, o.2),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] (List.replicate acc true)
              mBuf [] [] [] [] []⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_mStk]
      have h2 := hMulCopy_run M eIn eOut cs hcs j xStk [] w1Stk w2Stk
        (List.replicate acc true) mBuf v (some true, o.2)
      have h3 := hMulRest_run M eIn eOut cs hcs j xStk.reverse [] w1Stk w2Stk
        (List.replicate acc true) (List.replicate xStk.length true ++ mBuf) v (none, o.2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have h4 := ih (List.replicate xStk.length true ++ mBuf) (none, o.2)
      have hcomb := Run.head h1 ((h2.trans h3).trans h4)
      have hrep : List.replicate (acc * xStk.length + cs[j.1]'j.2) true ++
            (List.replicate xStk.length true ++ mBuf) =
          List.replicate ((acc + 1) * xStk.length + cs[j.1]'j.2) true ++ mBuf := by
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2; ring
      rw [hrep] at hcomb
      exact hcomb.of_eq (by ring)

private theorem hMove_run (j : Fin cs.length) (m n : ℕ) (xStk w1Stk w2Stk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (m + 1)
      ⟨some (.inr (.hMove j)), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
          (List.replicate n true) (List.replicate m true) [] [] [] [] []⟩
      ⟨some (if h : j.1 + 1 < cs.length then .inr (.hMulPop ⟨j.1 + 1, h⟩) else .inr .buildKS),
        (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
          (List.replicate (m + n) true) [] [] [] [] [] []⟩ := by
  induction m generalizing n o with
  | zero =>
      simp only [Nat.zero_add, List.replicate_zero]
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_mBuf])
  | succ m ih =>
      have h := ih (n + 1) (some true, o.2)
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr (.hMove j)), (v, o),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
              (List.replicate n true) (true :: List.replicate m true) [] [] [] [] []⟩ =
          some ⟨some (.inr (.hMove j)), (v, some true, o.2),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
              (true :: List.replicate n true) (List.replicate m true) [] [] [] [] []⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_mBuf, update_lStk_mStk]
      have hadd : m + (n + 1) = m + 1 + n := by omega
      rw [hadd] at h
      exact Run.head h1 h

private theorem horner_from_run (j : ℕ) (hj : j < cs.length) (acc : ℕ)
    (xStk w1Stk w2Stk : List Bool) (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (hornerSteps (cs.drop j) acc xStk.length)
      ⟨some (.inr (.hMulPop ⟨j, hj⟩)), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] (List.replicate acc true) []
          [] [] [] [] []⟩
      ⟨some (.inr .buildKS), (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
          (List.replicate (hornerEval (cs.drop j) acc xStk.length) true) [] [] [] [] [] []⟩ := by
  have hdec : ∀ rem, rem = cs.length - j →
      ∀ (acc : ℕ) (o : Option Bool × Bool),
        LRun M eIn eOut cs hcs (hornerSteps (cs.drop j) acc xStk.length)
          ⟨some (.inr (.hMulPop ⟨j, hj⟩)), (v, o),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] (List.replicate acc true) []
              [] [] [] [] []⟩
          ⟨some (.inr .buildKS), (v, none, o.2),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
              (List.replicate (hornerEval (cs.drop j) acc xStk.length) true) []
              [] [] [] [] []⟩ := by
    intro rem
    induction rem generalizing j with
    | zero => intro hrem; omega
    | succ rem ih =>
        intro hrem acc o
        have hdrop : cs.drop j = cs[j]'hj :: cs.drop (j + 1) := List.drop_eq_getElem_cons hj
        rw [hdrop]
        simp only [hornerSteps, hornerEval]
        have h1 := hMulPop_run M eIn eOut cs hcs ⟨j, hj⟩ acc xStk w1Stk w2Stk [] v o
        simp only [List.append_nil] at h1
        have h2 := hMove_run M eIn eOut cs hcs ⟨j, hj⟩ (acc * xStk.length + cs[j]'hj) 0
          xStk w1Stk w2Stk v (none, o.2)
        simp only [Nat.add_zero] at h2
        have h12 := h1.trans h2
        by_cases hnext : j + 1 < cs.length
        · simp only [hnext, ↓reduceDIte] at h12
          have hrec := ih (j + 1) hnext (by omega) (acc * xStk.length + cs[j]'hj) (none, o.2)
          exact (h12.trans hrec).of_eq (by omega)
        · simp only [hnext, ↓reduceDIte] at h12
          have hnil : cs.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
          rw [hnil]
          simp only [hornerSteps, hornerEval, Nat.add_zero]
          exact h12
  exact hdec (cs.length - j) rfl acc o

private theorem buildKS_run (m mb kAcc sAcc : ℕ) (xStk w1Stk w2Stk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (m + 1)
      ⟨some (.inr .buildKS), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
          (List.replicate m true) (List.replicate mb true) (List.replicate kAcc true) []
          (List.replicate sAcc true) [] []⟩
      ⟨some (.inr .restoreMInit), (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
          [] (List.replicate (m + mb) true)
          (List.replicate (156 * m + 13 + kAcc) true) []
          (List.replicate (13 * m + 1 + sAcc) true) [] []⟩ := by
  induction m generalizing mb kAcc sAcc o with
  | zero =>
      simp only [Nat.zero_add, mul_zero, List.replicate_zero]
      refine Run.single ?_
      simp only [lautProg, TM2.stepAux, lStk, update_lStk_mStk, stepAux_pushN, update_lStk_sStk,
        update_lStk_kStk, ← List.replicate_add]
      rfl
  | succ m ih =>
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .buildKS), (v, o),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
              (true :: List.replicate m true) (List.replicate mb true)
              (List.replicate kAcc true) [] (List.replicate sAcc true) [] []⟩ =
          some ⟨some (.inr .buildKS), (v, some true, o.2),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
              (List.replicate m true) (List.replicate (mb + 1) true)
              (List.replicate (156 + kAcc) true) [] (List.replicate (13 + sAcc) true) [] []⟩ := by
        simp only [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_mStk, update_lStk_mBuf,
          stepAux_pushN, update_lStk_sStk, update_lStk_kStk]
        rw [← List.replicate_add, ← List.replicate_add]
        rfl
      have h2 := ih (mb + 1) (156 + kAcc) (13 + sAcc) (some true, o.2)
      have hm1 : m + (mb + 1) = m + 1 + mb := by omega
      have hk1 : 156 * m + 13 + (156 + kAcc) = 156 * (m + 1) + 13 + kAcc := by omega
      have hs1 : 13 * m + 1 + (13 + sAcc) = 13 * (m + 1) + 1 + sAcc := by omega
      rw [hm1, hk1, hs1] at h2
      exact Run.head h1 h2

private theorem restoreMInit_run (mb m : ℕ) (xStk w1Stk w2Stk kStk sStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (mb + 1)
      ⟨some (.inr .restoreMInit), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
          (List.replicate m true) (List.replicate mb true) kStk [] sStk [] []⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
          (List.replicate (mb + m) true) [] kStk [] sStk [] []⟩ := by
  induction mb generalizing m o with
  | zero =>
      simp only [Nat.zero_add, List.replicate_zero]
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_mBuf])
  | succ mb ih =>
      have h := ih (m + 1) (some true, o.2)
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .restoreMInit), (v, o),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
              (List.replicate m true) (true :: List.replicate mb true) kStk [] sStk [] []⟩ =
          some ⟨some (.inr .restoreMInit), (v, some true, o.2),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk []
              (true :: List.replicate m true) (List.replicate mb true) kStk [] sStk [] []⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_mBuf, update_lStk_mStk]
      have hadd : mb + (m + 1) = mb + 1 + m := by omega
      rw [hadd] at h
      exact Run.head h1 h

/-! ##### Single trial runs (`xorEmit`, `restoreM`, `emitX`, `restoreX`, subroutine `M`) -/

private theorem xorEmit_run (m mb : ℕ) (acc : List (M.Γ M.k₀))
    (xStk w1Stk w2Stk w2Buf kStk kBuf sStk yesStk noStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (m + 1)
      ⟨some (.inr .xorEmit), (v, o),
        lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk [] w1Stk w2Stk w2Buf
          (List.replicate m true) (List.replicate mb true) kStk kBuf sStk yesStk noStk⟩
      ⟨some (.inr .restoreM), (v, none, false),
        lStk M (update (fun _ => []) M.k₀
          (eIn false ::
            (Converter.encSnd (xorList (takePad m w1Stk) (takePad m w2Stk)).reverse).map eIn ++
              acc))
          [] [] xStk [] (w1Stk.drop m) (w2Stk.drop m) ((takePad m w2Stk).reverse ++ w2Buf)
          [] (List.replicate (m + mb) true) kStk kBuf sStk yesStk noStk⟩ := by
  induction m generalizing mb acc w1Stk w2Stk w2Buf o with
  | zero =>
      simp only [Nat.zero_add, List.replicate_zero, List.drop_zero, takePad, xorList,
        List.reverse_nil, Converter.encSnd, List.flatMap_nil, List.map_nil, List.nil_append]
      exact Run.single (by
        simp [lautProg, TM2.stepAux, lStk, update_lStk_mStk, update_lStk_inl])
  | succ m ih =>
      have hstep : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .xorEmit), (v, o),
            lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk [] w1Stk w2Stk w2Buf
              (true :: List.replicate m true) (List.replicate mb true) kStk kBuf sStk
              yesStk noStk⟩ =
          some ⟨some (.inr .xorEmit),
            (v, w1Stk.head?, w2Stk.headD false),
            lStk M (update (fun _ => []) M.k₀
              (eIn true :: eIn (xor (w1Stk.headD false) (w2Stk.headD false)) :: eIn false :: acc))
              [] [] xStk [] w1Stk.tail w2Stk.tail (w2Stk.headD false :: w2Buf)
              (List.replicate m true) (true :: List.replicate mb true) kStk kBuf sStk
              yesStk noStk⟩ := by
        cases w1Stk <;> cases w2Stk <;>
          simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_mStk, update_lStk_mBuf,
            update_lStk_w1Stk, update_lStk_w2Stk, update_lStk_w2Buf, update_lStk_inl]
      have hrec := ih (mb + 1)
        (eIn true :: eIn (xor (w1Stk.headD false) (w2Stk.headD false)) :: eIn false :: acc)
        w1Stk.tail w2Stk.tail (w2Stk.headD false :: w2Buf) (w1Stk.head?, w2Stk.headD false)
      have hcomb := Run.head hstep hrec
      have hmb : m + (mb + 1) = m + 1 + mb := by omega
      have hw1d : w1Stk.tail.drop m = w1Stk.drop (m + 1) := by cases w1Stk <;> simp
      have hw2d : w2Stk.tail.drop m = w2Stk.drop (m + 1) := by cases w2Stk <;> simp
      have hw2p : (takePad m w2Stk.tail).reverse ++ w2Stk.headD false :: w2Buf =
          (takePad (m + 1) w2Stk).reverse ++ w2Buf := by
        cases w2Stk <;> simp [takePad, List.reverse_cons, List.append_assoc]
      have hacc : (Converter.encSnd (xorList (takePad m w1Stk.tail)
            (takePad m w2Stk.tail)).reverse).map eIn ++
            (eIn true :: eIn (xor (w1Stk.headD false) (w2Stk.headD false)) :: eIn false :: acc) =
          (Converter.encSnd (xorList (takePad (m + 1) w1Stk)
            (takePad (m + 1) w2Stk)).reverse).map eIn ++ acc := by
        cases w1Stk <;> cases w2Stk <;>
          simp [takePad, xorList, Converter.encSnd, List.reverse_cons, List.flatMap_append,
            List.map_append, List.append_assoc]
      rw [hmb, hw1d, hw2d, hw2p] at hcomb
      rw [List.cons_append] at hcomb ⊢
      rw [hacc] at hcomb
      exact hcomb

private theorem restoreM_run (mb m : ℕ) (acc : List (M.Γ M.k₀))
    (xStk w1Stk w2Stk w2Buf kStk kBuf sStk yesStk noStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (mb + 1)
      ⟨some (.inr .restoreM), (v, o),
        lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk [] w1Stk w2Stk w2Buf
          (List.replicate m true) (List.replicate mb true) kStk kBuf sStk yesStk noStk⟩
      ⟨some (.inr .emitX), (v, none, o.2),
        lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk [] w1Stk w2Stk w2Buf
          (List.replicate (mb + m) true) [] kStk kBuf sStk yesStk noStk⟩ := by
  induction mb generalizing m o with
  | zero =>
      simp only [Nat.zero_add, List.replicate_zero]
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_mBuf])
  | succ mb ih =>
      have h := ih (m + 1) (some true, o.2)
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .restoreM), (v, o),
            lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk [] w1Stk w2Stk w2Buf
              (List.replicate m true) (true :: List.replicate mb true) kStk kBuf sStk
              yesStk noStk⟩ =
          some ⟨some (.inr .restoreM), (v, some true, o.2),
            lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk [] w1Stk w2Stk w2Buf
              (true :: List.replicate m true) (List.replicate mb true) kStk kBuf sStk
              yesStk noStk⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_mBuf, update_lStk_mStk]
      have hadd : mb + (m + 1) = mb + 1 + m := by omega
      rw [hadd] at h
      exact Run.head h1 h

private theorem emitX_run (xStk xBuf : List Bool) (acc : List (M.Γ M.k₀))
    (w1Stk w2Stk w2Buf mStk kStk kBuf sStk yesStk noStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (xStk.length + 1)
      ⟨some (.inr .emitX), (v, o),
        lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk xBuf w1Stk w2Stk w2Buf mStk []
          kStk kBuf sStk yesStk noStk⟩
      ⟨some (.inr .restoreX), (v, none, o.2),
        lStk M (update (fun _ => []) M.k₀ ((Converter.encFst xStk.reverse).map eIn ++ acc))
          [] [] [] (xStk.reverse ++ xBuf) w1Stk w2Stk w2Buf mStk [] kStk kBuf sStk
          yesStk noStk⟩ := by
  induction xStk generalizing xBuf acc o with
  | nil =>
      exact Run.single (by
        simp [lautProg, TM2.stepAux, lStk, update_lStk_xStk, Converter.encFst])
  | cons b xStk ih =>
      have h := ih (b :: xBuf)
        (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc) (some b, o.2)
      simp only [Converter.encFst, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_xStk, update_lStk_xBuf,
        update_lStk_inl]

private theorem restoreX_run (xBuf xStk : List Bool) (acc : List (M.Γ M.k₀))
    (w1Stk w2Stk w2Buf mStk kStk kBuf sStk yesStk noStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (xBuf.length + 1)
      ⟨some (.inr .restoreX), (v, o),
        lStk M (update (fun _ => []) M.k₀ acc) [] [] xStk xBuf w1Stk w2Stk w2Buf mStk []
          kStk kBuf sStk yesStk noStk⟩
      ⟨some (.inl M.main), (v, none, false),
        lStk M (update (fun _ => []) M.k₀ acc) [] [] (xBuf.reverse ++ xStk) [] w1Stk w2Stk w2Buf
          mStk [] kStk kBuf sStk yesStk noStk⟩ := by
  induction xBuf generalizing xStk o with
  | nil =>
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_xBuf])
  | cons b xBuf ih =>
      have h := ih (b :: xStk) (some b, o.2)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_xBuf, update_lStk_xStk]

private theorem restoreK_run (kb k : ℕ)
    (xStk w1Stk w2Stk w2Buf mStk sStk yesStk noStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (kb + 1)
      ⟨some (.inr .restoreK), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk w2Buf mStk []
          (List.replicate k true) (List.replicate kb true) sStk yesStk noStk⟩
      ⟨some (.inr .restoreW2), (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk w2Buf mStk []
          (List.replicate (kb + k) true) [] sStk yesStk noStk⟩ := by
  induction kb generalizing k o with
  | zero =>
      simp only [Nat.zero_add, List.replicate_zero]
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_kBuf])
  | succ kb ih =>
      have h := ih (k + 1) (some true, o.2)
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .restoreK), (v, o),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk w2Buf mStk []
              (List.replicate k true) (true :: List.replicate kb true) sStk yesStk noStk⟩ =
          some ⟨some (.inr .restoreK), (v, some true, o.2),
            lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk w2Buf mStk []
              (true :: List.replicate k true) (List.replicate kb true) sStk yesStk noStk⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_kBuf, update_lStk_kStk]
      have hadd : kb + (k + 1) = kb + 1 + k := by omega
      rw [hadd] at h
      exact Run.head h1 h

private theorem restoreW2_run (w2Buf w2Stk : List Bool)
    (xStk w1Stk mStk kStk sStk yesStk noStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (w2Buf.length + 1)
      ⟨some (.inr .restoreW2), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk w2Buf mStk [] kStk [] sStk
          yesStk noStk⟩
      ⟨some (.inr .cmpMaj), (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk (w2Buf.reverse ++ w2Stk) [] mStk [] kStk []
          sStk yesStk noStk⟩ := by
  induction w2Buf generalizing w2Stk o with
  | nil =>
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_w2Buf])
  | cons b w2Buf ih =>
      have h := ih (b :: w2Stk) (some b, o.2)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_w2Buf, update_lStk_w2Stk]

private theorem drainNo_run (noStk : List Bool)
    (xStk w1Stk w2Stk mStk kStk sStk : List Bool)
    (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (noStk.length + 1)
      ⟨some (.inr .drainNo), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk [] noStk⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk [] []⟩ := by
  induction noStk generalizing o with
  | nil =>
      exact Run.single (by simp [lautProg, TM2.stepAux, lStk, update_lStk_noStk])
  | cons b noStk ih =>
      refine Run.head ?_ (ih (some b, o.2))
      simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_noStk]

private theorem cmpMaj_gt_run (y n : ℕ) (hlt : n < y)
    (xStk w1Stk w2Stk mStk kStk sStk : List Bool) (v : M.σ) (o : Option Bool × Bool) :
    LRun M eIn eOut cs hcs (n + 1)
      ⟨some (.inr .cmpMaj), (v, o),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
          (List.replicate y true) (List.replicate n true)⟩
      ⟨some (.inr (.clean true 0)), (v, some true, o.2),
        lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
          (List.replicate (y - n - 1) true) []⟩ := by
  induction n generalizing y o with
  | zero =>
      cases y with
      | zero => omega
      | succ y =>
          simp only [Nat.sub_zero, Nat.add_sub_cancel, List.replicate_zero]
          exact Run.single (by
            simp [lautProg, TM2.stepAux, lStk, update_lStk_noStk, update_lStk_yesStk,
              List.replicate_succ])
  | succ n ih =>
      cases y with
      | zero => omega
      | succ y =>
          have hstep : TM2.step (lautProg M eIn eOut cs hcs)
              ⟨some (.inr .cmpMaj), (v, o),
                lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
                  (true :: List.replicate y true) (true :: List.replicate n true)⟩ =
              some ⟨some (.inr .cmpMaj), (v, some true, o.2),
                lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
                  (List.replicate y true) (List.replicate n true)⟩ := by
            simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_noStk, update_lStk_yesStk]
          have hrec := ih y (by omega) (some true, o.2)
          have hsub : y + 1 - (n + 1) - 1 = y - n - 1 := by omega
          rw [hsub]
          exact Run.head hstep hrec

private theorem cmpMaj_le_run (y n : ℕ) (hle : y ≤ n)
    (xStk w1Stk w2Stk mStk kStk sStk : List Bool) (v : M.σ) (o : Option Bool × Bool) :
    ∃ s ≤ n + 2,
      LRun M eIn eOut cs hcs s
        ⟨some (.inr .cmpMaj), (v, o),
          lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
            (List.replicate y true) (List.replicate n true)⟩
        ⟨some (.inr .shiftLoop), (v, none, o.2),
          lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk [] []⟩ := by
  induction y generalizing n o with
  | zero =>
      cases n with
      | zero =>
          refine ⟨1, by omega, Run.single ?_⟩
          simp [lautProg, TM2.stepAux, lStk, update_lStk_noStk, update_lStk_yesStk]
      | succ n =>
          have h1 : TM2.step (lautProg M eIn eOut cs hcs)
              ⟨some (.inr .cmpMaj), (v, o),
                lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
                  [] (true :: List.replicate n true)⟩ =
              some ⟨some (.inr .drainNo), (v, none, o.2),
                lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
                  [] (List.replicate n true)⟩ := by
            simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_noStk, update_lStk_yesStk]
          have h2 := drainNo_run M eIn eOut cs hcs (List.replicate n true) xStk w1Stk w2Stk
            mStk kStk sStk v (none, o.2)
          simp only [List.length_replicate] at h2
          exact ⟨n + 1 + 1, by omega, Run.head h1 h2⟩
  | succ y ih =>
      cases n with
      | zero => omega
      | succ n =>
          have h1 : TM2.step (lautProg M eIn eOut cs hcs)
              ⟨some (.inr .cmpMaj), (v, o),
                lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
                  (true :: List.replicate y true) (true :: List.replicate n true)⟩ =
              some ⟨some (.inr .cmpMaj), (v, some true, o.2),
                lStk M (fun _ => []) [] [] xStk [] w1Stk w2Stk [] mStk [] kStk [] sStk
                  (List.replicate y true) (List.replicate n true)⟩ := by
            simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_noStk, update_lStk_yesStk]
          obtain ⟨s, hs, hrec⟩ := ih n (by omega) (some true, o.2)
          exact ⟨s + 1, by omega, Run.head h1 hrec⟩

/-! ##### Trial-loop and shift-loop simulation against `trialTally` and `shiftEval` -/

private theorem trialLoop_run {R : List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (cs : List ℕ) (hcs : 0 < cs.length)
    (x : List Bool) (m k kb y n : ℕ) (w1 w2 w2Buf sStk : List Bool)
    (o : Option Bool × Bool) :
    let T := hR.time.eval (6 * x.length + 3 * m + 1)
    ∃ s ≤ k * (2 * m + 2 * x.length + 6 + T) + 1,
      LRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs s
        ⟨some (.inr .trialLoop), (hR.tm.initialState, o),
          lStk hR.tm (fun _ => []) [] [] x.reverse [] w1 w2 w2Buf (List.replicate m true) []
            (List.replicate k true) (List.replicate kb true) sStk
            (List.replicate y true) (List.replicate n true)⟩
        ⟨some (.inr .restoreK), (hR.tm.initialState, none, false),
          lStk hR.tm (fun _ => []) [] [] x.reverse [] (w1.drop (k * m)) (w2.drop (k * m))
            ((takePad (k * m) w2).reverse ++ w2Buf) (List.replicate m true) []
            [] (List.replicate (k + kb) true) sStk
            (List.replicate (trialTally R x m k w1 w2 y n).1 true)
            (List.replicate (trialTally R x m k w1 w2 y n).2 true)⟩ := by
  intro T
  induction k generalizing kb y n w1 w2 w2Buf o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.drop_zero, takePad,
        List.reverse_nil, List.nil_append, trialTally]
      refine ⟨1, by omega, Run.single ?_⟩
      simp [lautProg, TM2.stepAux, lStk, update_lStk_kStk]
  | succ k ih =>
      let M := hR.tm
      let eIn := hR.inputAlphabet.symm
      let eOut := hR.outputAlphabet
      let r := (xorList (takePad m w1) (takePad m w2)).reverse
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .trialLoop), (M.initialState, o),
            lStk M (fun _ => []) [] [] x.reverse [] w1 w2 w2Buf (List.replicate m true) []
              (true :: List.replicate k true) (List.replicate kb true) sStk
              (List.replicate y true) (List.replicate n true)⟩ =
          some ⟨some (.inr .xorEmit), (M.initialState, some true, o.2),
            lStk M (fun _ => []) [] [] x.reverse [] w1 w2 w2Buf (List.replicate m true) []
              (List.replicate k true) (true :: List.replicate kb true) sStk
              (List.replicate y true) (List.replicate n true)⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_kStk, update_lStk_kBuf]
      have h2 := xorEmit_run M eIn eOut cs hcs m 0 [] x.reverse w1 w2 w2Buf
        (List.replicate k true) (true :: List.replicate kb true) sStk
        (List.replicate y true) (List.replicate n true) M.initialState (some true, o.2)
      simp only [Nat.add_zero, List.append_nil, List.replicate_zero, Function.update_eq_self_iff.mpr
        rfl] at h2
      have h3 := restoreM_run M eIn eOut cs hcs m 0
        (eIn false :: (Converter.encSnd r).map eIn) x.reverse (w1.drop m) (w2.drop m)
        ((takePad m w2).reverse ++ w2Buf) (List.replicate k true) (true :: List.replicate kb true)
        sStk (List.replicate y true) (List.replicate n true) M.initialState (none, false)
      simp only [Nat.add_zero, List.replicate_zero] at h3
      have h4 := emitX_run M eIn eOut cs hcs x.reverse []
        (eIn false :: (Converter.encSnd r).map eIn) (w1.drop m) (w2.drop m)
        ((takePad m w2).reverse ++ w2Buf) (List.replicate m true)
        (List.replicate k true) (true :: List.replicate kb true) sStk
        (List.replicate y true) (List.replicate n true) M.initialState (none, false)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
      have h5 := restoreX_run M eIn eOut cs hcs x []
        ((Converter.encFst x).map eIn ++ eIn false :: (Converter.encSnd r).map eIn)
        (w1.drop m) (w2.drop m) ((takePad m w2).reverse ++ w2Buf) (List.replicate m true)
        (List.replicate k true) (true :: List.replicate kb true) sStk
        (List.replicate y true) (List.replicate n true) M.initialState (none, false)
      simp only [List.append_nil] at h5
      have henc : (Converter.encFst x).map eIn ++ eIn false :: (Converter.encSnd r).map eIn =
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, r)).map eIn := by
        have hp : (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, r) =
            Converter.encFst x ++ false :: Converter.encSnd r := Converter.bitEncode_pair_eq x r
        rw [hp, List.map_append, List.map_cons]
      have hsub_len : ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
          (x, r)).length = 6 * x.length + 3 * m + 1 := by
        have hp : (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, r) =
            Converter.encFst x ++ false :: Converter.encSnd r := Converter.bitEncode_pair_eq x r
        have hr_len : r.length = m := by simp [r, length_xorList]
        rw [hp, List.length_append, List.length_cons]
        simp only [Converter.encFst, Converter.encSnd, List.length_flatMap, List.length_cons,
          List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, hr_len]
        omega
      let H : LStk → List Bool := fun j =>
        lStk M (fun _ => []) [] [] x.reverse [] (w1.drop m) (w2.drop m)
          ((takePad m w2).reverse ++ w2Buf) (List.replicate m true) []
          (List.replicate k true) (true :: List.replicate kb true) sStk
          (List.replicate y true) (List.replicate n true) (.inr j)
      obtain ⟨⟨sM, hrunM⟩, hsM⟩ := hR.outputsFun (x, r)
      have hsM_le : sM ≤ T := by
        change sM ≤ hR.time.eval _ at hsM
        rwa [hsub_len] at hsM
      have h6 : LRun M eIn eOut cs hcs sM
          (embL M cs.length H
            (initList M (((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
              (x, r)).map eIn)))
          (embL M cs.length H
            (haltList M (([R (x, r)] : List Bool).map hR.outputAlphabet.symm))) :=
        run_embL M eIn eOut cs hcs H hrunM
      have hinit_eq : embL M cs.length H
          (initList M (((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
            (x, r)).map eIn)) =
          ⟨some (.inl M.main), (M.initialState, none, false),
            lStk M (update (fun _ => []) M.k₀
              ((Converter.encFst x).map eIn ++ eIn false :: (Converter.encSnd r).map eIn))
              [] [] x.reverse [] (w1.drop m) (w2.drop m) ((takePad m w2).reverse ++ w2Buf)
              (List.replicate m true) [] (List.replicate k true) (true :: List.replicate kb true)
              sStk (List.replicate y true) (List.replicate n true)⟩ := by
        simp only [embL, labL, initList, henc]
        congr 1; funext j
        rcases j with j | j
        · by_cases hj : j = M.k₀
          · subst hj; simp [embStk, lStk]
          · simp [embStk, lStk, hj]
        · cases j <;> rfl
      have hhalt_eq : embL M cs.length H
          (haltList M (([R (x, r)] : List Bool).map hR.outputAlphabet.symm)) =
          ⟨some (.inr .readSubOut), (M.initialState, none, false),
            lStk M (update (fun _ => []) M.k₁ [hR.outputAlphabet.symm (R (x, r))])
              [] [] x.reverse [] (w1.drop m) (w2.drop m) ((takePad m w2).reverse ++ w2Buf)
              (List.replicate m true) [] (List.replicate k true) (true :: List.replicate kb true)
              sStk (List.replicate y true) (List.replicate n true)⟩ := by
        simp only [embL, labL, haltList, List.map_cons, List.map_nil]
        congr 1; funext j
        rcases j with j | j
        · by_cases hj : j = M.k₁
          · subst hj; simp [embStk, lStk]
          · simp [embStk, lStk, hj]
        · cases j <;> rfl
      rw [hinit_eq, hhalt_eq] at h6
      have hpre := ((((Run.head h1 h2).trans h3).trans h4).trans h5).trans h6
      have hkb : k + (kb + 1) = k + 1 + kb := by omega
      have hw1' : (w1.drop m).drop (k * m) = w1.drop ((k + 1) * m) := by
        rw [List.drop_drop, show m + k * m = (k + 1) * m by ring]
      have hw2' : (w2.drop m).drop (k * m) = w2.drop ((k + 1) * m) := by
        rw [List.drop_drop, show m + k * m = (k + 1) * m by ring]
      have hw2p' : (takePad (k * m) (w2.drop m)).reverse ++ ((takePad m w2).reverse ++ w2Buf) =
          (takePad ((k + 1) * m) w2).reverse ++ w2Buf := by
        rw [← List.append_assoc, ← List.reverse_append,
          show (k + 1) * m = m + k * m by ring, takePad_add]
      have hu : ∀ b : Bool, update (update (fun j : M.K => ([] : List (M.Γ j))) M.k₁
          [hR.outputAlphabet.symm b]) M.k₁ [] = fun _ => [] := by
        intro b; funext j; by_cases hj : j = M.k₁
        · subst hj; simp
        · simp [hj]
      cases hval : R (x, r) with
      | true =>
          simp only [hval] at hpre
          have h7 : TM2.step (lautProg M eIn eOut cs hcs)
              ⟨some (.inr .readSubOut), (M.initialState, none, false),
                lStk M (update (fun _ => []) M.k₁ [hR.outputAlphabet.symm true])
                  [] [] x.reverse [] (w1.drop m) (w2.drop m) ((takePad m w2).reverse ++ w2Buf)
                  (List.replicate m true) [] (List.replicate k true)
                  (true :: List.replicate kb true) sStk
                  (List.replicate y true) (List.replicate n true)⟩ =
              some ⟨some (.inr .trialLoop), (M.initialState, some true, false),
                lStk M (fun _ => []) [] [] x.reverse [] (w1.drop m) (w2.drop m)
                  ((takePad m w2).reverse ++ w2Buf) (List.replicate m true) []
                  (List.replicate k true) (true :: List.replicate kb true) sStk
                  (List.replicate (y + 1) true) (List.replicate n true)⟩ := by
            simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inl, update_lStk_yesStk,
              eOut, hu, List.replicate_succ]
          obtain ⟨sRest, hsRest, hrec⟩ := ih (kb + 1) (y + 1) n (w1.drop m) (w2.drop m)
            ((takePad m w2).reverse ++ w2Buf) (some true, false)
          have hcomb := hpre.trans (Run.head h7 hrec)
          have hres : trialTally R x m (k + 1) w1 w2 y n =
              trialTally R x m k (w1.drop m) (w2.drop m) (y + 1) n := by
            simp [trialTally, r, hval]
          rw [hkb, hw1', hw2', hw2p', ← hres] at hcomb
          refine ⟨m + 1 + 1 + (m + 1) + (x.length + 1) + (x.length + 1) + sM + (sRest + 1),
            ?_, hcomb⟩
          have hmul_step : (k + 1) * (2 * m + 2 * x.length + 6 + T) =
              k * (2 * m + 2 * x.length + 6 + T) + (2 * m + 2 * x.length + 6 + T) := by ring
          omega
      | false =>
          simp only [hval] at hpre
          have h7 : TM2.step (lautProg M eIn eOut cs hcs)
              ⟨some (.inr .readSubOut), (M.initialState, none, false),
                lStk M (update (fun _ => []) M.k₁ [hR.outputAlphabet.symm false])
                  [] [] x.reverse [] (w1.drop m) (w2.drop m) ((takePad m w2).reverse ++ w2Buf)
                  (List.replicate m true) [] (List.replicate k true)
                  (true :: List.replicate kb true) sStk
                  (List.replicate y true) (List.replicate n true)⟩ =
              some ⟨some (.inr .trialLoop), (M.initialState, some false, false),
                lStk M (fun _ => []) [] [] x.reverse [] (w1.drop m) (w2.drop m)
                  ((takePad m w2).reverse ++ w2Buf) (List.replicate m true) []
                  (List.replicate k true) (true :: List.replicate kb true) sStk
                  (List.replicate y true) (List.replicate (n + 1) true)⟩ := by
            simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inl, update_lStk_noStk,
              eOut, hu, List.replicate_succ]
          obtain ⟨sRest, hsRest, hrec⟩ := ih (kb + 1) y (n + 1) (w1.drop m) (w2.drop m)
            ((takePad m w2).reverse ++ w2Buf) (some false, false)
          have hcomb := hpre.trans (Run.head h7 hrec)
          have hres : trialTally R x m (k + 1) w1 w2 y n =
              trialTally R x m k (w1.drop m) (w2.drop m) y (n + 1) := by
            simp [trialTally, r, hval]
          rw [hkb, hw1', hw2', hw2p', ← hres] at hcomb
          refine ⟨m + 1 + 1 + (m + 1) + (x.length + 1) + (x.length + 1) + sM + (sRest + 1),
            ?_, hcomb⟩
          have hmul_step : (k + 1) * (2 * m + 2 * x.length + 6 + T) =
              k * (2 * m + 2 * x.length + 6 + T) + (2 * m + 2 * x.length + 6 + T) := by ring
          omega

private theorem shiftLoop_run {R : List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (cs : List ℕ) (hcs : 0 < cs.length)
    (x : List Bool) (m k s : ℕ) (w1 w2 : List Bool) (o : Option Bool × Bool) :
    let T := hR.time.eval (6 * x.length + 3 * m + 1)
    let perShift := k * (2 * m + 2 * x.length + 6 + T) + 2 * k + k * m + 7
    ∃ steps ≤ s * perShift + x.length + w1.length + max (k * m) w2.length + m + 2 * k + s + 15,
      LRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs steps
        ⟨some (.inr .shiftLoop), (hR.tm.initialState, o),
          lStk hR.tm (fun _ => []) [] [] x.reverse [] w1 w2 [] (List.replicate m true) []
            (List.replicate k true) [] (List.replicate s true) [] []⟩
        ⟨none, (hR.tm.initialState, none, false),
          lStk hR.tm (fun _ => []) [] [shiftEval R x m k s w1 w2] [] [] [] [] [] [] [] [] [] []
            [] []⟩ := by
  intro T perShift
  let M := hR.tm
  let eIn := hR.inputAlphabet.symm
  let eOut := hR.outputAlphabet
  induction s generalizing w1 w2 o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, shiftEval]
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .shiftLoop), (M.initialState, o),
            lStk M (fun _ => []) [] [] x.reverse [] w1 w2 [] (List.replicate m true) []
              (List.replicate k true) [] [] [] []⟩ =
          some ⟨some (.inr (.clean false 0)), (M.initialState, none, o.2),
            lStk M (fun _ => []) [] [] x.reverse [] w1 w2 [] (List.replicate m true) []
              (List.replicate k true) [] [] [] []⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_sStk]
      have h2 := clean_all_run M eIn eOut cs hcs false M.initialState (none, o.2)
        [] x.reverse [] w1 w2 [] (List.replicate m true) [] (List.replicate k true) [] [] [] []
      refine ⟨_, ?_, Run.head h1 h2⟩
      simp only [List.length_nil, List.length_reverse, List.length_replicate]
      omega
  | succ s ih =>
      have h1 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .shiftLoop), (M.initialState, o),
            lStk M (fun _ => []) [] [] x.reverse [] w1 w2 [] (List.replicate m true) []
              (List.replicate k true) [] (true :: List.replicate s true) [] []⟩ =
          some ⟨some (.inr .trialLoop), (M.initialState, some true, o.2),
            lStk M (fun _ => []) [] [] x.reverse [] w1 w2 [] (List.replicate m true) []
              (List.replicate k true) [] (List.replicate s true) [] []⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_sStk]
      obtain ⟨sT, hsT, h2⟩ := trialLoop_run hR cs hcs x m k 0 0 0 w1 w2 []
        (List.replicate s true) (some true, o.2)
      simp only [Nat.add_zero, List.append_nil, List.replicate_zero] at h2
      have h3 := restoreK_run M eIn eOut cs hcs k 0 x.reverse (w1.drop (k * m)) (w2.drop (k * m))
        (takePad (k * m) w2).reverse (List.replicate m true) (List.replicate s true)
        (List.replicate (trialTally R x m k w1 w2 0 0).1 true)
        (List.replicate (trialTally R x m k w1 w2 0 0).2 true) M.initialState (none, false)
      simp only [Nat.add_zero, List.replicate_zero] at h3
      have h4 := restoreW2_run M eIn eOut cs hcs (takePad (k * m) w2).reverse (w2.drop (k * m))
        x.reverse (w1.drop (k * m)) (List.replicate m true) (List.replicate k true)
        (List.replicate s true)
        (List.replicate (trialTally R x m k w1 w2 0 0).1 true)
        (List.replicate (trialTally R x m k w1 w2 0 0).2 true) M.initialState (none, false)
      simp only [List.reverse_reverse, List.length_reverse, length_takePad] at h4
      have hsum := trialTally_sum R x m k w1 w2 0 0
      set w2' := takePad (k * m) w2 ++ w2.drop (k * m)
      have hw2'_eq : w2'.length = max (k * m) w2.length := by
        simp only [w2', List.length_append, length_takePad, List.length_drop]
        omega
      have hw1'_len : (w1.drop (k * m)).length ≤ w1.length := by simp
      simp only [shiftEval]
      by_cases hgt : (trialTally R x m k w1 w2 0 0).2 < (trialTally R x m k w1 w2 0 0).1
      · simp only [hgt, ↓reduceIte]
        have h5 := cmpMaj_gt_run M eIn eOut cs hcs
          (trialTally R x m k w1 w2 0 0).1 (trialTally R x m k w1 w2 0 0).2 hgt
          x.reverse (w1.drop (k * m)) w2' (List.replicate m true) (List.replicate k true)
          (List.replicate s true) M.initialState (none, false)
        have h6 := clean_all_run M eIn eOut cs hcs true M.initialState (some true, false)
          [] x.reverse [] (w1.drop (k * m)) w2' [] (List.replicate m true) []
          (List.replicate k true) [] (List.replicate s true)
          (List.replicate ((trialTally R x m k w1 w2 0 0).1 -
            (trialTally R x m k w1 w2 0 0).2 - 1) true) []
        have hfull := ((((Run.head h1 h2).trans h3).trans h4).trans h5).trans h6
        refine ⟨_, ?_, hfull⟩
        simp only [List.length_nil, List.length_reverse, List.length_replicate, hw2'_eq]
        have hmul : (s + 1) * perShift = s * perShift + perShift := by ring
        dsimp only [T, perShift] at hmul hsT ⊢
        omega
      · simp only [hgt, ↓reduceIte]
        obtain ⟨sC, hsC, h5⟩ := cmpMaj_le_run M eIn eOut cs hcs
          (trialTally R x m k w1 w2 0 0).1 (trialTally R x m k w1 w2 0 0).2 (by omega)
          x.reverse (w1.drop (k * m)) w2' (List.replicate m true) (List.replicate k true)
          (List.replicate s true) M.initialState (none, false)
        obtain ⟨sRest, hsRest, h6⟩ := ih (w1.drop (k * m)) w2' (none, false)
        have hfull := ((((Run.head h1 h2).trans h3).trans h4).trans h5).trans h6
        refine ⟨_, ?_, hfull⟩
        have hmul : (s + 1) * perShift = s * perShift + perShift := by ring
        have hmax_idem : max (k * m) w2'.length = max (k * m) w2.length := by
          rw [hw2'_eq]; omega
        rw [hmax_idem] at hsRest
        dsimp only [T, perShift] at hmul hsT hsRest ⊢
        omega

/-! ##### Full execution and polynomial time bound of `lautTM` -/

private noncomputable def lautTimePoly (p Q Tsub : Polynomial ℕ) : Polynomial ℕ :=
  let sP := Polynomial.C 13 * p + Polynomial.C 1
  let kP := Polynomial.C 156 * p + Polynomial.C 13
  let tComp := Tsub.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 1)
  let perShift := kP * (Polynomial.C 2 * p + Polynomial.C 2 * Polynomial.X + Polynomial.C 6 +
    tComp) + Polynomial.C 2 * kP + kP * p + Polynomial.C 7
  Polynomial.C 10 * Polynomial.X + Q + sP * perShift + kP * p + Polynomial.C 4 * p +
    Polynomial.C 2 * kP + sP + Polynomial.C 100

private theorem lautTM_full_run (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (Q : Polynomial ℕ) (hQ : ∀ n, hornerSteps (hornerCoeffs p) 0 n ≤ Q.eval n)
    (x : List Bool) (ws : List (List Bool)) :
    let cs := hornerCoeffs p
    have hcs : 0 < cs.length := by simp [cs, hornerCoeffs]
    let N := ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
      (x, ws)).length
    ∃ steps ≤ (lautTimePoly p Q hR.time).eval N,
      LRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs steps
        (initList (lautTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs)
          ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, ws)))
        (haltList (lautTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs)
          [lautVerifier p R (x, ws)]) := by
  intro cs hcs N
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
  have hinit : initList (lautTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs)
      ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, ws)) =
      ⟨some (.inr .readX), (M.initialState, none, false),
        lStk M (fun _ => []) (Converter.encFst x ++ false :: bitEncode ws) [] [] [] [] [] [] []
          [] [] [] [] [] []⟩ := by
    unfold initList; rw [henc_in]; congr 1; funext j
    rcases j with j | j
    · simp [lautTM, lStk]
    · cases j
      · simp [lautTM, lStk]; rfl
      all_goals simp [lautTM, lStk]
  have hhalt : ∀ b : Bool,
      haltList (lautTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs) [b] =
      ⟨none, (M.initialState, none, false),
        lStk M (fun _ => []) [] [b] [] [] [] [] [] [] [] [] [] [] [] []⟩ := by
    intro b; unfold haltList; congr 1; funext j
    rcases j with j | j
    · simp [lautTM, lStk]
    · cases j
      · simp [lautTM, lStk]
      · simp [lautTM, lStk]; rfl
      all_goals simp [lautTM, lStk]
  have hpoly_ge_base : 10 * N + 100 ≤ (lautTimePoly p Q hR.time).eval N := by
    simp only [lautTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    omega
  rw [hinit]
  have h1 := readX_run M eIn eOut cs hcs x (bitEncode ws) [] M.initialState (none, false)
  simp only [List.append_nil] at h1
  cases ws with
  | nil =>
      have h2 : TM2.step (lautProg M eIn eOut cs hcs)
          ⟨some (.inr .checkW1), (M.initialState, some false, false),
            lStk M (fun _ => []) [] [] x.reverse [] [] [] [] [] [] [] [] [] [] []⟩ =
          some ⟨some (.inr (.clean false 0)), (M.initialState, none, false),
            lStk M (fun _ => []) [] [] x.reverse [] [] [] [] [] [] [] [] [] [] []⟩ := by
        simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp]
      have h3 := clean_all_run M eIn eOut cs hcs false M.initialState (none, false)
        [] x.reverse [] [] [] [] [] [] [] [] [] [] []
      have hfull := h1.trans (Run.head h2 h3)
      simp only [lautVerifier, hhalt]
      refine ⟨_, ?_, hfull⟩
      simp only [List.length_nil, List.length_reverse]
      omega
  | cons w1 ws1 =>
      have hlen_w1 : (Converter.encFst w1).length = 6 * w1.length := by
        simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
          List.map_const', List.sum_replicate, smul_eq_mul]
        omega
      have hw1_bd : w1.length ≤ N := by
        rw [hN_eq, bitEncode_list_listBool_cons, List.length_append, List.length_cons, hlen_w1]
        omega
      have h2 := checkW1_cons_run M eIn eOut cs hcs w1 ws1 x.reverse M.initialState
        (some false, false)
      cases ws1 with
      | nil =>
          have h3 : TM2.step (lautProg M eIn eOut cs hcs)
              ⟨some (.inr .checkW2), (M.initialState, some false, false),
                lStk M (fun _ => []) [] [] x.reverse [] w1.reverse [] [] [] [] [] [] [] [] []⟩ =
              some ⟨some (.inr (.clean false 0)), (M.initialState, none, false),
                lStk M (fun _ => []) [] [] x.reverse [] w1.reverse [] [] [] [] [] [] [] [] []⟩ := by
            simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp]
          have h4 := clean_all_run M eIn eOut cs hcs false M.initialState (none, false)
            [] x.reverse [] w1.reverse [] [] [] [] [] [] [] [] []
          have hfull := (h1.trans h2).trans (Run.head h3 h4)
          simp only [lautVerifier, hhalt]
          refine ⟨_, ?_, hfull⟩
          simp only [List.length_nil, List.length_reverse]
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
          have h3 := checkW2_cons_run M eIn eOut cs hcs w2 ws2 x.reverse w1.reverse
            M.initialState (some false, false)
          cases ws2 with
          | nil =>
              have h4 : TM2.step (lautProg M eIn eOut cs hcs)
                  ⟨some (.inr .checkEnd), (M.initialState, some false, false),
                    lStk M (fun _ => []) [] [] x.reverse [] w1.reverse w2.reverse [] [] [] [] []
                      [] [] []⟩ =
                  some ⟨some (.inr (.hMulPop ⟨0, hcs⟩)), (M.initialState, none, false),
                    lStk M (fun _ => []) [] [] x.reverse [] w1.reverse w2.reverse [] [] [] [] []
                      [] [] []⟩ := by
                simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp]
              have h5 := horner_from_run M eIn eOut cs hcs 0 hcs 0 x.reverse w1.reverse w2.reverse
                M.initialState (none, false)
              simp only [List.drop_zero, List.length_reverse, List.replicate_zero] at h5
              set m := p.eval x.length
              rw [show hornerEval cs 0 x.length = m from hornerEval_coeffs p x.length] at h5
              have h6 := buildKS_run M eIn eOut cs hcs m 0 0 0 x.reverse w1.reverse w2.reverse
                M.initialState (none, false)
              simp only [Nat.add_zero, List.replicate_zero] at h6
              have h7 := restoreMInit_run M eIn eOut cs hcs m 0 x.reverse w1.reverse w2.reverse
                (List.replicate (156 * m + 13) true) (List.replicate (13 * m + 1) true)
                M.initialState (none, false)
              simp only [Nat.add_zero, List.replicate_zero] at h7
              obtain ⟨sLoop, hsLoop, h8⟩ := shiftLoop_run hR cs hcs x m (156 * m + 13)
                (13 * m + 1) w1.reverse w2.reverse (none, false)
              have hfull := ((((((h1.trans h2).trans h3).trans (Run.head h4 h5)).trans
                h6).trans h7).trans h8)
              simp only [lautVerifier, hhalt]
              refine ⟨_, ?_, hfull⟩
              have hmN : m ≤ p.eval N := TM2Composition.eval_mono p hxN
              have hQN : hornerSteps cs 0 x.length ≤ Q.eval N :=
                (hQ x.length).trans (TM2Composition.eval_mono Q hxN)
              have hTN : hR.time.eval (6 * x.length + 3 * m + 1) ≤
                  hR.time.eval (6 * N + 3 * p.eval N + 1) :=
                TM2Composition.eval_mono hR.time (by omega)
              have hkN : 156 * m + 13 ≤ 156 * p.eval N + 13 := by omega
              have hsN : 13 * m + 1 ≤ 13 * p.eval N + 1 := by omega
              have hkmN : (156 * m + 13) * m ≤ (156 * p.eval N + 13) * p.eval N :=
                Nat.mul_le_mul hkN hmN
              have hperN :
                  (156 * m + 13) * (2 * m + 2 * x.length + 6 +
                    hR.time.eval (6 * x.length + 3 * m + 1)) +
                    2 * (156 * m + 13) + (156 * m + 13) * m + 7 ≤
                  (156 * p.eval N + 13) * (2 * p.eval N + 2 * N + 6 +
                    hR.time.eval (6 * N + 3 * p.eval N + 1)) +
                    2 * (156 * p.eval N + 13) + (156 * p.eval N + 13) * p.eval N + 7 := by
                have hinner : 2 * m + 2 * x.length + 6 + hR.time.eval (6 * x.length + 3 * m + 1) ≤
                    2 * p.eval N + 2 * N + 6 + hR.time.eval (6 * N + 3 * p.eval N + 1) := by omega
                have hprod := Nat.mul_le_mul hkN hinner
                omega
              have hsperN :
                  (13 * m + 1) * ((156 * m + 13) * (2 * m + 2 * x.length + 6 +
                    hR.time.eval (6 * x.length + 3 * m + 1)) +
                    2 * (156 * m + 13) + (156 * m + 13) * m + 7) ≤
                  (13 * p.eval N + 1) * ((156 * p.eval N + 13) * (2 * p.eval N + 2 * N + 6 +
                    hR.time.eval (6 * N + 3 * p.eval N + 1)) +
                    2 * (156 * p.eval N + 13) + (156 * p.eval N + 13) * p.eval N + 7) :=
                Nat.mul_le_mul hsN hperN
              have hmax_bd : max ((156 * m + 13) * m) w2.length ≤
                  (156 * p.eval N + 13) * p.eval N + N := by
                omega
              simp only [List.length_reverse] at hsLoop
              simp only [lautTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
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
              have h4 : TM2.step (lautProg M eIn eOut cs hcs)
                  ⟨some (.inr .checkEnd), (M.initialState, some false, false),
                    lStk M (fun _ => []) (b3 :: rest3) [] x.reverse [] w1.reverse w2.reverse
                      [] [] [] [] [] [] [] []⟩ =
                  some ⟨some (.inr (.clean false 0)), (M.initialState, some b3, false),
                    lStk M (fun _ => []) rest3 [] x.reverse [] w1.reverse w2.reverse
                      [] [] [] [] [] [] [] []⟩ := by
                simp [TM2.step, lautProg, TM2.stepAux, lStk, update_lStk_inp]
              have h5 := clean_all_run M eIn eOut cs hcs false M.initialState (some b3, false)
                rest3 x.reverse [] w1.reverse w2.reverse [] [] [] [] [] [] [] []
              rw [hrest3] at h3
              have hfull := ((h1.trans h2).trans h3).trans (Run.head h4 h5)
              simp only [lautVerifier, hhalt]
              refine ⟨_, ?_, hfull⟩
              simp only [List.length_nil, List.length_reverse]
              omega

private theorem isPolyTime_lautVerifier (p : Polynomial ℕ)
    {R : List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (lautVerifier p R) := by
  obtain ⟨hRc⟩ := hR
  obtain ⟨Q, hQ⟩ := exists_poly_hornerSteps (hornerCoeffs p) 0
  have hQ' : ∀ n, hornerSteps (hornerCoeffs p) 0 n ≤ Q.eval n := by
    intro n; simpa using hQ n
  have hcs : 0 < (hornerCoeffs p).length := by simp [hornerCoeffs]
  refine ⟨{
    tm := lautTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := lautTimePoly p Q hRc.time
    outputsFun := fun q => by
      have hex := lautTM_full_run p hRc Q hQ' q.1 q.2
      refine ⟨⟨hex.choose, ?_⟩, hex.choose_spec.1⟩
      have hrun := hex.choose_spec.2
      have hmi : (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode q).map
          (Equiv.refl Bool).symm : List Bool) =
          (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (q.1, q.2) := by
        simp
      have hmo : (([lautVerifier p R q].map (Equiv.refl Bool).symm) : List Bool) =
          [lautVerifier p R (q.1, q.2)] := rfl
      change LRun hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs
        hex.choose
        (initList (lautTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs)
          ((((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode q).map
            (Equiv.refl Bool).symm) : List Bool))
        (haltList (lautTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs)
          (([lautVerifier p R q].map (Equiv.refl Bool).symm) : List Bool))
      rw [hmi, hmo]
      exact hrun
  }⟩

end LautRuns

end LautTM

/-! ### `BPP ⊆ Σ₂^p` and `BPP ⊆ Π₂^p` -/

private theorem bpp_subset_sigma2 : BPP ⊆ SigmaK 2 := by
  intro L hL
  obtain ⟨p, R, hR, hBPP⟩ := hL
  let P : Polynomial ℕ := (Polynomial.C 13 * p + Polynomial.C 1) *
    ((Polynomial.C 156 * p + Polynomial.C 13) * p)
  refine ⟨P, lautVerifier p R, isPolyTime_lautVerifier p hR, fun x => ?_⟩
  simp only [AltQuant, lautVerifier]
  set m := p.eval x.length
  set s := 13 * m + 1
  set k := 156 * m + 13
  have hP_val : P.eval x.length = s * (k * m) := by
    simp [P, s, k, m]
  have hkm_le : k * m ≤ P.eval x.length := by
    rw [hP_val]
    have hs1 : 1 ≤ s := by omega
    calc k * m = 1 * (k * m) := (one_mul _).symm
      _ ≤ s * (k * m) := Nat.mul_le_mul_right _ hs1
  constructor
  · intro hLx
    have hcard := (hBPP x).1 hLx
    rw [← card_filter_eq_ncard] at hcard
    obtain ⟨sh, hsh⟩ := lautemann_yes (fun r : Fin m → Bool => R (x, List.ofFn r)) hcard
    refine ⟨(flatShifts sh).reverse, ?_, fun w2 _ => ?_⟩
    · rw [List.length_reverse, length_flatShifts, hP_val]
    · rw [shiftEval_eq_exists_unflat, List.reverse_reverse, unflatShifts_flatShifts]
      exact hsh (unflatBlock k m w2.reverse)
  · rintro ⟨w1, _, hw1⟩
    by_contra hLx_ne
    have hLx : L x = false := Bool.eq_false_iff.mpr hLx_ne
    have hcard := (hBPP x).2 hLx
    rw [← card_filter_eq_ncard] at hcard
    obtain ⟨u, hu⟩ := lautemann_no (fun r : Fin m → Bool => R (x, List.ofFn r)) hcard
      (unflatShifts s k m w1.reverse)
    have htrue := hw1 (flatBlock u).reverse
      (by rw [List.length_reverse, length_flatBlock]; exact hkm_le)
    rw [shiftEval_eq_exists_unflat, List.reverse_reverse, unflatBlock_flatBlock] at htrue
    obtain ⟨i, hi⟩ := htrue
    exact hu i hi

private theorem compl_mem_bpp {L : DecisionProblem} (hL : L ∈ BPP) : Lᶜ ∈ BPP := by
  obtain ⟨p, R, hR, hBPP⟩ := hL
  refine ⟨p, (fun b => !b) ∘ R, hR.comp isPolyTime_not, fun x => ?_⟩
  set m := p.eval x.length
  have htot : (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true).card +
      (Finset.univ.filter fun r : Fin m → Bool => ¬ R (x, List.ofFn r) = true).card = 2 ^ m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hnot_eq : Set.ncard {r : Fin m → Bool | (!R (x, List.ofFn r)) = true} =
      (Finset.univ.filter fun r : Fin m → Bool => ¬ R (x, List.ofFn r) = true).card := by
    rw [← card_filter_eq_ncard]
    apply congrArg Finset.card
    ext r; simp
  have hpos_eq : Set.ncard {r : Fin m → Bool | R (x, List.ofFn r) = true} =
      (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true).card :=
    (card_filter_eq_ncard _).symm
  constructor
  · intro hcx
    have hLx : L x = false := by
      change (!L x) = true at hcx
      simpa using hcx
    have h : 3 * Set.ncard {r : Fin m → Bool | R (x, List.ofFn r) = true} ≤ 2 ^ m :=
      (hBPP x).2 hLx
    change 3 * Set.ncard {r : Fin m → Bool | (!R (x, List.ofFn r)) = true} ≥ 2 * 2 ^ m
    rw [hnot_eq]
    rw [hpos_eq] at h
    omega
  · intro hcx
    have hLx : L x = true := by
      change (!L x) = false at hcx
      simpa using hcx
    have h : 3 * Set.ncard {r : Fin m → Bool | R (x, List.ofFn r) = true} ≥ 2 * 2 ^ m :=
      (hBPP x).1 hLx
    change 3 * Set.ncard {r : Fin m → Bool | (!R (x, List.ofFn r)) = true} ≤ 2 ^ m
    rw [hnot_eq]
    rw [hpos_eq] at h
    omega

private theorem mem_pi2_of_compl_mem_sigma2 {L : DecisionProblem} (h : Lᶜ ∈ SigmaK 2) :
    L ∈ PiK 2 := by
  obtain ⟨p, R, hR, hiff⟩ := h
  refine ⟨p, (fun b => !b) ∘ R, hR.comp isPolyTime_not, fun x => ?_⟩
  have hx := hiff x
  change (!L x) = true ↔ _ at hx
  simp only [AltQuant, Function.comp_apply, Bool.not_eq_true'] at hx ⊢
  rw [Bool.eq_false_iff] at hx
  constructor
  · intro hLx w1 hw1
    by_contra hno
    push Not at hno
    have hbad : ∃ w1', w1'.length ≤ p.eval x.length ∧
        ∀ w2, w2.length ≤ p.eval x.length → R (x, [w1', w2]) = true :=
      ⟨w1, hw1, fun w2 hw2 => Bool.eq_true_of_not_eq_false (hno w2 hw2)⟩
    exact (hx.mpr hbad) hLx
  · intro hall
    by_contra hLx
    obtain ⟨w1, hw1, hw2⟩ := hx.mp hLx
    obtain ⟨w2, hw2_len, hfalse⟩ := hall w1 hw1
    exact Bool.false_ne_true (hfalse.symm.trans (hw2 w2 hw2_len))

/-- **Sipser-Gács-Lautemann: BPP is in $\Sigma_2^p$ and $\Pi_2^p$.** Every decision problem in
BPP lies in $\Sigma_2^p$ and in $\Pi_2^p$, the classes of the polynomial hierarchy defined by two
alternating blocks of polynomially bounded quantifiers, beginning with $\exists$ and with
$\forall$ respectively.

Source: M. Sipser, "A complexity
theoretic approach to randomness", Proceedings of the Fifteenth Annual ACM Symposium on
Theory of Computing (STOC 1983), 330-335; P. Gács (unpublished); C. Lautemann, "BPP and
the polynomial hierarchy", Information Processing Letters 17 (1983), 215-217. -/
public theorem sipser_gacs_lautemann :
    BPP ⊆ SigmaK 2 ∧ BPP ⊆ PiK 2 :=
  ⟨bpp_subset_sigma2,
    fun _ hL => mem_pi2_of_compl_mem_sigma2 (bpp_subset_sigma2 (compl_mem_bpp hL))⟩

end MetaMathlibExt.Complexity.KeyTheorems.SipserGacs



