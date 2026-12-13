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
# MA is contained in PH

Every Merlin-Arthur language lies in `Σ₂^p ⊆ PH`. Given an `MA` verifier `R (x, w, r)` with
random length `m = p(|x|)` and witness bound `b = q(|x|)`, Merlin's witness `w` is prefixed in
delimited form to the `s = 13 m + 1` Lautemann shifts in the first existential block `w₁`, while
the second universal block `w₂` supplies the challenge vector `u ∈ {0, 1}^{k m}` (`k = 156 m + 13`).
An explicit polynomial-time `FinTM2` verifier checks `|w| ≤ q(|x|)` via Horner evaluation and tests
whether some shift achieves majority acceptance, placing `MA ⊆ Σ₂^p ⊆ PH`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MASubsetPH

open Turing Function Polynomial
open Cslib.Complexity.Classes Cslib.Complexity.DenseSAT
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program

/-! ### Padding, XOR, delimited witness, and pure MA verifier specification -/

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

private theorem takePad_takePad_append (n : ℕ) (l : List Bool) :
    takePad n (takePad n l ++ l.drop n) = takePad n l := by
  have h := takePad_append_of_length (takePad n l) (l.drop n)
  rwa [length_takePad] at h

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

private def maTrialTally (R : List Bool × List Bool × List Bool → Bool) (x w : List Bool)
    (m : ℕ) : ℕ → List Bool → List Bool → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, yes, no => (yes, no)
  | k + 1, w1, w2, yes, no =>
      let r := xorList (takePad m w1) (takePad m w2)
      if R (x, w, r) = true then
        maTrialTally R x w m k (w1.drop m) (w2.drop m) (yes + 1) no
      else
        maTrialTally R x w m k (w1.drop m) (w2.drop m) yes (no + 1)

private theorem maTrialTally_shift (R : List Bool × List Bool × List Bool → Bool) (x w : List Bool)
    (m k : ℕ) (w1 w2 : List Bool) (y0 n0 : ℕ) :
    maTrialTally R x w m k w1 w2 y0 n0 =
      (y0 + (maTrialTally R x w m k w1 w2 0 0).1, n0 + (maTrialTally R x w m k w1 w2 0 0).2) := by
  induction k generalizing w1 w2 y0 n0 with
  | zero => simp [maTrialTally]
  | succ k ih =>
      simp only [maTrialTally]
      split_ifs
      · rw [ih (w1.drop m) (w2.drop m) (y0 + 1) n0, ih (w1.drop m) (w2.drop m) 1 0]
        exact Prod.ext (by simp; omega) (by simp)
      · rw [ih (w1.drop m) (w2.drop m) y0 (n0 + 1), ih (w1.drop m) (w2.drop m) 0 1]
        exact Prod.ext (by simp) (by simp; omega)

private theorem maTrialTally_sum (R : List Bool × List Bool × List Bool → Bool) (x w : List Bool)
    (m k : ℕ) (w1 w2 : List Bool) (y0 n0 : ℕ) :
    (maTrialTally R x w m k w1 w2 y0 n0).1 + (maTrialTally R x w m k w1 w2 y0 n0).2 =
      y0 + n0 + k := by
  induction k generalizing w1 w2 y0 n0 with
  | zero => simp [maTrialTally]
  | succ k ih =>
      simp only [maTrialTally]
      split_ifs
      · have := ih (w1.drop m) (w2.drop m) (y0 + 1) n0; omega
      · have := ih (w1.drop m) (w2.drop m) y0 (n0 + 1); omega

private theorem maTrialTally_congr_takePad (R : List Bool × List Bool × List Bool → Bool)
    (x w : List Bool) (m k : ℕ) (w1 w2 w2' : List Bool)
    (h : takePad (k * m) w2 = takePad (k * m) w2') (y0 n0 : ℕ) :
    maTrialTally R x w m k w1 w2 y0 n0 = maTrialTally R x w m k w1 w2' y0 n0 := by
  induction k generalizing w1 w2 w2' y0 n0 with
  | zero => rfl
  | succ k ih =>
      have hsplit : (k + 1) * m = m + k * m := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hsplit, takePad_add, takePad_add] at h
      have hlen : (takePad m w2).length = (takePad m w2').length := by
        rw [length_takePad, length_takePad]
      have hpair := List.append_inj h hlen
      simp only [maTrialTally, hpair.1]
      split_ifs
      · exact ih (w1.drop m) (w2.drop m) (w2'.drop m) hpair.2 (y0 + 1) n0
      · exact ih (w1.drop m) (w2.drop m) (w2'.drop m) hpair.2 y0 (n0 + 1)

private def maShiftEval (R : List Bool × List Bool × List Bool → Bool) (x w : List Bool)
    (m k : ℕ) : ℕ → List Bool → List Bool → Bool
  | 0, _, _ => false
  | s + 1, w1, w2 =>
      let res := maTrialTally R x w m k w1 w2 0 0
      if res.2 < res.1 then true
      else maShiftEval R x w m k s (w1.drop (k * m)) w2

private def maVerifier (p q : Polynomial ℕ)
    (R : List Bool × List Bool × List Bool → Bool) :
    List Bool × List (List Bool) → Bool
  | (x, [w1, w2]) =>
      let m := p.eval x.length
      let b := q.eval x.length
      let (w, shifts) := readDelim w1.reverse
      if b < w.length then false
      else maShiftEval R x w m (156 * m + 13) (13 * m + 1) shifts w2.reverse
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

/-! ### Linking `maTrialTally` and `maShiftEval` to `unflatBlock` / `unflatShifts` -/

private theorem maTrialTally_eq_card_unflat (R : List Bool × List Bool × List Bool → Bool)
    (x w : List Bool) (k m : ℕ) (w1 w2 : List Bool) :
    (maTrialTally R x w m k w1 w2 0 0).1 =
      (Finset.univ.filter fun j : Fin k =>
        R (x, w, List.ofFn (xorVec (unflatBlock k m w1) (unflatBlock k m w2) j)) = true).card := by
  induction k generalizing w1 w2 with
  | zero => simp [maTrialTally]
  | succ k ih =>
      have h0 : xorList (takePad m w1) (takePad m w2) =
          List.ofFn (xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m w2) 0) := by
        have h1 := list_ofFn_unflatBlock (k + 1) m w1 0
        have h2 := list_ofFn_unflatBlock (k + 1) m w2 0
        simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero] at h1 h2
        rw [← h1, ← h2, xorList_ofFn]
        rfl
      have hsucc : ∀ j : Fin k,
          xorVec (unflatBlock (k + 1) m w1) (unflatBlock (k + 1) m w2) j.succ =
          xorVec (unflatBlock k m (w1.drop m)) (unflatBlock k m (w2.drop m)) j := by
        intro j; funext idx
        simp only [xorVec, unflatBlock, Fin.val_succ, Nat.succ_mul, Nat.add_comm (j.1 * m) m,
          List.drop_drop]
      have hcard : (Finset.univ.filter fun j : Fin (k + 1) =>
          R (x, w, List.ofFn (xorVec (unflatBlock (k + 1) m w1)
            (unflatBlock (k + 1) m w2) j)) = true).card =
          (if R (x, w, List.ofFn (xorVec (unflatBlock (k + 1) m w1)
            (unflatBlock (k + 1) m w2) 0)) = true then 1 else 0) +
          (Finset.univ.filter fun j : Fin k =>
            R (x, w, List.ofFn (xorVec (unflatBlock k m (w1.drop m))
              (unflatBlock k m (w2.drop m)) j)) = true).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
        congr 1
        simp only [hsucc]
      rw [hcard, ← ih (w1.drop m) (w2.drop m)]
      simp only [maTrialTally, h0]
      split_ifs with hR
      · rw [maTrialTally_shift]
      · rw [maTrialTally_shift]

private theorem maShiftEval_eq_exists_unflat (R : List Bool × List Bool × List Bool → Bool)
    (x w : List Bool) (s k m : ℕ) (w1 w2 : List Bool) :
    maShiftEval R x w m k s w1 w2 = true ↔
      ∃ i : Fin s,
        k < 2 * (Finset.univ.filter fun j : Fin k =>
          R (x, w, List.ofFn (xorVec (unflatShifts s k m w1 i)
            (unflatBlock k m w2) j)) = true).card := by
  induction s generalizing w1 with
  | zero => simp [maShiftEval]
  | succ s ih =>
      simp only [maShiftEval]
      have hsum := maTrialTally_sum R x w m k w1 w2 0 0
      have hcard := maTrialTally_eq_card_unflat R x w k m w1 w2
      have hshift_zero : unflatShifts (s + 1) k m w1 0 = unflatBlock k m w1 := by
        funext j idx; simp [unflatShifts]
      have hshift_succ : ∀ i : Fin s,
          unflatShifts (s + 1) k m w1 i.succ = unflatShifts s k m (w1.drop (k * m)) i := by
        intro i; funext j idx
        simp only [unflatShifts, Fin.val_succ, Nat.succ_mul,
          Nat.add_comm (i.1 * (k * m)) (k * m), List.drop_drop]
      split_ifs with hgt
      · simp only [true_iff]
        refine ⟨0, ?_⟩
        rw [hshift_zero, ← hcard]
        omega
      · rw [ih (w1.drop (k * m))]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i.succ, by rwa [hshift_succ]⟩
        · rintro ⟨i, hi⟩
          revert hi
          refine Fin.cases ?_ (fun i' => ?_) i
          · intro hi
            rw [hshift_zero, ← hcard] at hi
            omega
          · intro hi
            rw [hshift_succ] at hi
            exact ⟨i', hi⟩

/-! ### Polynomial-time MA `FinTM2` verifier -/

section MATM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive MAStk
  | inp | out | xStk | xBuf | w1Stk | w2Stk | w2Buf | wStk | wBuf | rStk
  | mStk | mBuf | qStk | qBuf | kStk | kBuf | sStk | yesStk | noStk
  deriving DecidableEq

private instance : Fintype MAStk where
  elems := {.inp, .out, .xStk, .xBuf, .w1Stk, .w2Stk, .w2Buf, .wStk, .wBuf, .rStk,
    .mStk, .mBuf, .qStk, .qBuf, .kStk, .kBuf, .sStk, .yesStk, .noStk}
  complete x := by cases x <;> simp

private inductive MALab (d : ℕ)
  | readX | checkW1 | readW1 | checkW2 | readW2 | checkEnd
  | hPMulPop (i : Fin d) | hPMulCopy (i : Fin d) | hPMulRest (i : Fin d) | hPMove (i : Fin d)
  | hQMulPop (i : Fin d) | hQMulCopy (i : Fin d) | hQMulRest (i : Fin d) | hQMove (i : Fin d)
  | readW | readWBit | buildKS | restoreMInit
  | shiftLoop | trialLoop | xorPop | restoreM | emitR
  | emitW | restoreW | emitX | restoreX | readSubOut
  | restoreK | restoreW2 | cmpMaj | drainNo | clean (res : Bool) (idx : Fin 18)
  deriving DecidableEq

private def maLabList (d : ℕ) : List (MALab d) :=
  [.readX, .checkW1, .readW1, .checkW2, .readW2, .checkEnd,
   .readW, .readWBit, .buildKS, .restoreMInit,
   .shiftLoop, .trialLoop, .xorPop, .restoreM, .emitR,
   .emitW, .restoreW, .emitX, .restoreX, .readSubOut,
   .restoreK, .restoreW2, .cmpMaj, .drainNo] ++
  (List.finRange d).map .hPMulPop ++ (List.finRange d).map .hPMulCopy ++
  (List.finRange d).map .hPMulRest ++ (List.finRange d).map .hPMove ++
  (List.finRange d).map .hQMulPop ++ (List.finRange d).map .hQMulCopy ++
  (List.finRange d).map .hQMulRest ++ (List.finRange d).map .hQMove ++
  (List.finRange 18).map (.clean false) ++ (List.finRange 18).map (.clean true)

private theorem mem_maLabList (d : ℕ) (l : MALab d) : l ∈ maLabList d := by
  cases l with
  | hPMulPop i | hPMulCopy i | hPMulRest i | hPMove i
  | hQMulPop i | hQMulCopy i | hQMulRest i | hQMove i =>
      simp [maLabList, List.mem_finRange]
  | clean res idx =>
      cases res <;> simp [maLabList, List.mem_finRange]
  | _ => simp [maLabList]

private noncomputable instance (d : ℕ) : Fintype (MALab d) :=
  Fintype.ofList (maLabList d) (mem_maLabList d)

private abbrev MAK (M : FinTM2) := M.K ⊕ MAStk
private abbrev MAΛ (M : FinTM2) (d : ℕ) := M.Λ ⊕ MALab d
private abbrev MAσ (M : FinTM2) := M.σ × Option Bool × Bool
private abbrev MAΓ (M : FinTM2) : MAK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool

private def liftM (M : FinTM2) (d : ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (MAΓ M) (MAΛ M d) (MAσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftM M d q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftM M d q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftM M d q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftM M d q₁) (liftM M d q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .load f q => .load (fun s => (f s.1, s.2)) (liftM M d q)
  | .halt => .goto (fun _ => .inr .readSubOut)

private def pushN {K Λ σ : Type} {Γ : K → Type} :
    ℕ → (k : K) → Γ k → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, _, _, q => q
  | m + 1, k, c, q => .push k (fun _ => c) (pushN m k c q)

private def maCleanStk (idx : Fin 18) : MAStk :=
  match idx.1 with
  | 0 => .inp
  | 1 => .xStk
  | 2 => .xBuf
  | 3 => .w1Stk
  | 4 => .w2Stk
  | 5 => .w2Buf
  | 6 => .wStk
  | 7 => .wBuf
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

private theorem maCleanStk_injective : Function.Injective maCleanStk := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [maCleanStk] at h <;> rfl

private theorem maCleanStk_ne_out (idx : Fin 18) : maCleanStk idx ≠ .out := by
  fin_cases idx <;> simp [maCleanStk]

private def maProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d) :
    MAΛ M d → TM2.Stmt (MAΓ M) (MAΛ M d) (MAσ M)
  | .inl l => liftM M d (M.m l)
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
          else .inr .readW)
  | .inr .readW =>
      .pop (.inr .w1Stk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.goto fun _ => .inr .readWBit)
        (.goto fun _ => .inr .buildKS)
  | .inr .readWBit =>
      .pop (.inr .w1Stk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.load (fun s => (s.1, s.2.1, s.2.1.getD false)) <|
          .pop (.inr .qStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
            (.push (.inr .wStk) (fun s => s.2.2) (.goto fun _ => .inr .readW))
            (.goto fun _ => .inr (.clean false 0)))
        (.goto fun _ => .inr .buildKS)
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
        (.push (.inr .kBuf) (fun _ => true) (.goto fun _ => .inr .xorPop))
        (.load (fun s => (s.1, none, false)) (.goto fun _ => .inr .restoreK))
  | .inr .xorPop =>
      .pop (.inr .mStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .mBuf) (fun _ => true) <|
          .pop (.inr .w1Stk) (fun s o => (s.1, o, s.2.2)) <|
          .pop (.inr .w2Stk) (fun s o => (s.1, s.2.1, o.getD false)) <|
          .push (.inr .w2Buf) (fun s => s.2.2) <|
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
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitR))
        (.push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitW))
  | .inr .emitW =>
      .pop (.inr .wStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .wBuf) (fun s => s.2.1.getD false) <|
          .push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .goto fun _ => .inr .emitW)
        (.push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .restoreW))
  | .inr .restoreW =>
      .pop (.inr .wBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .wStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restoreW))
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
      .pop (.inr (maCleanStk idx)) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr (.clean res idx))
        (if h : idx.1 + 1 < 18 then
          .goto fun _ => .inr (.clean res ⟨idx.1 + 1, h⟩)
        else
          .push (.inr .out) (fun _ => res) (.load (fun s => (s.1, none, false)) .halt))

private noncomputable def maTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d) :
    FinTM2 where
  K := MAK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := MAΓ M
  Λ := MAΛ M d
  main := .inr .readX
  σ := MAσ M
  initialState := (M.initialState, none, false)
  m := maProg M eIn eOut d hd csP csQ hP hQ

private structure MAHost where
  inp : List Bool := []
  out : List Bool := []
  xStk : List Bool := []
  xBuf : List Bool := []
  w1Stk : List Bool := []
  w2Stk : List Bool := []
  w2Buf : List Bool := []
  wStk : List Bool := []
  wBuf : List Bool := []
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

private def MAHost.get (h : MAHost) : MAStk → List Bool
  | .inp => h.inp
  | .out => h.out
  | .xStk => h.xStk
  | .xBuf => h.xBuf
  | .w1Stk => h.w1Stk
  | .w2Stk => h.w2Stk
  | .w2Buf => h.w2Buf
  | .wStk => h.wStk
  | .wBuf => h.wBuf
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

private def MAHost.set (h : MAHost) (k : MAStk) (v : List Bool) : MAHost :=
  match k with
  | .inp => { h with inp := v }
  | .out => { h with out := v }
  | .xStk => { h with xStk := v }
  | .xBuf => { h with xBuf := v }
  | .w1Stk => { h with w1Stk := v }
  | .w2Stk => { h with w2Stk := v }
  | .w2Buf => { h with w2Buf := v }
  | .wStk => { h with wStk := v }
  | .wBuf => { h with wBuf := v }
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

private theorem MAHost.get_set (h : MAHost) (k : MAStk) (v : List Bool) (j : MAStk) :
    (h.set k v).get j = if j = k then v else h.get j := by
  cases k <;> cases j <;> rfl

private theorem MAHost.set_set_self (h : MAHost) (k : MAStk) (v₁ v₂ : List Bool) :
    (h.set k v₁).set k v₂ = h.set k v₂ := by
  cases k <;> rfl

private theorem MAHost.set_get_self (h : MAHost) (k : MAStk) :
    h.set k (h.get k) = h := by
  cases k <;> rfl

private def MAHost.cleanLen (h : MAHost) : ℕ :=
  (List.finRange 18).foldl (fun acc i => acc + (h.get (maCleanStk i)).length) 0

private theorem MAHost.cleanLen_eq (h : MAHost) :
    h.cleanLen =
      h.inp.length + h.xStk.length + h.xBuf.length + h.w1Stk.length + h.w2Stk.length +
      h.w2Buf.length + h.wStk.length + h.wBuf.length + h.rStk.length + h.mStk.length +
      h.mBuf.length + h.qStk.length + h.qBuf.length + h.kStk.length + h.kBuf.length +
      h.sStk.length + h.yesStk.length + h.noStk.length := by
  simp [MAHost.cleanLen, List.finRange, maCleanStk, MAHost.get]

private def mStk (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : MAHost) :
    ∀ k : MAK M, List (MAΓ M k)
  | .inl k => S k
  | .inr k => h.get k

private theorem update_mStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : MAHost)
    (k : M.K) (v : List (M.Γ k)) :
    Function.update (mStk M S h) (.inl k) v = mStk M (Function.update S k v) h := by
  funext j; cases j with
  | inl j =>
      by_cases hjk : j = k
      · subst hjk; simp [mStk]
      · simp [mStk, Function.update, hjk]
  | inr j => simp [mStk]

private theorem update_mStk_inr (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : MAHost)
    (k : MAStk) (v : List Bool) :
    Function.update (mStk M S h) (.inr k) v = mStk M S (h.set k v) := by
  funext j; cases j with
  | inl j => simp [mStk]
  | inr j =>
      by_cases hjk : j = k
      · subst hjk; simp [mStk, MAHost.get_set]
      · simp [mStk, Function.update, hjk, MAHost.get_set]

private theorem stepAux_pushN {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (m : ℕ) (k : K) (c : Γ k) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushN m k c q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate m c ++ S k)) := by
  induction m generalizing S with
  | zero =>
      simp only [pushN, List.replicate_zero, List.nil_append, Function.update_eq_self]
  | succ m ih =>
      simp only [pushN, TM2.stepAux, ih, Function.update_idem, Function.update_self,
        List.replicate_succ', List.append_assoc, List.singleton_append]

private abbrev MRun (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d) :=
  Run (maProg M eIn eOut d hd csP csQ hP hQ)

private theorem initList_maTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (l : List Bool) :
    initList (maTM M eIn eOut d hd csP csQ hP hQ) l =
      ⟨some (.inr .readX), (M.initialState, none, false),
        mStk M (fun _ => []) { inp := l }⟩ := by
  unfold initList maTM
  congr 1; funext j; cases j with
  | inl k => simp [mStk]
  | inr k => cases k <;> simp [mStk, MAHost.get]

private theorem haltList_maTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (l : List Bool) :
    haltList (maTM M eIn eOut d hd csP csQ hP hQ) l =
      ⟨none, (M.initialState, none, false),
        mStk M (fun _ => []) { out := l }⟩ := by
  unfold haltList maTM
  congr 1; funext j; cases j with
  | inl k => simp [mStk]
  | inr k => cases k <;> simp [mStk, MAHost.get]

/-! ### Phase 1: Cleanup -/

private theorem clean_one_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (res : Bool) (idx : Fin 18) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ ((h.get (maCleanStk idx)).length + 1)
      ⟨some (.inr (.clean res idx)), (v, o), mStk M (fun _ => []) h⟩
      (if hlt : idx.1 + 1 < 18 then
        ⟨some (.inr (.clean res ⟨idx.1 + 1, hlt⟩)), (v, none, o.2),
          mStk M (fun _ => []) (h.set (maCleanStk idx) [])⟩
      else
        ⟨none, (v, none, false),
          mStk M (fun _ => []) ((h.set (maCleanStk idx) []).set .out (res :: h.out))⟩) := by
  induction hn : (h.get (maCleanStk idx)).length generalizing h o with
  | zero =>
      have hnil : h.get (maCleanStk idx) = [] := List.eq_nil_of_length_eq_zero hn
      have hset_nil : h.set (maCleanStk idx) [] = h := by
        rw [← hnil, MAHost.set_get_self]
      refine Run.single ?_
      split_ifs with hlt
      · simp only [maProg, TM2.stepAux, mStk, update_mStk_inr, hnil, hlt, hset_nil,
          List.head?_nil, Option.isSome_none, cond, List.tail_nil, ↓reduceDIte]
      · simp only [maProg, TM2.stepAux, mStk, update_mStk_inr, hnil, hlt, hset_nil,
          List.head?_nil, Option.isSome_none, cond, List.tail_nil, ↓reduceDIte]
        rfl
  | succ k ih =>
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_length_eq_add_one hn
      have h1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.clean res idx)), (v, o), mStk M (fun _ => []) h⟩ =
          some ⟨some (.inr (.clean res idx)), (v, some c, o.2),
            mStk M (fun _ => []) (h.set (maCleanStk idx) cs)⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, hcs]
      have hget' : (h.set (maCleanStk idx) cs).get (maCleanStk idx) = cs := by
        simp [MAHost.get_set]
      have hset' : (h.set (maCleanStk idx) cs).set (maCleanStk idx) [] =
          h.set (maCleanStk idx) [] := MAHost.set_set_self _ _ _ _
      have hout' : (h.set (maCleanStk idx) cs).out = h.out := by
        have hne := (maCleanStk_ne_out idx).symm
        have := MAHost.get_set h (maCleanStk idx) cs .out
        simpa [MAHost.get, hne] using this
      have hrec := ih (h.set (maCleanStk idx) cs) (some c, o.2)
        (by rw [hget']; rw [hcs, List.length_cons] at hn; omega)
      rw [hset', hout'] at hrec
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using Run.head h1 hrec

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
    (res : Bool) (h : MAHost) (hout : h.out = []) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (h.cleanLen + 18)
      ⟨some (.inr (.clean res 0)), (v, o), mStk M (fun _ => []) h⟩
      ⟨none, (v, none, false), mStk M (fun _ => []) { out := [res] }⟩ := by
  have step : ∀ (i : ℕ) (hi : i < 18) (h' : MAHost) (o' : Option Bool × Bool),
      h'.out = [] →
      (∀ j : Fin 18, j.1 < i → h'.get (maCleanStk j) = []) →
      MRun M eIn eOut d hd csP csQ hP hQ
        (((List.finRange 18).drop i).foldl (fun acc j => acc + (h'.get (maCleanStk j)).length) 0 +
          (18 - i))
        ⟨some (.inr (.clean res ⟨i, hi⟩)), (v, o'), mStk M (fun _ => []) h'⟩
        ⟨none, (v, none, false), mStk M (fun _ => []) { out := [res] }⟩ := by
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
          set h'' := h'.set (maCleanStk ⟨i, hi⟩) []
          have hout'' : h''.out = [] := by
            have hne := (maCleanStk_ne_out ⟨i, hi⟩).symm
            have hget := MAHost.get_set h' (maCleanStk ⟨i, hi⟩) [] .out
            simpa [h'', MAHost.get, hne, hout'] using hget
          have hprev'' : ∀ j : Fin 18, j.1 < i + 1 → h''.get (maCleanStk j) = [] := by
            intro j hj
            dsimp only [h'']
            rw [MAHost.get_set]
            by_cases hji : j.1 = i
            · have hjeq : maCleanStk j = maCleanStk ⟨i, hi⟩ :=
                congrArg maCleanStk (Fin.ext hji)
              simp [hjeq]
            · have hne : maCleanStk j ≠ maCleanStk ⟨i, hi⟩ :=
                fun heq => hji (congrArg Fin.val (maCleanStk_injective heq))
              simp only [hne, ↓reduceIte]
              exact hprev j (by omega)
          have hrec := ih (i + 1) (by omega) hlt h'' (none, o'.2) hout'' hprev''
          have hfold_eq :
              ((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h''.get (maCleanStk j)).length) 0 =
              ((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h'.get (maCleanStk j)).length) 0 := by
            refine foldl_add_congr _ _ _ (fun j hj => ?_) 0
            have hne_fin : j ≠ (⟨i, hi⟩ : Fin 18) := by
              intro heq; subst heq
              rw [List.mem_iff_getElem] at hj
              obtain ⟨idx, hidx, hval⟩ := hj
              have hval' := congrArg Fin.val hval
              simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast] at hval'
              omega
            have hne : maCleanStk j ≠ maCleanStk ⟨i, hi⟩ :=
              fun heq => hne_fin (maCleanStk_injective heq)
            simp [h'', MAHost.get_set, hne]
          rw [hdrop, List.foldl_cons, Nat.zero_add, hfold_add, ← hfold_eq]
          have htot := h1.trans hrec
          have hsteps : (h'.get (maCleanStk ⟨i, hi⟩)).length + 1 +
              (((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h''.get (maCleanStk j)).length) 0 + r) =
              (h'.get (maCleanStk ⟨i, hi⟩)).length +
              ((List.finRange 18).drop (i + 1)).foldl
                (fun acc j => acc + (h''.get (maCleanStk j)).length) 0 + (r + 1) := by omega
          simpa only [hsteps] using htot
        · simp only [hlt, ↓reduceDIte] at h1
          have hi17 : i = 17 := by omega
          subst hi17
          have hfin : (h'.set (maCleanStk ⟨17, hi⟩) []).set .out (res :: h'.out) =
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
            simp only [maCleanStk, MAHost.get, MAHost.set] at *
            simp only [h0, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              hout']
          rw [hfin] at h1
          have hdrop18 : (List.finRange 18).drop 18 = [] := by simp
          rw [hdrop, hdrop18]
          have hr0 : r = 0 := by omega
          subst hr0
          simpa using h1
  simpa [MAHost.cleanLen] using step 0 (by omega) h o hout (fun _ hj => by omega)

/-! ### Phase 2: Input parsing -/

private theorem readX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (x rest : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (x.length + 1)
      ⟨some (.inr .readX), (vs, o), mStk M (fun _ => [])
        { h with inp := Converter.encFst x ++ false :: rest }⟩
      ⟨some (.inr .checkW1), (vs, some false, o.2), mStk M (fun _ => [])
        { h with inp := rest, xStk := x.reverse ++ h.xStk }⟩ := by
  induction x generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b xs ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readX), (vs, o), mStk M (fun _ => [])
            { h with inp := Converter.encFst (b :: xs) ++ false :: rest }⟩ =
          some ⟨some (.inr .readX), (vs, some b, o.2), mStk M (fun _ => [])
            { h with inp := Converter.encFst xs ++ false :: rest, xStk := b :: h.xStk }⟩ := by
        simp [TM2.step, maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr,
          MAHost.get, MAHost.set]
      have hih := ih { h with xStk := b :: h.xStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem readW1_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w1 rest : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (w1.length + 1)
      ⟨some (.inr .readW1), (vs, o), mStk M (fun _ => [])
        { h with inp := Converter.encFst w1 ++ false :: rest }⟩
      ⟨some (.inr .checkW2), (vs, some false, o.2), mStk M (fun _ => [])
        { h with inp := rest, w1Stk := w1.reverse ++ h.w1Stk }⟩ := by
  induction w1 generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b xs ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW1), (vs, o), mStk M (fun _ => [])
            { h with inp := Converter.encFst (b :: xs) ++ false :: rest }⟩ =
          some ⟨some (.inr .readW1), (vs, some b, o.2), mStk M (fun _ => [])
            { h with inp := Converter.encFst xs ++ false :: rest, w1Stk := b :: h.w1Stk }⟩ := by
        simp [TM2.step, maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr,
          MAHost.get, MAHost.set]
      have hih := ih { h with w1Stk := b :: h.w1Stk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem checkW1_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w1 rest : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (w1.length + 1)
      ⟨some (.inr .checkW1), (vs, o), mStk M (fun _ => [])
        { h with inp := Converter.encFst w1 ++ false :: rest }⟩
      ⟨some (.inr .checkW2), (vs, some false, o.2), mStk M (fun _ => [])
        { h with inp := rest, w1Stk := w1.reverse ++ h.w1Stk }⟩ := by
  cases w1 with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b xs =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .checkW1), (vs, o), mStk M (fun _ => [])
            { h with inp := Converter.encFst (b :: xs) ++ false :: rest }⟩ =
          some ⟨some (.inr .readW1), (vs, some b, o.2), mStk M (fun _ => [])
            { h with inp := Converter.encFst xs ++ false :: rest, w1Stk := b :: h.w1Stk }⟩ := by
        simp [TM2.step, maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr,
          MAHost.get, MAHost.set]
      have hrest := readW1_run M eIn eOut d hd csP csQ hP hQ xs rest
        { h with w1Stk := b :: h.w1Stk } vs (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hrest

private theorem readW2_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w2 rest : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (w2.length + 1)
      ⟨some (.inr .readW2), (vs, o), mStk M (fun _ => [])
        { h with inp := Converter.encFst w2 ++ false :: rest }⟩
      ⟨some (.inr .checkEnd), (vs, some false, o.2), mStk M (fun _ => [])
        { h with inp := rest, w2Stk := w2.reverse ++ h.w2Stk }⟩ := by
  induction w2 generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b xs ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW2), (vs, o), mStk M (fun _ => [])
            { h with inp := Converter.encFst (b :: xs) ++ false :: rest }⟩ =
          some ⟨some (.inr .readW2), (vs, some b, o.2), mStk M (fun _ => [])
            { h with inp := Converter.encFst xs ++ false :: rest, w2Stk := b :: h.w2Stk }⟩ := by
        simp [TM2.step, maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr,
          MAHost.get, MAHost.set]
      have hih := ih { h with w2Stk := b :: h.w2Stk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem checkW2_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (w2 rest : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (w2.length + 1)
      ⟨some (.inr .checkW2), (vs, o), mStk M (fun _ => [])
        { h with inp := Converter.encFst w2 ++ false :: rest }⟩
      ⟨some (.inr .checkEnd), (vs, some false, o.2), mStk M (fun _ => [])
        { h with inp := rest, w2Stk := w2.reverse ++ h.w2Stk }⟩ := by
  cases w2 with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b xs =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .checkW2), (vs, o), mStk M (fun _ => [])
            { h with inp := Converter.encFst (b :: xs) ++ false :: rest }⟩ =
          some ⟨some (.inr .readW2), (vs, some b, o.2), mStk M (fun _ => [])
            { h with inp := Converter.encFst xs ++ false :: rest, w2Stk := b :: h.w2Stk }⟩ := by
        simp [TM2.step, maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inr,
          MAHost.get, MAHost.set]
      have hrest := readW2_run M eIn eOut d hd csP csQ hP hQ xs rest
        { h with w2Stk := b :: h.w2Stk } vs (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hrest

/-! ### Phase 3: Horner evaluation for `p` and `q` -/

private theorem hPMulCopy_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xs xb : List Bool) (mb : ℕ) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (xs.length + 1)
      ⟨some (.inr (.hPMulCopy j)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := xb, mBuf := List.replicate mb true }⟩
      ⟨some (.inr (.hPMulRest j)), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := [], xBuf := xs.reverse ++ xb,
          mBuf := List.replicate (xs.length + mb) true }⟩ := by
  induction xs generalizing xb mb o with
  | nil =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMulCopy j)), (vs, o), mStk M (fun _ => [])
            { h with xStk := b :: t, xBuf := xb, mBuf := List.replicate mb true }⟩ =
          some ⟨some (.inr (.hPMulCopy j)), (vs, some b, o.2), mStk M (fun _ => [])
            { h with xStk := t, xBuf := b :: xb, mBuf := List.replicate (mb + 1) true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (b :: xb) (mb + 1) (some b, o.2)
      have hsteps : t.length + 1 + 1 = (b :: t).length + 1 := by simp [List.length_cons]
      have hadd : t.length + (mb + 1) = (b :: t).length + mb := by simp [List.length_cons]; omega
      have hrev : t.reverse ++ b :: xb = (b :: t).reverse ++ xb := by simp
      simpa only [hsteps, hadd, hrev] using Run.head hstep hih

private theorem hPMulRest_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xb xs : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (xb.length + 1)
      ⟨some (.inr (.hPMulRest j)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := xb }⟩
      ⟨some (.inr (.hPMulPop j)), (vs, none, o.2), mStk M (fun _ => [])
        { h with xStk := xb.reverse ++ xs, xBuf := [] }⟩ := by
  induction xb generalizing xs o with
  | nil =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMulRest j)), (vs, o), mStk M (fun _ => [])
            { h with xStk := xs, xBuf := b :: t }⟩ =
          some ⟨some (.inr (.hPMulRest j)), (vs, some b, o.2), mStk M (fun _ => [])
            { h with xStk := b :: xs, xBuf := t }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have hih := ih (b :: xs) (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem hPMulPop_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (a mb : ℕ) (xs : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (a * (2 * xs.length + 3) + 1)
      ⟨some (.inr (.hPMulPop j)), (vs, o), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [], mStk := List.replicate a true,
          mBuf := List.replicate mb true }⟩
      ⟨some (.inr (.hPMove j)), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [], mStk := [],
          mBuf := List.replicate (csP[j.1]'(hP.symm ▸ j.2) + a * xs.length + mb) true }⟩ := by
  induction a generalizing mb o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.replicate_zero]
      refine Run.single ?_
      simp [maProg, TM2.stepAux, stepAux_pushN, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ a ih =>
      have ha_s : List.replicate (a + 1) true = true :: List.replicate a true := List.replicate_succ
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMulPop j)), (vs, o), mStk M (fun _ => [])
            { h with
              xStk := xs, xBuf := [], mStk := List.replicate (a + 1) true,
              mBuf := List.replicate mb true }⟩ =
          some ⟨some (.inr (.hPMulCopy j)), (vs, some true, o.2), mStk M (fun _ => [])
            { h with
              xStk := xs, xBuf := [], mStk := List.replicate a true,
              mBuf := List.replicate mb true }⟩ := by
        simp only [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          ha_s, List.head?_cons, List.tail_cons, Option.isSome_some, cond]
      have hcopy := hPMulCopy_run M eIn eOut d hd csP csQ hP hQ j xs [] mb
        { h with mStk := List.replicate a true } vs (some true, o.2)
      simp only [List.append_nil] at hcopy
      have hrest := hPMulRest_run M eIn eOut d hd csP csQ hP hQ j xs.reverse []
        { h with
          mStk := List.replicate a true,
          mBuf := List.replicate (xs.length + mb) true } vs (none, o.2)
      simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at hrest
      have hih := ih (xs.length + mb) (none, o.2)
      have hadd : csP[j.1]'(hP.symm ▸ j.2) + a * xs.length + (xs.length + mb) =
          csP[j.1]'(hP.symm ▸ j.2) + (a + 1) * xs.length + mb := by ring
      rw [hadd] at hih
      have hcomb := (Run.head hstep (hcopy.trans hrest)).trans hih
      have hsteps : xs.length + 1 + (xs.length + 1) + 1 + (a * (2 * xs.length + 3) + 1) =
          (a + 1) * (2 * xs.length + 3) + 1 := by ring
      simpa only [hsteps] using hcomb

private theorem hPMove_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (mb m : ℕ) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (mb + 1)
      ⟨some (.inr (.hPMove j)), (vs, o), mStk M (fun _ => [])
        { h with mStk := List.replicate m true, mBuf := List.replicate mb true }⟩
      ⟨some (if hlt : j.1 + 1 < d then .inr (.hPMulPop ⟨j.1 + 1, hlt⟩)
          else .inr (.hQMulPop ⟨0, hd⟩)),
        (vs, none, o.2), mStk M (fun _ => [])
        { h with mStk := List.replicate (mb + m) true, mBuf := [] }⟩ := by
  induction mb generalizing m o with
  | zero =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ mb ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hPMove j)), (vs, o), mStk M (fun _ => [])
            { h with mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ =
          some ⟨some (.inr (.hPMove j)), (vs, some true, o.2), mStk M (fun _ => [])
            { h with mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (m + 1) (some true, o.2)
      have hadd : mb + (m + 1) = mb + 1 + m := by omega
      rw [hadd] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem hornerP_from_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (idx : ℕ) (hidx : idx < d) (acc : ℕ) (xs : List Bool) (h : MAHost) (vs : M.σ)
    (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (hornerSteps (csP.drop idx) acc xs.length)
      ⟨some (.inr (.hPMulPop ⟨idx, hidx⟩)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := [], mStk := List.replicate acc true, mBuf := [] }⟩
      ⟨some (.inr (.hQMulPop ⟨0, hd⟩)), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [],
          mStk := List.replicate (hornerEval (csP.drop idx) acc xs.length) true, mBuf := [] }⟩ := by
  induction hr : d - idx generalizing idx acc o with
  | zero => omega
  | succ r ih =>
      have hdrop : csP.drop idx = (csP[idx]'(hP.symm ▸ hidx)) :: csP.drop (idx + 1) :=
        List.drop_eq_getElem_cons (hP.symm ▸ hidx)
      rw [hdrop, hornerSteps, hornerEval]
      have h1 := hPMulPop_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩ acc 0 xs h vs o
      simp only [List.replicate_zero, Nat.add_zero] at h1
      have h2 := hPMove_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩
        (csP[idx]'(hP.symm ▸ hidx) + acc * xs.length) 0 { h with xStk := xs, xBuf := [] } vs
        (none, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h2
      have hcomm : csP[idx]'(hP.symm ▸ hidx) + acc * xs.length =
          acc * xs.length + csP[idx]'(hP.symm ▸ hidx) := Nat.add_comm _ _
      by_cases hnext : idx + 1 < d
      · simp only [hnext, ↓reduceDIte] at h2
        have h3 := ih (idx + 1) hnext (acc * xs.length + csP[idx]'(hP.symm ▸ hidx)) (none, o.2)
          (by omega)
        have h2' : MRun M eIn eOut d hd csP csQ hP hQ
            (acc * xs.length + csP[idx]'(hP.symm ▸ hidx) + 1)
            ⟨some (.inr (.hPMove ⟨idx, hidx⟩)), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [], mStk := [],
                mBuf := List.replicate (csP[idx]'(hP.symm ▸ hidx) + acc * xs.length) true }⟩
            ⟨some (.inr (.hPMulPop ⟨idx + 1, hnext⟩)), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [],
                mStk := List.replicate (acc * xs.length + csP[idx]'(hP.symm ▸ hidx)) true,
                mBuf := [] }⟩ := by
          simpa only [hcomm] using h2
        have hcomb := (h1.trans h2').trans h3
        exact hcomb
      · simp only [hnext, ↓reduceDIte] at h2
        have hdrop_nil : csP.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop_nil, hornerSteps, hornerEval, Nat.add_zero]
        have h2' : MRun M eIn eOut d hd csP csQ hP hQ
            (acc * xs.length + csP[idx]'(hP.symm ▸ hidx) + 1)
            ⟨some (.inr (.hPMove ⟨idx, hidx⟩)), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [], mStk := [],
                mBuf := List.replicate (csP[idx]'(hP.symm ▸ hidx) + acc * xs.length) true }⟩
            ⟨some (.inr (.hQMulPop ⟨0, hd⟩)), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [],
                mStk := List.replicate (acc * xs.length + csP[idx]'(hP.symm ▸ hidx)) true,
                mBuf := [] }⟩ := by
          simpa only [hcomm] using h2
        exact h1.trans h2'

private theorem hornerP_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (xs : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (hornerSteps csP 0 xs.length)
      ⟨some (.inr (.hPMulPop ⟨0, hd⟩)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := [], mStk := [], mBuf := [] }⟩
      ⟨some (.inr (.hQMulPop ⟨0, hd⟩)), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [],
          mStk := List.replicate (hornerEval csP 0 xs.length) true, mBuf := [] }⟩ := by
  simpa using hornerP_from_run M eIn eOut d hd csP csQ hP hQ 0 hd 0 xs h vs o

private theorem hQMulCopy_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xs xb : List Bool) (qb : ℕ) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (xs.length + 1)
      ⟨some (.inr (.hQMulCopy j)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := xb, qBuf := List.replicate qb true }⟩
      ⟨some (.inr (.hQMulRest j)), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := [], xBuf := xs.reverse ++ xb,
          qBuf := List.replicate (xs.length + qb) true }⟩ := by
  induction xs generalizing xb qb o with
  | nil =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMulCopy j)), (vs, o), mStk M (fun _ => [])
            { h with xStk := b :: t, xBuf := xb, qBuf := List.replicate qb true }⟩ =
          some ⟨some (.inr (.hQMulCopy j)), (vs, some b, o.2), mStk M (fun _ => [])
            { h with xStk := t, xBuf := b :: xb, qBuf := List.replicate (qb + 1) true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (b :: xb) (qb + 1) (some b, o.2)
      have hsteps : t.length + 1 + 1 = (b :: t).length + 1 := by simp [List.length_cons]
      have hadd : t.length + (qb + 1) = (b :: t).length + qb := by simp [List.length_cons]; omega
      have hrev : t.reverse ++ b :: xb = (b :: t).reverse ++ xb := by simp
      simpa only [hsteps, hadd, hrev] using Run.head hstep hih

private theorem hQMulRest_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (xb xs : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (xb.length + 1)
      ⟨some (.inr (.hQMulRest j)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := xb }⟩
      ⟨some (.inr (.hQMulPop j)), (vs, none, o.2), mStk M (fun _ => [])
        { h with xStk := xb.reverse ++ xs, xBuf := [] }⟩ := by
  induction xb generalizing xs o with
  | nil =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMulRest j)), (vs, o), mStk M (fun _ => [])
            { h with xStk := xs, xBuf := b :: t }⟩ =
          some ⟨some (.inr (.hQMulRest j)), (vs, some b, o.2), mStk M (fun _ => [])
            { h with xStk := b :: xs, xBuf := t }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have hih := ih (b :: xs) (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem hQMulPop_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (a qb : ℕ) (xs : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (a * (2 * xs.length + 3) + 1)
      ⟨some (.inr (.hQMulPop j)), (vs, o), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [], qStk := List.replicate a true,
          qBuf := List.replicate qb true }⟩
      ⟨some (.inr (.hQMove j)), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [], qStk := [],
          qBuf := List.replicate (csQ[j.1]'(hQ.symm ▸ j.2) + a * xs.length + qb) true }⟩ := by
  induction a generalizing qb o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.replicate_zero]
      refine Run.single ?_
      simp [maProg, TM2.stepAux, stepAux_pushN, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ a ih =>
      have ha_s : List.replicate (a + 1) true = true :: List.replicate a true := List.replicate_succ
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMulPop j)), (vs, o), mStk M (fun _ => [])
            { h with
              xStk := xs, xBuf := [], qStk := List.replicate (a + 1) true,
              qBuf := List.replicate qb true }⟩ =
          some ⟨some (.inr (.hQMulCopy j)), (vs, some true, o.2), mStk M (fun _ => [])
            { h with
              xStk := xs, xBuf := [], qStk := List.replicate a true,
              qBuf := List.replicate qb true }⟩ := by
        simp only [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          ha_s, List.head?_cons, List.tail_cons, Option.isSome_some, cond]
      have hcopy := hQMulCopy_run M eIn eOut d hd csP csQ hP hQ j xs [] qb
        { h with qStk := List.replicate a true } vs (some true, o.2)
      simp only [List.append_nil] at hcopy
      have hrest := hQMulRest_run M eIn eOut d hd csP csQ hP hQ j xs.reverse []
        { h with
          qStk := List.replicate a true,
          qBuf := List.replicate (xs.length + qb) true } vs (none, o.2)
      simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at hrest
      have hih := ih (xs.length + qb) (none, o.2)
      have hadd : csQ[j.1]'(hQ.symm ▸ j.2) + a * xs.length + (xs.length + qb) =
          csQ[j.1]'(hQ.symm ▸ j.2) + (a + 1) * xs.length + qb := by ring
      rw [hadd] at hih
      have hcomb := (Run.head hstep (hcopy.trans hrest)).trans hih
      have hsteps : xs.length + 1 + (xs.length + 1) + 1 + (a * (2 * xs.length + 3) + 1) =
          (a + 1) * (2 * xs.length + 3) + 1 := by ring
      simpa only [hsteps] using hcomb

private theorem hQMove_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (j : Fin d) (qb qv : ℕ) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (qb + 1)
      ⟨some (.inr (.hQMove j)), (vs, o), mStk M (fun _ => [])
        { h with qStk := List.replicate qv true, qBuf := List.replicate qb true }⟩
      ⟨some (if hlt : j.1 + 1 < d then .inr (.hQMulPop ⟨j.1 + 1, hlt⟩)
          else .inr .readW),
        (vs, none, o.2), mStk M (fun _ => [])
        { h with qStk := List.replicate (qb + qv) true, qBuf := [] }⟩ := by
  induction qb generalizing qv o with
  | zero =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ qb ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr (.hQMove j)), (vs, o), mStk M (fun _ => [])
            { h with qStk := List.replicate qv true, qBuf := List.replicate (qb + 1) true }⟩ =
          some ⟨some (.inr (.hQMove j)), (vs, some true, o.2), mStk M (fun _ => [])
            { h with qStk := List.replicate (qv + 1) true, qBuf := List.replicate qb true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (qv + 1) (some true, o.2)
      have hadd : qb + (qv + 1) = qb + 1 + qv := by omega
      rw [hadd] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem hornerQ_from_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (idx : ℕ) (hidx : idx < d) (acc : ℕ) (xs : List Bool) (h : MAHost) (vs : M.σ)
    (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (hornerSteps (csQ.drop idx) acc xs.length)
      ⟨some (.inr (.hQMulPop ⟨idx, hidx⟩)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := [], qStk := List.replicate acc true, qBuf := [] }⟩
      ⟨some (.inr .readW), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [],
          qStk := List.replicate (hornerEval (csQ.drop idx) acc xs.length) true, qBuf := [] }⟩ := by
  induction hr : d - idx generalizing idx acc o with
  | zero => omega
  | succ r ih =>
      have hdrop : csQ.drop idx = (csQ[idx]'(hQ.symm ▸ hidx)) :: csQ.drop (idx + 1) :=
        List.drop_eq_getElem_cons (hQ.symm ▸ hidx)
      rw [hdrop, hornerSteps, hornerEval]
      have h1 := hQMulPop_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩ acc 0 xs h vs o
      simp only [List.replicate_zero, Nat.add_zero] at h1
      have h2 := hQMove_run M eIn eOut d hd csP csQ hP hQ ⟨idx, hidx⟩
        (csQ[idx]'(hQ.symm ▸ hidx) + acc * xs.length) 0 { h with xStk := xs, xBuf := [] } vs
        (none, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h2
      have hcomm : csQ[idx]'(hQ.symm ▸ hidx) + acc * xs.length =
          acc * xs.length + csQ[idx]'(hQ.symm ▸ hidx) := Nat.add_comm _ _
      by_cases hnext : idx + 1 < d
      · simp only [hnext, ↓reduceDIte] at h2
        have h3 := ih (idx + 1) hnext (acc * xs.length + csQ[idx]'(hQ.symm ▸ hidx)) (none, o.2)
          (by omega)
        have h2' : MRun M eIn eOut d hd csP csQ hP hQ
            (acc * xs.length + csQ[idx]'(hQ.symm ▸ hidx) + 1)
            ⟨some (.inr (.hQMove ⟨idx, hidx⟩)), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [], qStk := [],
                qBuf := List.replicate (csQ[idx]'(hQ.symm ▸ hidx) + acc * xs.length) true }⟩
            ⟨some (.inr (.hQMulPop ⟨idx + 1, hnext⟩)), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [],
                qStk := List.replicate (acc * xs.length + csQ[idx]'(hQ.symm ▸ hidx)) true,
                qBuf := [] }⟩ := by
          simpa only [hcomm] using h2
        exact (h1.trans h2').trans h3
      · simp only [hnext, ↓reduceDIte] at h2
        have hdrop_nil : csQ.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop_nil, hornerSteps, hornerEval, Nat.add_zero]
        have h2' : MRun M eIn eOut d hd csP csQ hP hQ
            (acc * xs.length + csQ[idx]'(hQ.symm ▸ hidx) + 1)
            ⟨some (.inr (.hQMove ⟨idx, hidx⟩)), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [], qStk := [],
                qBuf := List.replicate (csQ[idx]'(hQ.symm ▸ hidx) + acc * xs.length) true }⟩
            ⟨some (.inr .readW), (vs, none, o.2), mStk M (fun _ => [])
              { h with
                xStk := xs, xBuf := [],
                qStk := List.replicate (acc * xs.length + csQ[idx]'(hQ.symm ▸ hidx)) true,
                qBuf := [] }⟩ := by
          simpa only [hcomm] using h2
        exact h1.trans h2'

private theorem hornerQ_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (xs : List Bool) (h : MAHost) (vs : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (hornerSteps csQ 0 xs.length)
      ⟨some (.inr (.hQMulPop ⟨0, hd⟩)), (vs, o), mStk M (fun _ => [])
        { h with xStk := xs, xBuf := [], qStk := [], qBuf := [] }⟩
      ⟨some (.inr .readW), (vs, none, o.2), mStk M (fun _ => [])
        { h with
          xStk := xs, xBuf := [],
          qStk := List.replicate (hornerEval csQ 0 xs.length) true, qBuf := [] }⟩ := by
  simpa using hornerQ_from_run M eIn eOut d hd csP csQ hP hQ 0 hd 0 xs h vs o

/-! ### Phase 4: Delimited witness reader and `buildKS` -/

private theorem readW_ok_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (ws : List Bool) (b : ℕ) (h : MAHost) (v : M.σ) (o : Option Bool × Bool)
    (hb : (readDelim ws).1.length ≤ b) :
    ∃ s ≤ 2 * (readDelim ws).1.length + 2, ∃ o' : Option Bool × Bool,
      MRun M eIn eOut d hd csP csQ hP hQ s
        ⟨some (.inr .readW), (v, o), mStk M (fun _ => [])
          { h with w1Stk := ws, qStk := List.replicate b true }⟩
        ⟨some (.inr .buildKS), (v, o'), mStk M (fun _ => [])
          { h with
            w1Stk := (readDelim ws).2, wStk := (readDelim ws).1.reverse ++ h.wStk,
            qStk := List.replicate (b - (readDelim ws).1.length) true }⟩ := by
  match ws with
  | [] =>
      refine ⟨1, by simp [readDelim], (none, o.2), Run.single ?_⟩
      simp [maProg, readDelim, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | false :: t =>
      refine ⟨1, by simp [readDelim], (some false, o.2), Run.single ?_⟩
      simp [maProg, readDelim, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | [true] =>
      have h1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW), (v, o), mStk M (fun _ => [])
            { h with w1Stk := [true], qStk := List.replicate b true }⟩ =
          some ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
            { h with w1Stk := [], qStk := List.replicate b true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have h2 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
            { h with w1Stk := [], qStk := List.replicate b true }⟩ =
          some ⟨some (.inr .buildKS), (v, none, o.2), mStk M (fun _ => [])
            { h with w1Stk := [], qStk := List.replicate b true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      refine ⟨2, by simp [readDelim], (none, o.2), ?_⟩
      simpa [readDelim] using
        Run.head h1 (Run.single (Option.some.inj (by simpa [TM2.step] using h2)))
  | true :: bit :: t =>
      simp only [readDelim, List.length_cons] at hb
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have h1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readW), (v, o), mStk M (fun _ => [])
            { h with w1Stk := true :: bit :: t, qStk := List.replicate (b' + 1) true }⟩ =
          some ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
            { h with w1Stk := bit :: t, qStk := List.replicate (b' + 1) true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have h2 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
            { h with w1Stk := bit :: t, qStk := List.replicate (b' + 1) true }⟩ =
          some ⟨some (.inr .readW), (v, some true, bit), mStk M (fun _ => [])
            { h with w1Stk := t, wStk := bit :: h.wStk, qStk := List.replicate b' true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      obtain ⟨s, hs, o', hrec⟩ := readW_ok_run M eIn eOut d hd csP csQ hP hQ t b'
        { h with wStk := bit :: h.wStk } v (some true, bit) (by omega)
      refine ⟨s + 2, by simp only [readDelim, List.length_cons]; omega, o', ?_⟩
      have hsub : b' + 1 - ((readDelim t).1.length + 1) = b' - (readDelim t).1.length := by omega
      simpa [readDelim, List.reverse_cons, List.append_assoc, hsub] using
        Run.head h1 (Run.head h2 hrec)
termination_by ws.length

private theorem readW_fail_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (ws : List Bool) (b : ℕ) (h : MAHost) (hout : h.out = []) (v : M.σ)
    (o : Option Bool × Bool) (hb : b < (readDelim ws).1.length) :
    ∃ s ≤ 2 * b + 2 + ({ h with w1Stk := ws, qStk := List.replicate b true } : MAHost).cleanLen +
        18,
      MRun M eIn eOut d hd csP csQ hP hQ s
        ⟨some (.inr .readW), (v, o), mStk M (fun _ => [])
          { h with w1Stk := ws, qStk := List.replicate b true }⟩
        ⟨none, (v, none, false), mStk M (fun _ => []) { out := [false] }⟩ := by
  match ws with
  | [] => simp [readDelim] at hb
  | false :: _ => simp [readDelim] at hb
  | [true] => simp [readDelim] at hb
  | true :: bit :: t =>
      simp only [readDelim, List.length_cons] at hb
      cases b with
      | zero =>
          have h1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .readW), (v, o), mStk M (fun _ => [])
                { h with w1Stk := true :: bit :: t, qStk := [] }⟩ =
              some ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
                { h with w1Stk := bit :: t, qStk := [] }⟩ := by
            simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
          have h2 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
                { h with w1Stk := bit :: t, qStk := [] }⟩ =
              some ⟨some (.inr (.clean false 0)), (v, none, bit), mStk M (fun _ => [])
                { h with w1Stk := t, qStk := [] }⟩ := by
            simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
          have hcl := clean_all_run M eIn eOut d hd csP csQ hP hQ false
            { h with w1Stk := t, qStk := [] } hout v (none, bit)
          refine ⟨_, ?_, Run.head h1 (Run.head h2 hcl)⟩
          simp only [MAHost.cleanLen_eq, List.length_cons, List.length_nil, List.length_replicate]
          omega
      | succ b' =>
          have h1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .readW), (v, o), mStk M (fun _ => [])
                { h with w1Stk := true :: bit :: t, qStk := List.replicate (b' + 1) true }⟩ =
              some ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
                { h with w1Stk := bit :: t, qStk := List.replicate (b' + 1) true }⟩ := by
            simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
          have h2 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .readWBit), (v, some true, o.2), mStk M (fun _ => [])
                { h with w1Stk := bit :: t, qStk := List.replicate (b' + 1) true }⟩ =
              some ⟨some (.inr .readW), (v, some true, bit), mStk M (fun _ => [])
                { h with w1Stk := t, wStk := bit :: h.wStk, qStk := List.replicate b' true }⟩ := by
            simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
              List.replicate_succ]
          obtain ⟨s', hs', hrec⟩ := readW_fail_run M eIn eOut d hd csP csQ hP hQ t b'
            { h with wStk := bit :: h.wStk } hout v (some true, bit) (by omega)
          refine ⟨s' + 2, ?_, Run.head h1 (Run.head h2 hrec)⟩
          simp only [MAHost.cleanLen_eq, List.length_cons, List.length_replicate] at hs' ⊢
          omega
termination_by ws.length

private theorem buildKS_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (m mb k s : ℕ) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (m + 1)
      ⟨some (.inr .buildKS), (v, o), mStk M (fun _ => [])
        { h with
          mStk := List.replicate m true, mBuf := List.replicate mb true,
          kStk := List.replicate k true, sStk := List.replicate s true }⟩
      ⟨some (.inr .restoreMInit), (v, none, o.2), mStk M (fun _ => [])
        { h with
          mStk := [], mBuf := List.replicate (m + mb) true,
          kStk := List.replicate (156 * m + 13 + k) true,
          sStk := List.replicate (13 * m + 1 + s) true }⟩ := by
  induction m generalizing mb k s o with
  | zero =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, stepAux_pushN, mStk, update_mStk_inr, MAHost.get, MAHost.set,
        List.replicate_add]
  | succ m ih =>
      have hm_s : List.replicate (m + 1) true = true :: List.replicate m true := List.replicate_succ
      have hmb_s : List.replicate (mb + 1) true = true :: List.replicate mb true :=
        List.replicate_succ
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .buildKS), (v, o), mStk M (fun _ => [])
            { h with
              mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true,
              kStk := List.replicate k true, sStk := List.replicate s true }⟩ =
          some ⟨some (.inr .buildKS), (v, some true, o.2), mStk M (fun _ => [])
            { h with
              mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true,
              kStk := List.replicate (156 + k) true, sStk := List.replicate (13 + s) true }⟩ := by
        simp only [TM2.step, maProg, TM2.stepAux, stepAux_pushN, mStk, update_mStk_inr,
          MAHost.get, MAHost.set, hm_s, hmb_s, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond, List.replicate_add]
      have hih := ih (mb + 1) (156 + k) (13 + s) (some true, o.2)
      have h1 : m + (mb + 1) = m + 1 + mb := by omega
      have h2 : 156 * m + 13 + (156 + k) = 156 * (m + 1) + 13 + k := by omega
      have h3 : 13 * m + 1 + (13 + s) = 13 * (m + 1) + 1 + s := by omega
      rw [h1, h2, h3] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem restoreMInit_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (mb m : ℕ) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (mb + 1)
      ⟨some (.inr .restoreMInit), (v, o), mStk M (fun _ => [])
        { h with mStk := List.replicate m true, mBuf := List.replicate mb true }⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2), mStk M (fun _ => [])
        { h with mStk := List.replicate (mb + m) true, mBuf := [] }⟩ := by
  induction mb generalizing m o with
  | zero =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ mb ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreMInit), (v, o), mStk M (fun _ => [])
            { h with mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ =
          some ⟨some (.inr .restoreMInit), (v, some true, o.2), mStk M (fun _ => [])
            { h with mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (m + 1) (some true, o.2)
      have h1 : mb + (m + 1) = mb + 1 + m := by omega
      rw [h1] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

/-! ### Phase 5: Trial gadgets, sub-machine simulation, and loops -/

private theorem xorPop_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (m mb : ℕ) (S : ∀ k, List (M.Γ k)) (w1 w2 : List Bool) (h : MAHost) (v : M.σ)
    (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (m + 1)
      ⟨some (.inr .xorPop), (v, o), mStk M S
        { h with
          w1Stk := w1, w2Stk := w2, mStk := List.replicate m true,
          mBuf := List.replicate mb true }⟩
      ⟨some (.inr .restoreM), (v, none, false), mStk M S
        { h with
          w1Stk := w1.drop m, w2Stk := w2.drop m,
          w2Buf := (takePad m w2).reverse ++ h.w2Buf,
          rStk := (xorList (takePad m w1) (takePad m w2)).reverse ++ h.rStk,
          mStk := [], mBuf := List.replicate (m + mb) true }⟩ := by
  induction m generalizing mb w1 w2 h o with
  | zero =>
      refine Run.single ?_
      simp [maProg, takePad, xorList, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ m ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .xorPop), (v, o), mStk M S
            { h with
              w1Stk := w1, w2Stk := w2, mStk := List.replicate (m + 1) true,
              mBuf := List.replicate mb true }⟩ =
          some ⟨some (.inr .xorPop), (v, w1.head?, w2.head?.getD false), mStk M S
            { h with
              w1Stk := w1.tail, w2Stk := w2.tail, w2Buf := w2.head?.getD false :: h.w2Buf,
              rStk := xor (w1.head?.getD false) (w2.head?.getD false) :: h.rStk,
              mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (mb + 1) w1.tail w2.tail
        { h with
          w2Buf := w2.head?.getD false :: h.w2Buf,
          rStk := xor (w1.head?.getD false) (w2.head?.getD false) :: h.rStk }
        (w1.head?, w2.head?.getD false)
      have hdw1 : w1.tail.drop m = w1.drop (m + 1) := by cases w1 <;> simp
      have hdw2 : w2.tail.drop m = w2.drop (m + 1) := by cases w2 <;> simp
      have htp2 : (takePad m w2.tail).reverse ++ (w2.head?.getD false :: h.w2Buf) =
          (takePad (m + 1) w2).reverse ++ h.w2Buf := by
        cases w2 <;> simp [takePad]
      have hxr : (xorList (takePad m w1.tail) (takePad m w2.tail)).reverse ++
          (xor (w1.head?.getD false) (w2.head?.getD false) :: h.rStk) =
          (xorList (takePad (m + 1) w1) (takePad (m + 1) w2)).reverse ++ h.rStk := by
        cases w1 <;> cases w2 <;> simp [takePad, xorList]
      have hmb : m + (mb + 1) = m + 1 + mb := by omega
      rw [hdw1, hdw2, htp2, hxr, hmb] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem restoreM_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (mb m : ℕ) (S : ∀ k, List (M.Γ k)) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (mb + 1)
      ⟨some (.inr .restoreM), (v, o), mStk M S
        { h with mStk := List.replicate m true, mBuf := List.replicate mb true }⟩
      ⟨some (.inr .emitR), (v, none, o.2), mStk M S
        { h with mStk := List.replicate (mb + m) true, mBuf := [] }⟩ := by
  induction mb generalizing m o with
  | zero =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ mb ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreM), (v, o), mStk M S
            { h with mStk := List.replicate m true, mBuf := List.replicate (mb + 1) true }⟩ =
          some ⟨some (.inr .restoreM), (v, some true, o.2), mStk M S
            { h with mStk := List.replicate (m + 1) true, mBuf := List.replicate mb true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (m + 1) (some true, o.2)
      have h1 : mb + (m + 1) = mb + 1 + m := by omega
      rw [h1] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem emitR_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (rs : List Bool) (acc : List (M.Γ M.k₀)) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (rs.length + 1)
      ⟨some (.inr .emitR), (v, o), mStk M (Function.update (fun _ => []) M.k₀ acc)
        { h with rStk := rs }⟩
      ⟨some (.inr .emitW), (v, none, o.2),
        mStk M (Function.update (fun _ => []) M.k₀
          (eIn false :: ((Converter.encSnd rs.reverse).map eIn ++ acc)))
          { h with rStk := [] }⟩ := by
  induction rs generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encSnd, TM2.stepAux, mStk, update_mStk_inl, update_mStk_inr,
        MAHost.get, MAHost.set, Function.update_idem]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .emitR), (v, o), mStk M (Function.update (fun _ => []) M.k₀ acc)
            { h with rStk := b :: t }⟩ =
          some ⟨some (.inr .emitR), (v, some b, o.2),
            mStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn b :: eIn false :: acc))
              { h with rStk := t }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inl, update_mStk_inr,
          MAHost.get, MAHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: eIn false :: acc) (some b, o.2)
      have henc : (Converter.encSnd t.reverse).map eIn ++
          (eIn true :: eIn b :: eIn false :: acc) =
          (Converter.encSnd (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encSnd, List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem emitW_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (ws : List Bool) (acc : List (M.Γ M.k₀)) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (ws.length + 1)
      ⟨some (.inr .emitW), (v, o), mStk M (Function.update (fun _ => []) M.k₀ acc)
        { h with wStk := ws }⟩
      ⟨some (.inr .restoreW), (v, none, o.2),
        mStk M (Function.update (fun _ => []) M.k₀
          (eIn false :: ((Converter.encFst ws.reverse).map eIn ++ acc)))
          { h with wStk := [], wBuf := ws.reverse ++ h.wBuf }⟩ := by
  induction ws generalizing acc h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inl, update_mStk_inr,
        MAHost.get, MAHost.set, Function.update_idem]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .emitW), (v, o), mStk M (Function.update (fun _ => []) M.k₀ acc)
            { h with wStk := b :: t }⟩ =
          some ⟨some (.inr .emitW), (v, some b, o.2),
            mStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc))
              { h with wStk := t, wBuf := b :: h.wBuf }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inl, update_mStk_inr,
          MAHost.get, MAHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc)
        { h with wBuf := b :: h.wBuf } (some b, o.2)
      have henc : (Converter.encFst t.reverse).map eIn ++
          (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc) =
          (Converter.encFst (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encFst, List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem restoreW_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (wb : List Bool) (S : ∀ k, List (M.Γ k)) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (wb.length + 1)
      ⟨some (.inr .restoreW), (v, o), mStk M S { h with wBuf := wb }⟩
      ⟨some (.inr .emitX), (v, none, o.2),
        mStk M S { h with wStk := wb.reverse ++ h.wStk, wBuf := [] }⟩ := by
  induction wb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreW), (v, o), mStk M S { h with wBuf := b :: t }⟩ =
          some ⟨some (.inr .restoreW), (v, some b, o.2),
            mStk M S { h with wStk := b :: h.wStk, wBuf := t }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have hih := ih { h with wStk := b :: h.wStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem emitX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (xs : List Bool) (acc : List (M.Γ M.k₀)) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (xs.length + 1)
      ⟨some (.inr .emitX), (v, o), mStk M (Function.update (fun _ => []) M.k₀ acc)
        { h with xStk := xs }⟩
      ⟨some (.inr .restoreX), (v, none, o.2),
        mStk M (Function.update (fun _ => []) M.k₀ ((Converter.encFst xs.reverse).map eIn ++ acc))
          { h with xStk := [], xBuf := xs.reverse ++ h.xBuf }⟩ := by
  induction xs generalizing acc h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, Converter.encFst, TM2.stepAux, mStk, update_mStk_inl, update_mStk_inr,
        MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .emitX), (v, o), mStk M (Function.update (fun _ => []) M.k₀ acc)
            { h with xStk := b :: t }⟩ =
          some ⟨some (.inr .emitX), (v, some b, o.2),
            mStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc))
              { h with xStk := t, xBuf := b :: h.xBuf }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inl, update_mStk_inr,
          MAHost.get, MAHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc)
        { h with xBuf := b :: h.xBuf } (some b, o.2)
      have henc : (Converter.encFst t.reverse).map eIn ++
          (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc) =
          (Converter.encFst (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encFst, List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem restoreX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (xb : List Bool) (S : ∀ k, List (M.Γ k)) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (xb.length + 1)
      ⟨some (.inr .restoreX), (v, o), mStk M S { h with xBuf := xb }⟩
      ⟨some (.inl M.main), (v, none, false),
        mStk M S { h with xStk := xb.reverse ++ h.xStk, xBuf := [] }⟩ := by
  induction xb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreX), (v, o), mStk M S { h with xBuf := b :: t }⟩ =
          some ⟨some (.inr .restoreX), (v, some b, o.2),
            mStk M S { h with xStk := b :: h.xStk, xBuf := t }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have hih := ih { h with xStk := b :: h.xStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private def labM (M : FinTM2) (d : ℕ) : Option M.Λ → Option (MAΛ M d)
  | some l => some (.inl l)
  | none => some (.inr .readSubOut)

private def embM (M : FinTM2) (d : ℕ) (h : MAHost) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (MAΓ M) (MAΛ M d) (MAσ M) :=
  ⟨labM M d c.l, (c.var, none, false), mStk M c.stk h⟩

private theorem stepAux_liftM (M : FinTM2) (d : ℕ) (h : MAHost)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M d q) (v, none, false) (mStk M S h) =
      embM M d h (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftM, TM2.stepAux, mStk, update_mStk_inl]; exact ih v _
  | peek k f q ih =>
      simp only [liftM, TM2.stepAux, mStk]; exact ih _ S
  | pop k f q ih =>
      simp only [liftM, TM2.stepAux, mStk, update_mStk_inl]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
      simp only [liftM, TM2.stepAux]; cases p v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto f => rfl
  | load f q ih =>
      simp only [liftM, TM2.stepAux]; exact ih _ S
  | halt => rfl

private theorem run_embM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (h : MAHost) {n : ℕ} {c₁ c₂ : TM2.Cfg M.Γ M.Λ M.σ} (hr : Run M.m n c₁ c₂) :
    MRun M eIn eOut d hd csP csQ hP hQ n (embM M d h c₁) (embM M d h c₂) := by
  refine TM2Composition.iter_sim (embM M d h) ?_ n c₁ c₂ hr
  intro a b hstep
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hstep
  · simp only [TM2.step, Option.some.injEq] at hstep
    subst hstep
    simp only [embM, labM, TM2.step, maProg]
    rw [stepAux_liftM]
    rfl

private theorem restoreK_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (kb k : ℕ) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (kb + 1)
      ⟨some (.inr .restoreK), (v, o), mStk M (fun _ => [])
        { h with kStk := List.replicate k true, kBuf := List.replicate kb true }⟩
      ⟨some (.inr .restoreW2), (v, none, o.2), mStk M (fun _ => [])
        { h with kStk := List.replicate (kb + k) true, kBuf := [] }⟩ := by
  induction kb generalizing k o with
  | zero =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ kb ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreK), (v, o), mStk M (fun _ => [])
            { h with kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true }⟩ =
          some ⟨some (.inr .restoreK), (v, some true, o.2), mStk M (fun _ => [])
            { h with kStk := List.replicate (k + 1) true, kBuf := List.replicate kb true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (k + 1) (some true, o.2)
      have h1 : kb + (k + 1) = kb + 1 + k := by omega
      rw [h1] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem restoreW2_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (wb : List Bool) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (wb.length + 1)
      ⟨some (.inr .restoreW2), (v, o), mStk M (fun _ => []) { h with w2Buf := wb }⟩
      ⟨some (.inr .cmpMaj), (v, none, o.2), mStk M (fun _ => [])
        { h with w2Stk := wb.reverse ++ h.w2Stk, w2Buf := [] }⟩ := by
  induction wb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | cons b t ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .restoreW2), (v, o), mStk M (fun _ => []) { h with w2Buf := b :: t }⟩ =
          some ⟨some (.inr .restoreW2), (v, some b, o.2), mStk M (fun _ => [])
            { h with w2Stk := b :: h.w2Stk, w2Buf := t }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have hih := ih { h with w2Stk := b :: h.w2Stk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head hstep hih

private theorem drainNo_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (n : ℕ) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (n + 1)
      ⟨some (.inr .drainNo), (v, o), mStk M (fun _ => [])
        { h with noStk := List.replicate n true }⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2), mStk M (fun _ => []) { h with noStk := [] }⟩ := by
  induction n generalizing o with
  | zero =>
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
  | succ n ih =>
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .drainNo), (v, o), mStk M (fun _ => [])
            { h with noStk := List.replicate (n + 1) true }⟩ =
          some ⟨some (.inr .drainNo), (v, some true, o.2), mStk M (fun _ => [])
            { h with noStk := List.replicate n true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih (some true, o.2)
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem cmpMaj_gt_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (yes no : ℕ) (hgt : no < yes) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (no + 1)
      ⟨some (.inr .cmpMaj), (v, o), mStk M (fun _ => [])
        { h with yesStk := List.replicate yes true, noStk := List.replicate no true }⟩
      ⟨some (.inr (.clean true 0)), (v, some true, o.2), mStk M (fun _ => [])
        { h with yesStk := List.replicate (yes - no - 1) true, noStk := [] }⟩ := by
  induction no generalizing yes o with
  | zero =>
      obtain ⟨y', rfl⟩ : ∃ y', yes = y' + 1 := ⟨yes - 1, by omega⟩
      refine Run.single ?_
      simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set, List.replicate_succ]
  | succ no ih =>
      obtain ⟨y', rfl⟩ : ∃ y', yes = y' + 1 := ⟨yes - 1, by omega⟩
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .cmpMaj), (v, o), mStk M (fun _ => [])
            { h with
              yesStk := List.replicate (y' + 1) true,
              noStk := List.replicate (no + 1) true }⟩ =
          some ⟨some (.inr .cmpMaj), (v, some true, o.2), mStk M (fun _ => [])
            { h with yesStk := List.replicate y' true, noStk := List.replicate no true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih y' (by omega) (some true, o.2)
      have hsub : y' - no - 1 = y' + 1 - (no + 1) - 1 := by omega
      rw [hsub] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem cmpMaj_le_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (yes no : ℕ) (hle : yes ≤ no) (h : MAHost) (v : M.σ) (o : Option Bool × Bool) :
    MRun M eIn eOut d hd csP csQ hP hQ (no + 1)
      ⟨some (.inr .cmpMaj), (v, o), mStk M (fun _ => [])
        { h with yesStk := List.replicate yes true, noStk := List.replicate no true }⟩
      ⟨some (.inr .shiftLoop), (v, none, o.2), mStk M (fun _ => [])
        { h with yesStk := [], noStk := [] }⟩ := by
  induction yes generalizing no o with
  | zero =>
      cases no with
      | zero =>
          refine Run.single ?_
          simp [maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      | succ n' =>
          have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .cmpMaj), (v, o), mStk M (fun _ => [])
                { h with yesStk := [], noStk := List.replicate (n' + 1) true }⟩ =
              some ⟨some (.inr .drainNo), (v, none, o.2), mStk M (fun _ => [])
                { h with yesStk := [], noStk := List.replicate n' true }⟩ := by
            simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
              List.replicate_succ]
          have hdr := drainNo_run M eIn eOut d hd csP csQ hP hQ n' { h with yesStk := [] } v
            (none, o.2)
          simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hdr
  | succ y' ih =>
      obtain ⟨n', rfl⟩ : ∃ n', no = n' + 1 := ⟨no - 1, by omega⟩
      have hstep : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .cmpMaj), (v, o), mStk M (fun _ => [])
            { h with
              yesStk := List.replicate (y' + 1) true,
              noStk := List.replicate (n' + 1) true }⟩ =
          some ⟨some (.inr .cmpMaj), (v, some true, o.2), mStk M (fun _ => [])
            { h with yesStk := List.replicate y' true, noStk := List.replicate n' true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hih := ih n' (by omega) (some true, o.2)
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head hstep hih

private theorem trialLoop_run {R : List Bool × List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (x w : List Bool) (m b k kb yes no : ℕ) (hw_len : w.length ≤ b) (w1 w2 : List Bool)
    (h : MAHost) (hx : h.xStk = x.reverse) (hxB : h.xBuf = [])
    (hwS : h.wStk = w.reverse) (hwB : h.wBuf = []) (hrS : h.rStk = []) (hmB : h.mBuf = [])
    (o : Option Bool × Bool) :
    let M := hR.tm
    let eIn := hR.inputAlphabet.symm
    let eOut := hR.outputAlphabet
    let T := hR.time.eval (6 * x.length + 6 * b + 3 * m + 2)
    let perTrial := 2 * b + 3 * m + 2 * x.length + 11 + T
    let res := maTrialTally R x w m k w1 w2 yes no
    ∃ steps ≤ k * perTrial + 1,
      MRun M eIn eOut d hd csP csQ hP hQ steps
        ⟨some (.inr .trialLoop), (M.initialState, o), mStk M (fun _ => [])
          { h with
            w1Stk := w1, w2Stk := w2, mStk := List.replicate m true,
            kStk := List.replicate k true, kBuf := List.replicate kb true,
            yesStk := List.replicate yes true, noStk := List.replicate no true }⟩
        ⟨some (.inr .restoreK), (M.initialState, none, false), mStk M (fun _ => [])
          { h with
            w1Stk := w1.drop (k * m), w2Stk := w2.drop (k * m),
            w2Buf := (takePad (k * m) w2).reverse ++ h.w2Buf,
            mStk := List.replicate m true, kStk := [],
            kBuf := List.replicate (k + kb) true,
            yesStk := List.replicate res.1 true, noStk := List.replicate res.2 true }⟩ := by
  induction k generalizing kb yes no w1 w2 h o with
  | zero =>
      intro M eIn eOut T perTrial res
      refine ⟨1, by omega, Run.single ?_⟩
      simp [maProg, maTrialTally, takePad, TM2.stepAux, mStk, update_mStk_inr,
        MAHost.get, MAHost.set, res]
  | succ k ih =>
      intro M eIn eOut T perTrial res
      have hstep1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .trialLoop), (M.initialState, o), mStk M (fun _ => [])
            { h with
              w1Stk := w1, w2Stk := w2, mStk := List.replicate m true,
              kStk := List.replicate (k + 1) true, kBuf := List.replicate kb true,
              yesStk := List.replicate yes true, noStk := List.replicate no true }⟩ =
          some ⟨some (.inr .xorPop), (M.initialState, some true, o.2), mStk M (fun _ => [])
            { h with
              w1Stk := w1, w2Stk := w2, mStk := List.replicate m true,
              kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
              yesStk := List.replicate yes true, noStk := List.replicate no true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set,
          List.replicate_succ]
      have hXor := xorPop_run M eIn eOut d hd csP csQ hP hQ m 0 (fun _ => []) w1 w2
        { h with
          kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
          yesStk := List.replicate yes true, noStk := List.replicate no true }
        M.initialState (some true, o.2)
      simp only [List.replicate_zero, Nat.add_zero, hrS, List.append_nil] at hXor
      have hmB_eq : { h with
          w1Stk := w1, w2Stk := w2, rStk := [],
          mStk := List.replicate m true, mBuf := [],
          kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
          yesStk := List.replicate yes true, noStk := List.replicate no true } =
          { h with
            w1Stk := w1, w2Stk := w2, mStk := List.replicate m true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } := by
        cases h; simp_all
      rw [hmB_eq] at hXor
      set r := xorList (takePad m w1) (takePad m w2)
      have hRestM := restoreM_run M eIn eOut d hd csP csQ hP hQ m 0 (fun _ => [])
        { h with
          w1Stk := w1.drop m, w2Stk := w2.drop m,
          w2Buf := (takePad m w2).reverse ++ h.w2Buf, rStk := r.reverse,
          kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
          yesStk := List.replicate yes true, noStk := List.replicate no true }
        M.initialState (none, false)
      simp only [List.replicate_zero, Nat.add_zero] at hRestM
      have hmB_eq2 : { h with
          w1Stk := w1.drop m, w2Stk := w2.drop m,
          w2Buf := (takePad m w2).reverse ++ h.w2Buf, rStk := r.reverse,
          mStk := List.replicate m true, mBuf := [],
          kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
          yesStk := List.replicate yes true, noStk := List.replicate no true } =
          { h with
            w1Stk := w1.drop m, w2Stk := w2.drop m,
            w2Buf := (takePad m w2).reverse ++ h.w2Buf, rStk := r.reverse,
            mStk := List.replicate m true,
            kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
            yesStk := List.replicate yes true, noStk := List.replicate no true } := by
        cases h; simp_all
      rw [hmB_eq2] at hRestM
      set hMid : MAHost := { h with
        w1Stk := w1.drop m, w2Stk := w2.drop m,
        w2Buf := (takePad m w2).reverse ++ h.w2Buf, mStk := List.replicate m true,
        kStk := List.replicate k true, kBuf := List.replicate (kb + 1) true,
        yesStk := List.replicate yes true, noStk := List.replicate no true }
      have hEmitR := emitR_run M eIn eOut d hd csP csQ hP hQ r.reverse [] hMid
        M.initialState (none, false)
      have hupd0 : Function.update (fun j : M.K => ([] : List (M.Γ j))) M.k₀ [] = fun _ => [] :=
        Function.update_eq_self M.k₀ (fun j : M.K => ([] : List (M.Γ j)))
      have hlen_r : r.length = m := by
        dsimp only [r]
        rw [length_xorList (by rw [length_takePad, length_takePad]), length_takePad]
      simp only [hupd0, List.length_reverse, List.reverse_reverse, List.append_nil,
        hlen_r] at hEmitR
      have hrS_eq : { hMid with rStk := [] } = hMid := by
        dsimp only [hMid]; cases h; simp_all
      rw [hrS_eq] at hEmitR
      have hEmitW := emitW_run M eIn eOut d hd csP csQ hP hQ w.reverse
        (eIn false :: (Converter.encSnd r).map eIn) hMid M.initialState (none, false)
      simp only [List.length_reverse, List.reverse_reverse] at hEmitW
      have hw_eq : { hMid with wStk := w.reverse } = hMid := by
        dsimp only [hMid]; cases h; simp_all
      have hwB_mid : hMid.wBuf = [] := hwB
      rw [hw_eq, hwB_mid, List.append_nil] at hEmitW
      have hRestW := restoreW_run M eIn eOut d hd csP csQ hP hQ w
        (Function.update (fun _ => []) M.k₀
          (eIn false :: ((Converter.encFst w).map eIn ++
            (eIn false :: (Converter.encSnd r).map eIn))))
        { hMid with wStk := [] } M.initialState (none, false)
      simp only [List.append_nil] at hRestW
      have hMid_restW : { hMid with wStk := w.reverse, wBuf := [] } = hMid := by
        dsimp only [hMid]; cases h; simp_all
      rw [hMid_restW] at hRestW
      have hEmitX := emitX_run M eIn eOut d hd csP csQ hP hQ x.reverse
        (eIn false :: ((Converter.encFst w).map eIn ++
          (eIn false :: (Converter.encSnd r).map eIn)))
        hMid M.initialState (none, false)
      simp only [List.length_reverse, List.reverse_reverse] at hEmitX
      have hx_eq : { hMid with xStk := x.reverse } = hMid := by
        dsimp only [hMid]; cases h; simp_all
      have hxB_mid : hMid.xBuf = [] := hxB
      rw [hx_eq, hxB_mid, List.append_nil] at hEmitX
      have hRestX := restoreX_run M eIn eOut d hd csP csQ hP hQ x
        (Function.update (fun _ => []) M.k₀
          ((Converter.encFst x).map eIn ++
            (eIn false :: ((Converter.encFst w).map eIn ++
              (eIn false :: (Converter.encSnd r).map eIn)))))
        { hMid with xStk := [] } M.initialState (none, false)
      simp only [List.append_nil] at hRestX
      have hMid_restX : { hMid with xStk := x.reverse, xBuf := [] } = hMid := by
        dsimp only [hMid]; cases h; simp_all
      rw [hMid_restX] at hRestX
      have hsub_in : ((Converter.encFst x).map eIn ++
          (eIn false :: ((Converter.encFst w).map eIn ++
            (eIn false :: (Converter.encSnd r).map eIn)))) =
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
            (x, w, r)).map eIn := by
        change _ = (bitEncode (x, w, r)).map eIn
        rw [bitEncode_triple_listBool]
        simp [List.map_append]
      rw [hsub_in] at hEmitX hRestX
      obtain ⟨⟨sSub, hSubRun⟩, hsSub_le⟩ := hR.outputsFun (x, w, r)
      have hSubEmb := run_embM M eIn eOut d hd csP csQ hP hQ hMid hSubRun
      have hinit_eq : embM M d hMid
          (initList M (((BitstringEncoding.toEncoding
            (α := List Bool × List Bool × List Bool)).encode (x, w, r)).map eIn)) =
          ⟨some (.inl M.main), (M.initialState, none, false),
            mStk M (Function.update (fun _ => []) M.k₀
              (((BitstringEncoding.toEncoding
                (α := List Bool × List Bool × List Bool)).encode (x, w, r)).map eIn))
              hMid⟩ := by
        unfold embM initList labM
        congr 1; funext j; rcases j with j | j
        · by_cases hj : j = M.k₀
          · subst hj; simp [mStk]
          · simp [mStk, hj]
        · simp [mStk]
      have hhalt_eq : embM M d hMid
          (haltList M (((BitstringEncoding.toEncoding (α := Bool)).encode
            (R (x, w, r))).map hR.outputAlphabet.symm)) =
          ⟨some (.inr .readSubOut), (M.initialState, none, false),
            mStk M (Function.update (fun _ => []) M.k₁
              [hR.outputAlphabet.symm (R (x, w, r))]) hMid⟩ := by
        unfold embM haltList labM
        congr 1; funext j; rcases j with j | j
        · by_cases hj : j = M.k₁
          · subst hj
            have hbe : (BitstringEncoding.toEncoding (α := Bool)).encode (R (x, w, r)) =
                [R (x, w, r)] := rfl
            simp [mStk, hbe]
          · simp [mStk, hj]
        · simp [mStk]
      change MRun M eIn eOut d hd csP csQ hP hQ sSub
        (embM M d hMid (initList M (((BitstringEncoding.toEncoding
          (α := List Bool × List Bool × List Bool)).encode (x, w, r)).map eIn)))
        (embM M d hMid (haltList M (((BitstringEncoding.toEncoding (α := Bool)).encode
          (R (x, w, r))).map hR.outputAlphabet.symm))) at hSubEmb
      rw [hinit_eq, hhalt_eq] at hSubEmb
      have hlen_in : ((BitstringEncoding.toEncoding
          (α := List Bool × List Bool × List Bool)).encode (x, w, r)).length ≤
          6 * x.length + 6 * b + 3 * m + 2 := by
        change (bitEncode (x, w, r)).length ≤ _
        rw [bitEncode_triple_listBool, List.length_append, List.length_cons, List.length_append,
          List.length_cons]
        have h1 : (Converter.encFst x).length = 6 * x.length := by
          simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]; omega
        have h2 : (Converter.encFst w).length = 6 * w.length := by
          simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]; omega
        have h3 : (Converter.encSnd r).length = 3 * r.length := by
          simp only [Converter.encSnd, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]; omega
        omega
      have hsSub_bd : sSub ≤ T :=
        hsSub_le.trans (TM2Composition.eval_mono hR.time hlen_in)
      have hpre := (((((((Run.head hstep1 hXor).trans hRestM).trans hEmitR).trans hEmitW).trans
        hRestW).trans hEmitX).trans hRestX).trans hSubEmb
      have hStepOut : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .readSubOut), (M.initialState, none, false),
            mStk M (Function.update (fun _ => []) M.k₁
              [hR.outputAlphabet.symm (R (x, w, r))]) hMid⟩ =
          some ⟨some (.inr .trialLoop), (M.initialState, some (R (x, w, r)), false),
            mStk M (fun _ => [])
              (if R (x, w, r) = true then
                { hMid with yesStk := List.replicate (yes + 1) true }
              else
                { hMid with noStk := List.replicate (no + 1) true })⟩ := by
        cases hRv : R (x, w, r) <;>
          simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inl, update_mStk_inr,
            MAHost.get, MAHost.set, eOut, hMid, List.replicate_succ]
      have hdw1 : (w1.drop m).drop (k * m) = w1.drop ((k + 1) * m) := by
        rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
      have hdw2 : (w2.drop m).drop (k * m) = w2.drop ((k + 1) * m) := by
        rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
      have hpw2 : (takePad (k * m) (w2.drop m)).reverse ++ ((takePad m w2).reverse ++ h.w2Buf) =
          (takePad ((k + 1) * m) w2).reverse ++ h.w2Buf := by
        rw [Nat.succ_mul, Nat.add_comm (k * m) m, takePad_add, List.reverse_append,
          List.append_assoc]
      have hk1 : k + (kb + 1) = k + 1 + kb := by omega
      dsimp only [res, maTrialTally]
      have hr_def : xorList (takePad m w1) (takePad m w2) = r := rfl
      rw [hr_def]
      split_ifs with hRv
      · simp only [hRv, ↓reduceIte] at hpre hStepOut
        obtain ⟨sRec, hsRec, hRecRun⟩ := ih (kb + 1) (yes + 1) no (w1.drop m) (w2.drop m)
          { h with w2Buf := (takePad m w2).reverse ++ h.w2Buf } hx hxB hwS hwB hrS hmB
          (some true, false)
        have htot := hpre.trans (Run.head hStepOut hRecRun)
        refine ⟨_, ?_, by simpa only [hdw1, hdw2, hpw2, hk1] using htot⟩
        dsimp only [perTrial, T] at hsRec hsSub_bd ⊢
        rw [Nat.succ_mul]
        omega
      · have hRvF : R (x, w, r) = false := Bool.eq_false_iff.mpr hRv
        simp only [hRvF, Bool.false_eq_true, ↓reduceIte] at hpre hStepOut
        obtain ⟨sRec, hsRec, hRecRun⟩ := ih (kb + 1) yes (no + 1) (w1.drop m) (w2.drop m)
          { h with w2Buf := (takePad m w2).reverse ++ h.w2Buf } hx hxB hwS hwB hrS hmB
          (some false, false)
        have htot := hpre.trans (Run.head hStepOut hRecRun)
        refine ⟨_, ?_, by simpa only [hdw1, hdw2, hpw2, hk1] using htot⟩
        dsimp only [perTrial, T] at hsRec hsSub_bd ⊢
        rw [Nat.succ_mul]
        omega

private theorem shiftLoop_run {R : List Bool × List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (d : ℕ) (hd : 0 < d) (csP csQ : List ℕ) (hP : csP.length = d) (hQ : csQ.length = d)
    (x w : List Bool) (m b k s : ℕ) (hw_len : w.length ≤ b) (qRem : ℕ)
    (w1 w2 w2cur : List Bool)
    (hw2_pad : takePad (k * m) w2cur = takePad (k * m) w2)
    (hw2_len : w2cur.length ≤ w2.length + k * m)
    (o : Option Bool × Bool) :
    let M := hR.tm
    let eIn := hR.inputAlphabet.symm
    let eOut := hR.outputAlphabet
    let T := hR.time.eval (6 * x.length + 6 * b + 3 * m + 2)
    let perTrial := 2 * b + 3 * m + 2 * x.length + 11 + T
    let perShift := k * perTrial + 2 * k + 2 * (k * m) + 10
    let h0 : MAHost := {
      xStk := x.reverse, w1Stk := w1, w2Stk := w2cur, wStk := w.reverse,
      mStk := List.replicate m true, qStk := List.replicate qRem true,
      kStk := List.replicate k true, sStk := List.replicate s true }
    ∃ steps ≤ s * perShift + h0.cleanLen + k * m + k + 30,
      MRun M eIn eOut d hd csP csQ hP hQ steps
        ⟨some (.inr .shiftLoop), (M.initialState, o), mStk M (fun _ => []) h0⟩
        ⟨none, (M.initialState, none, false),
          mStk M (fun _ => []) { out := [maShiftEval R x w m k s w1 w2] }⟩ := by
  induction s generalizing w1 w2cur o with
  | zero =>
      intro M eIn eOut T perTrial perShift h0
      have h1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .shiftLoop), (M.initialState, o), mStk M (fun _ => []) h0⟩ =
          some ⟨some (.inr (.clean false 0)), (M.initialState, none, o.2),
            mStk M (fun _ => []) h0⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set, h0]
      have h2 := clean_all_run M eIn eOut d hd csP csQ hP hQ false h0 rfl M.initialState (none, o.2)
      exact ⟨_, by omega, Run.head h1 h2⟩
  | succ s ih =>
      intro M eIn eOut T perTrial perShift h0
      have h1 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .shiftLoop), (M.initialState, o), mStk M (fun _ => []) h0⟩ =
          some ⟨some (.inr .trialLoop), (M.initialState, some true, o.2),
            mStk M (fun _ => []) { h0 with sStk := List.replicate s true }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set, h0,
          List.replicate_succ]
      obtain ⟨sT, hsT, hTRun⟩ := trialLoop_run hR d hd csP csQ hP hQ x w m b k 0 0 0 hw_len
        w1 w2cur
        {
          xStk := x.reverse, wStk := w.reverse, qStk := List.replicate qRem true,
          sStk := List.replicate s true } rfl rfl rfl rfl rfl rfl (some true, o.2)
      dsimp only at hsT hTRun
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at hTRun
      have htally_eq : maTrialTally R x w m k w1 w2cur 0 0 = maTrialTally R x w m k w1 w2 0 0 :=
        maTrialTally_congr_takePad R x w m k w1 w2cur w2 hw2_pad 0 0
      rw [htally_eq] at hTRun
      set res := maTrialTally R x w m k w1 w2 0 0
      have hsum : res.1 + res.2 = k := by
        simpa [res] using maTrialTally_sum R x w m k w1 w2 0 0
      have hRestK := restoreK_run M eIn eOut d hd csP csQ hP hQ k 0
        {
          xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := w2cur.drop (k * m),
          w2Buf := (takePad (k * m) w2cur).reverse, wStk := w.reverse,
          mStk := List.replicate m true, qStk := List.replicate qRem true,
          sStk := List.replicate s true, yesStk := List.replicate res.1 true,
          noStk := List.replicate res.2 true } M.initialState (none, false)
      simp only [List.replicate_zero, Nat.add_zero] at hRestK
      have hRestW2 := restoreW2_run M eIn eOut d hd csP csQ hP hQ (takePad (k * m) w2cur).reverse
        {
          xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := w2cur.drop (k * m),
          wStk := w.reverse, mStk := List.replicate m true, qStk := List.replicate qRem true,
          kStk := List.replicate k true, sStk := List.replicate s true,
          yesStk := List.replicate res.1 true, noStk := List.replicate res.2 true }
        M.initialState (none, false)
      simp only [List.length_reverse, List.reverse_reverse, length_takePad] at hRestW2
      set w2next := takePad (k * m) w2cur ++ w2cur.drop (k * m)
      have hw2next_pad : takePad (k * m) w2next = takePad (k * m) w2 := by
        dsimp only [w2next]
        rw [takePad_takePad_append, hw2_pad]
      have hw2next_len : w2next.length ≤ w2.length + k * m := by
        dsimp only [w2next]
        rw [List.length_append, length_takePad, List.length_drop]
        omega
      have hw2next_cur : w2next.length ≤ w2cur.length + k * m := by
        dsimp only [w2next]
        rw [List.length_append, length_takePad, List.length_drop]
        omega
      simp only [maShiftEval]
      split_ifs with hgt
      · have hCmp := cmpMaj_gt_run M eIn eOut d hd csP csQ hP hQ res.1 res.2 hgt
          {
            xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := w2next, wStk := w.reverse,
            mStk := List.replicate m true, qStk := List.replicate qRem true,
            kStk := List.replicate k true, sStk := List.replicate s true }
          M.initialState (none, false)
        have hCln := clean_all_run M eIn eOut d hd csP csQ hP hQ true
          {
            xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := w2next, wStk := w.reverse,
            mStk := List.replicate m true, qStk := List.replicate qRem true,
            kStk := List.replicate k true, sStk := List.replicate s true,
            yesStk := List.replicate (res.1 - res.2 - 1) true } rfl M.initialState
          (some true, false)
        have hcl : ({
            xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := w2next, wStk := w.reverse,
            mStk := List.replicate m true, qStk := List.replicate qRem true,
            kStk := List.replicate k true, sStk := List.replicate s true,
            yesStk := List.replicate (res.1 - res.2 - 1) true } : MAHost).cleanLen ≤
            h0.cleanLen + k * m + k := by
          simp only [MAHost.cleanLen_eq, h0, List.length_drop, List.length_replicate,
            List.length_nil]
          omega
        refine ⟨_, ?_, (((Run.head h1 hTRun).trans hRestK).trans hRestW2).trans (hCmp.trans hCln)⟩
        dsimp only [perShift, perTrial, T] at hsT ⊢
        rw [Nat.succ_mul]
        omega
      · have hle : res.1 ≤ res.2 := by dsimp only [res]; omega
        have hCmp := cmpMaj_le_run M eIn eOut d hd csP csQ hP hQ res.1 res.2 hle
          {
            xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := w2next, wStk := w.reverse,
            mStk := List.replicate m true, qStk := List.replicate qRem true,
            kStk := List.replicate k true, sStk := List.replicate s true }
          M.initialState (none, false)
        obtain ⟨sRec, hsRec, hRecRun⟩ := ih (w1.drop (k * m)) w2next hw2next_pad hw2next_len
          (none, false)
        have hcl : ({
            xStk := x.reverse, w1Stk := w1.drop (k * m), w2Stk := w2next, wStk := w.reverse,
            mStk := List.replicate m true, qStk := List.replicate qRem true,
            kStk := List.replicate k true, sStk := List.replicate s true } : MAHost).cleanLen ≤
            h0.cleanLen + k * m := by
          simp only [MAHost.cleanLen_eq, h0, List.length_drop, List.length_replicate,
            List.length_nil]
          omega
        refine ⟨_, ?_, (((Run.head h1 hTRun).trans hRestK).trans hRestW2).trans
          (hCmp.trans hRecRun)⟩
        dsimp only [perShift, perTrial, T] at hsT hsRec ⊢
        rw [Nat.succ_mul]
        omega

/-! ### Phase 6: Full machine run, polynomial time bound, and main theorem -/

private noncomputable def maTimePoly (p q QP QQ Tsub : Polynomial ℕ) : Polynomial ℕ :=
  let sP := Polynomial.C 13 * p + Polynomial.C 1
  let kP := Polynomial.C 156 * p + Polynomial.C 13
  let tComp := Tsub.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 6 * q +
    Polynomial.C 3 * p + Polynomial.C 2)
  let perTrial := Polynomial.C 2 * q + Polynomial.C 3 * p + Polynomial.C 2 * Polynomial.X +
    Polynomial.C 11 + tComp
  let perShift := kP * perTrial + Polynomial.C 2 * kP + Polynomial.C 2 * (kP * p) + Polynomial.C 10
  Polynomial.C 12 * Polynomial.X + QP + QQ + sP * perShift +
    Polynomial.C 2 * (kP * p) + Polynomial.C 3 * kP + Polynomial.C 5 * p +
    Polynomial.C 5 * q + sP + Polynomial.C 120

private theorem maTM_full_run (p q : Polynomial ℕ)
    {R : List Bool × List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (QP QQ : Polynomial ℕ) (d : ℕ) (hd : 0 < d)
    (hdP : p.natDegree < d) (hdQ : q.natDegree < d)
    (hQP : ∀ n, hornerSteps (hornerCoeffsLen d p) 0 n ≤ QP.eval n)
    (hQQ : ∀ n, hornerSteps (hornerCoeffsLen d q) 0 n ≤ QQ.eval n)
    (x : List Bool) (ws : List (List Bool)) :
    let M := hR.tm
    let eIn := hR.inputAlphabet.symm
    let eOut := hR.outputAlphabet
    let csP := hornerCoeffsLen d p
    let csQ := hornerCoeffsLen d q
    let hP : csP.length = d := by simp [csP, hornerCoeffsLen]
    let hQ : csQ.length = d := by simp [csQ, hornerCoeffsLen]
    let N := ((BitstringEncoding.toEncoding
      (α := List Bool × List (List Bool))).encode (x, ws)).length
    ∃ steps ≤ (maTimePoly p q QP QQ hR.time).eval N,
      MRun M eIn eOut d hd csP csQ hP hQ steps
        (initList (maTM M eIn eOut d hd csP csQ hP hQ)
          ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, ws)))
        (haltList (maTM M eIn eOut d hd csP csQ hP hQ) [maVerifier p q R (x, ws)]) := by
  intro M eIn eOut csP csQ hP hQ N
  have hN_eq : N = (Converter.encFst x).length + 1 + (bitEncode ws).length := by
    change (bitEncode (x, ws)).length = _
    rw [bitEncode_pair_listBool_list, List.length_append, List.length_cons]
    omega
  have hx_le_N : x.length ≤ N := by
    have hlen_x : (Converter.encFst x).length = 6 * x.length := by
      simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
        List.map_const', List.sum_replicate, smul_eq_mul]; omega
    omega
  have htime_mono : 12 * N + 120 ≤ (maTimePoly p q QP QQ hR.time).eval N := by
    simp only [maTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    omega
  have hinit : initList (maTM M eIn eOut d hd csP csQ hP hQ)
      ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, ws)) =
      ⟨some (.inr .readX), (M.initialState, none, false),
        mStk M (fun _ => []) { inp := Converter.encFst x ++ false :: bitEncode ws }⟩ := by
    rw [initList_maTM]
    congr 1; funext j; cases j with
    | inl k => rfl
    | inr k =>
        cases k with
        | inp =>
            change bitEncode (x, ws) = Converter.encFst x ++ false :: bitEncode ws
            exact bitEncode_pair_listBool_list x ws
        | _ => simp [mStk, MAHost.get]
  have hhalt : ∀ b : Bool, haltList (maTM M eIn eOut d hd csP csQ hP hQ) [b] =
      ⟨none, (M.initialState, none, false), mStk M (fun _ => []) { out := [b] }⟩ :=
    fun b => haltList_maTM M eIn eOut d hd csP csQ hP hQ [b]
  rw [hinit]
  have h1 := readX_run M eIn eOut d hd csP csQ hP hQ x (bitEncode ws) {} M.initialState
    (none, false)
  simp only [List.append_nil] at h1
  cases ws with
  | nil =>
      have hnil : bitEncode ([] : List (List Bool)) = [] := rfl
      rw [hnil] at h1 ⊢
      have h2 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
          ⟨some (.inr .checkW1), (M.initialState, some false, false),
            mStk M (fun _ => []) { xStk := x.reverse }⟩ =
          some ⟨some (.inr (.clean false 0)), (M.initialState, none, false),
            mStk M (fun _ => []) { xStk := x.reverse }⟩ := by
        simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
      have h3 := clean_all_run M eIn eOut d hd csP csQ hP hQ false
        { xStk := x.reverse } rfl M.initialState (none, false)
      simp only [maVerifier, hhalt]
      refine ⟨_, ?_, h1.trans (Run.head h2 h3)⟩
      simp only [MAHost.cleanLen_eq, List.length_nil, List.length_reverse]
      omega
  | cons w1 ws1 =>
      rw [bitEncode_list_listBool_cons] at h1 ⊢
      have hw1_le_N : w1.length ≤ N := by
        have hlen_w1 : (Converter.encFst w1).length = 6 * w1.length := by
          simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]; omega
        have h1' : (bitEncode (w1 :: ws1)).length =
            (Converter.encFst w1).length + 1 + (bitEncode ws1).length := by
          rw [bitEncode_list_listBool_cons, List.length_append, List.length_cons]; omega
        omega
      have h2 := checkW1_run M eIn eOut d hd csP csQ hP hQ w1 (bitEncode ws1)
        { xStk := x.reverse } M.initialState (some false, false)
      simp only [List.append_nil] at h2
      cases ws1 with
      | nil =>
          have hnil : bitEncode ([] : List (List Bool)) = [] := rfl
          rw [hnil] at h1 h2 ⊢
          have h3 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
              ⟨some (.inr .checkW2), (M.initialState, some false, false),
                mStk M (fun _ => []) { xStk := x.reverse, w1Stk := w1.reverse }⟩ =
              some ⟨some (.inr (.clean false 0)), (M.initialState, none, false),
                mStk M (fun _ => []) { xStk := x.reverse, w1Stk := w1.reverse }⟩ := by
            simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
          have h4 := clean_all_run M eIn eOut d hd csP csQ hP hQ false
            { xStk := x.reverse, w1Stk := w1.reverse } rfl M.initialState (none, false)
          simp only [maVerifier, hhalt]
          refine ⟨_, ?_, (h1.trans h2).trans (Run.head h3 h4)⟩
          simp only [MAHost.cleanLen_eq, List.length_nil, List.length_reverse]
          omega
      | cons w2 ws2 =>
          rw [bitEncode_list_listBool_cons] at h1 h2 ⊢
          have hw2_le_N : w2.length ≤ N := by
            have hlen_w2 : (Converter.encFst w2).length = 6 * w2.length := by
              simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
                List.map_const', List.sum_replicate, smul_eq_mul]; omega
            have h1' : (bitEncode (w1 :: w2 :: ws2)).length =
                (Converter.encFst w1).length + 1 +
                  ((Converter.encFst w2).length + 1 + (bitEncode ws2).length) := by
              rw [bitEncode_list_listBool_cons, bitEncode_list_listBool_cons]
              simp only [List.length_append, List.length_cons]; omega
            omega
          have h3 := checkW2_run M eIn eOut d hd csP csQ hP hQ w2 (bitEncode ws2)
            { xStk := x.reverse, w1Stk := w1.reverse } M.initialState (some false, false)
          simp only [List.append_nil] at h3
          cases ws2 with
          | nil =>
              have hnil : bitEncode ([] : List (List Bool)) = [] := rfl
              rw [hnil] at h1 h2 h3 ⊢
              have h4 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
                  ⟨some (.inr .checkEnd), (M.initialState, some false, false),
                    mStk M (fun _ => [])
                      { xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse }⟩ =
                  some ⟨some (.inr (.hPMulPop ⟨0, hd⟩)), (M.initialState, none, false),
                    mStk M (fun _ => [])
                      { xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse }⟩ := by
                simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
              have hHP := hornerP_run M eIn eOut d hd csP csQ hP hQ x.reverse
                { w1Stk := w1.reverse, w2Stk := w2.reverse } M.initialState (none, false)
              rw [List.length_reverse, hornerEval_coeffsLen hdP] at hHP
              set m := p.eval x.length
              have hHQ := hornerQ_run M eIn eOut d hd csP csQ hP hQ x.reverse
                { w1Stk := w1.reverse, w2Stk := w2.reverse, mStk := List.replicate m true }
                M.initialState (none, false)
              rw [List.length_reverse, hornerEval_coeffsLen hdQ] at hHQ
              set b := q.eval x.length
              have hmN : m ≤ p.eval N := TM2Composition.eval_mono p hx_le_N
              have hbN : b ≤ q.eval N := TM2Composition.eval_mono q hx_le_N
              have hQPN : hornerSteps csP 0 x.length ≤ QP.eval N :=
                (hQP x.length).trans (TM2Composition.eval_mono QP hx_le_N)
              have hQQN : hornerSteps csQ 0 x.length ≤ QQ.eval N :=
                (hQQ x.length).trans (TM2Composition.eval_mono QQ hx_le_N)
              have hprefix := ((h1.trans h2).trans h3).trans (Run.head h4 (hHP.trans hHQ))
              simp only [maVerifier, hhalt]
              set rw := readDelim w1.reverse with hrw
              change ∃ steps ≤ (maTimePoly p q QP QQ hR.time).eval N,
                MRun M eIn eOut d hd csP csQ hP hQ steps _
                  ⟨none, (M.initialState, none, false),
                    mStk M (fun _ => [])
                      { out := [if b < rw.1.length then false
                        else maShiftEval R x rw.1 m (156 * m + 13) (13 * m + 1)
                          rw.2 w2.reverse] }⟩
              by_cases hlen : b < rw.1.length
              · simp only [hlen, ↓reduceIte]
                obtain ⟨sFail, hsFail, hFail⟩ := readW_fail_run M eIn eOut d hd csP csQ hP hQ
                  w1.reverse b
                  {
                    xStk := x.reverse, w2Stk := w2.reverse,
                    mStk := List.replicate m true } rfl M.initialState (none, false)
                  (by rw [← hrw]; exact hlen)
                refine ⟨_, ?_, hprefix.trans hFail⟩
                simp only [MAHost.cleanLen_eq, List.length_nil, List.length_reverse,
                  List.length_replicate] at hsFail
                simp only [maTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_X, Polynomial.eval_comp]
                omega
              · simp only [hlen, ↓reduceIte]
                obtain ⟨sRead, hsRead, o1, hRead⟩ := readW_ok_run M eIn eOut d hd csP csQ hP hQ
                  w1.reverse b
                  {
                    xStk := x.reverse, w2Stk := w2.reverse,
                    mStk := List.replicate m true } M.initialState (none, false)
                  (by rw [← hrw]; omega)
                simp only [← hrw, List.append_nil] at hRead hsRead
                have hBKS := buildKS_run M eIn eOut d hd csP csQ hP hQ m 0 0 0
                  {
                    xStk := x.reverse, w1Stk := rw.2, w2Stk := w2.reverse,
                    wStk := rw.1.reverse,
                    qStk := List.replicate (b - rw.1.length) true } M.initialState o1
                simp only [List.replicate_zero, Nat.add_zero] at hBKS
                have hRM := restoreMInit_run M eIn eOut d hd csP csQ hP hQ m 0
                  {
                    xStk := x.reverse, w1Stk := rw.2, w2Stk := w2.reverse,
                    wStk := rw.1.reverse, qStk := List.replicate (b - rw.1.length) true,
                    kStk := List.replicate (156 * m + 13) true,
                    sStk := List.replicate (13 * m + 1) true } M.initialState (none, o1.2)
                simp only [List.replicate_zero, Nat.add_zero] at hRM
                obtain ⟨sLoop, hsLoop, hLoop⟩ := shiftLoop_run hR d hd csP csQ hP hQ x rw.1 m b
                  (156 * m + 13) (13 * m + 1) (by omega) (b - rw.1.length) rw.2 w2.reverse
                  w2.reverse rfl (by omega) (none, o1.2)
                have htot := (((hprefix.trans hRead).trans hBKS).trans hRM).trans hLoop
                refine ⟨_, ?_, htot⟩
                have hsN : 13 * m + 1 ≤ 13 * p.eval N + 1 := by omega
                have hkN : 156 * m + 13 ≤ 156 * p.eval N + 13 := by omega
                have hkmN : (156 * m + 13) * m ≤ (156 * p.eval N + 13) * p.eval N :=
                  Nat.mul_le_mul hkN hmN
                have hTN : hR.time.eval (6 * x.length + 6 * b + 3 * m + 2) ≤
                    hR.time.eval (6 * N + 6 * q.eval N + 3 * p.eval N + 2) :=
                  TM2Composition.eval_mono hR.time (by omega)
                have hperN :
                    (156 * m + 13) * (2 * b + 3 * m + 2 * x.length + 11 +
                      hR.time.eval (6 * x.length + 6 * b + 3 * m + 2)) +
                      2 * (156 * m + 13) + 2 * ((156 * m + 13) * m) + 10 ≤
                    (156 * p.eval N + 13) * (2 * q.eval N + 3 * p.eval N + 2 * N + 11 +
                      hR.time.eval (6 * N + 6 * q.eval N + 3 * p.eval N + 2)) +
                      2 * (156 * p.eval N + 13) + 2 * ((156 * p.eval N + 13) * p.eval N) + 10 := by
                  have hinner : 2 * b + 3 * m + 2 * x.length + 11 +
                      hR.time.eval (6 * x.length + 6 * b + 3 * m + 2) ≤
                      2 * q.eval N + 3 * p.eval N + 2 * N + 11 +
                      hR.time.eval (6 * N + 6 * q.eval N + 3 * p.eval N + 2) := by omega
                  have hprod := Nat.mul_le_mul hkN hinner
                  omega
                have hsperN :
                    (13 * m + 1) * ((156 * m + 13) * (2 * b + 3 * m + 2 * x.length + 11 +
                      hR.time.eval (6 * x.length + 6 * b + 3 * m + 2)) +
                      2 * (156 * m + 13) + 2 * ((156 * m + 13) * m) + 10) ≤
                    (13 * p.eval N + 1) * ((156 * p.eval N + 13) *
                      (2 * q.eval N + 3 * p.eval N + 2 * N + 11 +
                      hR.time.eval (6 * N + 6 * q.eval N + 3 * p.eval N + 2)) +
                      2 * (156 * p.eval N + 13) +
                      2 * ((156 * p.eval N + 13) * p.eval N) + 10) :=
                  Nat.mul_le_mul hsN hperN
                have hrw2_len : rw.2.length ≤ w1.length := by
                  have := length_readDelim_snd_le w1.reverse
                  simpa [← hrw] using this
                simp only [MAHost.cleanLen_eq, List.length_nil, List.length_reverse,
                  List.length_replicate] at hsLoop
                simp only [maTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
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
                    simp only [List.length_append, List.length_cons]; omega
                  omega
                rw [hrest3, List.length_cons] at hlen_ws
                omega
              have h4 : TM2.step (maProg M eIn eOut d hd csP csQ hP hQ)
                  ⟨some (.inr .checkEnd), (M.initialState, some false, false),
                    mStk M (fun _ => [])
                      {
                        inp := b3 :: rest3, xStk := x.reverse, w1Stk := w1.reverse,
                        w2Stk := w2.reverse }⟩ =
                  some ⟨some (.inr (.clean false 0)), (M.initialState, some b3, false),
                    mStk M (fun _ => [])
                      {
                        inp := rest3, xStk := x.reverse, w1Stk := w1.reverse,
                        w2Stk := w2.reverse }⟩ := by
                simp [TM2.step, maProg, TM2.stepAux, mStk, update_mStk_inr, MAHost.get, MAHost.set]
              have h5 := clean_all_run M eIn eOut d hd csP csQ hP hQ false
                { inp := rest3, xStk := x.reverse, w1Stk := w1.reverse, w2Stk := w2.reverse }
                rfl M.initialState (some b3, false)
              rw [hrest3] at h1 h2 h3 ⊢
              simp only [maVerifier, hhalt]
              refine ⟨_, ?_, ((h1.trans h2).trans h3).trans (Run.head h4 h5)⟩
              simp only [MAHost.cleanLen_eq, List.length_nil, List.length_reverse]
              omega

private theorem isPolyTime_maVerifier (p q : Polynomial ℕ)
    {R : List Bool × List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (maVerifier p q R) := by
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
    tm := maTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
      (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := maTimePoly p q QP QQ hRc.time
    outputsFun := fun inp => by
      have hex := maTM_full_run p q hRc QP QQ d hd hdP hdQ hQP' hQQ' inp.1 inp.2
      refine ⟨⟨hex.choose, ?_⟩, hex.choose_spec.1⟩
      have hrun := hex.choose_spec.2
      have hmi : (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
          inp).map (Equiv.refl Bool).symm : List Bool) =
          (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
            (inp.1, inp.2) := by
        simp
      have hmo : (([maVerifier p q R inp].map (Equiv.refl Bool).symm) : List Bool) =
          [maVerifier p q R (inp.1, inp.2)] := rfl
      change MRun hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
        (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ hex.choose
        (initList (maTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
          (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ)
          ((((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode inp).map
            (Equiv.refl Bool).symm) : List Bool))
        (haltList (maTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet d hd
          (hornerCoeffsLen d p) (hornerCoeffsLen d q) hP hQ)
          (([maVerifier p q R inp].map (Equiv.refl Bool).symm) : List Bool))
      rw [hmi, hmo]
      exact hrun
  }⟩

end MATM

/-! ### Main theorem: `MA ⊆ Σ₂^p ⊆ PH` -/

private theorem ma_subset_sigma2 : MA ⊆ SigmaK 2 := by
  classical
  rintro L ⟨p, q, R, hR, hLR⟩
  let sP : Polynomial ℕ := Polynomial.C 13 * p + Polynomial.C 1
  let kP : Polynomial ℕ := Polynomial.C 156 * p + Polynomial.C 13
  let B : Polynomial ℕ := (Polynomial.C 2 * q + Polynomial.C 1) + sP * (kP * p) + kP * p
  refine ⟨B, maVerifier p q R, isPolyTime_maVerifier p q hR, fun x => ?_⟩
  simp only [AltQuant]
  set m := p.eval x.length
  set b := q.eval x.length
  let s := 13 * m + 1
  let k := 156 * m + 13
  have hB_eval : B.eval x.length = (2 * b + 1) + s * (k * m) + k * m := by
    simp [B, sP, kP, m, b, s, k]
  constructor
  · intro hLx
    obtain ⟨w, hw_len, hw_card⟩ := (hLR x).1 hLx
    let P : (Fin m → Bool) → Bool := fun r => R (x, w, List.ofFn r)
    have hP_card : (Finset.univ.filter fun r : Fin m → Bool => P r = true).card =
        Set.ncard {r : Fin m → Bool | R (x, w, List.ofFn r) = true} := by
      rw [← card_filter_eq_ncard]
    rw [← hP_card] at hw_card
    obtain ⟨sh, hsh⟩ := lautemann_yes P hw_card
    let W1 : List Bool := delimBits w ++ flatShifts sh
    refine ⟨W1.reverse, ?_, fun w2 _ => ?_⟩
    · rw [List.length_reverse, hB_eval]
      dsimp only [W1]
      rw [List.length_append, length_delimBits, length_flatShifts]
      dsimp only [s, k]
      omega
    · simp only [maVerifier, List.reverse_reverse]
      have hrd : readDelim W1 = (w, flatShifts sh) := readDelim_delimBits_append w (flatShifts sh)
      change (let (w', shifts) := readDelim W1
        if b < w'.length then false
        else maShiftEval R x w' m k s shifts w2.reverse) = true
      rw [hrd]
      simp only [show ¬ (b < w.length) by omega, ↓reduceIte]
      rw [maShiftEval_eq_exists_unflat, unflatShifts_flatShifts]
      exact hsh (unflatBlock k m w2.reverse)
  · rintro ⟨w1, _, hall⟩
    by_contra hLx
    have hLf : L x = false := Bool.eq_false_iff.mpr hLx
    let rw := readDelim w1.reverse
    have hw_len : rw.1.length ≤ b := by
      have h0 := hall [] (by simp)
      simp only [maVerifier] at h0
      change (let (w', shifts) := rw
        if b < w'.length then false
        else maShiftEval R x w' m k s shifts [].reverse) = true at h0
      dsimp only at h0
      by_contra hgt
      have hlt : b < rw.1.length := by omega
      simp [hlt] at h0
    have hno := (hLR x).2 hLf rw.1 hw_len
    let P : (Fin m → Bool) → Bool := fun r => R (x, rw.1, List.ofFn r)
    have hP_card : (Finset.univ.filter fun r : Fin m → Bool => P r = true).card =
        Set.ncard {r : Fin m → Bool | R (x, rw.1, List.ofFn r) = true} := by
      rw [← card_filter_eq_ncard]
    rw [← hP_card] at hno
    obtain ⟨u, hu⟩ := lautemann_no P hno (unflatShifts s k m rw.2)
    let w2 := (flatBlock u).reverse
    have hw2_len : w2.length ≤ B.eval x.length := by
      rw [hB_eval]
      dsimp only [w2]
      rw [List.length_reverse, length_flatBlock]
      dsimp only [s, k]
      omega
    have hok := hall w2 hw2_len
    simp only [maVerifier] at hok
    change (let (w', shifts) := rw
      if b < w'.length then false
      else maShiftEval R x w' m k s shifts w2.reverse) = true at hok
    dsimp only at hok
    simp only [show ¬ (b < rw.1.length) by omega, ↓reduceIte] at hok
    rw [maShiftEval_eq_exists_unflat] at hok
    have hrev : w2.reverse = flatBlock u := List.reverse_reverse _
    rw [hrev, unflatBlock_flatBlock] at hok
    obtain ⟨i, hi⟩ := hok
    exact hu i hi

/-- **MA is contained in PH.** Every decision problem in the class $\mathsf{MA}$ is in the
polynomial hierarchy $\mathsf{PH}$.

Source: L. Babai, "Trading group theory for randomness",
Proceedings of the Seventeenth Annual ACM Symposium on Theory of Computing
(STOC 1985), 421-429 (MA ⊆ AM, AM ⊆ Π₂); L. J. Stockmeyer, "The polynomial-time
hierarchy", Theoretical Computer Science 3 (1977), 1-22 (PH); S. Arora and
B. Barak, Computational Complexity: A Modern Approach, 2009, Theorem 5.4
(PH ⊆ PSPACE) and Chapter 8. -/
public theorem ma_subset_ph :
    MA ⊆ PH :=
  fun _ hL => Set.mem_iUnion.mpr ⟨2, ma_subset_sigma2 hL⟩

end MetaMathlibExt.Complexity.KeyTheorems.MASubsetPH
