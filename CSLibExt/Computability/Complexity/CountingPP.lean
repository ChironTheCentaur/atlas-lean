/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingArith

/-!
# The enumerate-and-count machine

The gadgets of `CountingMachine`, `CountingHorner`, `CountingRound` and `CountingInit`, placed on
one set of tapes:

* tapes `0, …, 3 + N`: the tapes of the round machine (`CNT`, `ANS`, `SIDE`, `ORG` and the `N`
  symbol tapes);
* tape `4 + N`: the tally `ACC`; tape `5 + N`: the loop flag `FLAG`;
* tapes `6 + N, …, 6 + N + L`: the Horner chain, whose last tape `U` ends up with `m` symbols.

The machine computes `m = p(n)` in unary, sets up the counters, runs `2 ^ m` rounds (round `k`
runs the verifier on the `k`-th word of length `m`, adds its answer to the tally and increments
the counter, clearing `FLAG` on overflow), and emits the last bit of the tally.
-/

@[expose] public section

namespace Cslib.Complexity.Counting

open _root_.Turing
open Cslib.Turing (BiTape SingleTapeTM)
open Cslib.Complexity.OneHot

noncomputable section

/-! ### Tape layout -/

section Layout

variable (NS L : ℕ)

/-- The number of tapes. -/
abbrev KT : ℕ := 4 + NS + (3 + L)

/-- The counter tape. -/
def tC : Fin (KT NS L) := ⟨0, by unfold KT; omega⟩
/-- The answer tape. -/
def tAns : Fin (KT NS L) := ⟨1, by unfold KT; omega⟩
/-- The origin tape. -/
def tOrg : Fin (KT NS L) := ⟨3, by unfold KT; omega⟩
/-- The tally tape. -/
def tAcc : Fin (KT NS L) := ⟨4 + NS, by unfold KT; omega⟩
/-- The loop flag. -/
def tFlag : Fin (KT NS L) := ⟨5 + NS, by unfold KT; omega⟩
/-- The tape where the Horner chain leaves `m` symbols. -/
def tU : Fin (KT NS L) := ⟨6 + NS + L, by unfold KT; omega⟩

/-- An embedding of tapes from a function injective on indices. -/
def mkEmb {k K : ℕ} (f : Fin k → Fin K) (h : ∀ i j, (f i).val = (f j).val → i = j) :
    Fin k ↪ Fin K :=
  ⟨f, fun i j hij => h i j (congrArg Fin.val hij)⟩

@[simp] theorem mkEmb_apply {k K : ℕ} (f : Fin k → Fin K) (h) (i : Fin k) : mkEmb f h i = f i :=
  rfl

/-- The tapes of the round machine. -/
def eR : Fin (4 + NS) ↪ Fin (KT NS L) := Fin.castLEEmb (by unfold KT; omega)

/-- The tapes `U, CNT, ACC, FLAG, ORG` of the initialisation. -/
def eI : Fin 5 ↪ Fin (KT NS L) :=
  mkEmb ![tU NS L, tC NS L, tAcc NS L, tFlag NS L, tOrg NS L] (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [tU, tC, tAcc, tFlag, tOrg] <;> omega)

/-- The tapes `ACC, ANS` of the guarded increment. -/
def eG : Fin 2 ↪ Fin (KT NS L) :=
  mkEmb ![tAcc NS L, tAns NS L] (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [tAcc, tAns] <;> omega)

/-- The tapes `CNT, FLAG` of the counter increment. -/
def eN : Fin 2 ↪ Fin (KT NS L) :=
  mkEmb ![tC NS L, tFlag NS L] (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [tC, tFlag] <;> omega)

/-- The tally tape, for the verdict. -/
def eV : Fin 1 ↪ Fin (KT NS L) :=
  mkEmb ![tAcc NS L] (by intro i j; fin_cases i <;> fin_cases j <;> simp)

/-- The words on the tapes between the gadgets: `r` on `CNT`, `ans` on `ANS`, `[true]` on `ORG`,
`acc` on `ACC`, `flag` on `FLAG`, the words `vs` on the Horner tapes, and nothing elsewhere. -/
def W (r ans acc flag : List Bool) (vs : Fin (KT NS L) → List Bool) : Fin (KT NS L) → List Bool :=
  fun l => if l.val = 0 then r else if l.val = 1 then ans else if l.val = 3 then [true]
    else if l.val = 4 + NS then acc else if l.val = 5 + NS then flag
    else if 6 + NS ≤ l.val then vs l else []

theorem placeWords_ext {k K : ℕ} {Symbol : Type*} (e : Fin k ↪ Fin K) (v : Fin k → List Symbol)
    (ws ws' : Fin K → List Symbol) (h1 : ∀ j, ws' (e j) = v j)
    (h2 : ∀ l : Fin K, (∀ j, e j ≠ l) → ws' l = ws l) : placeWords e v ws = ws' := by
  funext l
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    rw [placeWords_apply_emb, h1]
  · rw [placeWords_of_notMem _ _ _ hl, h2 l fun j hj => hl ⟨j, hj⟩]

variable {NS L}

theorem W_eG (r ans acc flag : List Bool) (vs : Fin (KT NS L) → List Bool) :
    W NS L r ans acc flag vs ∘ eG NS L = ![acc, ans] := by
  funext j; fin_cases j <;> simp [W, eG, tAcc, tAns] <;> (try split_ifs) <;> first | rfl | omega

theorem W_eN (r ans acc flag : List Bool) (vs : Fin (KT NS L) → List Bool) :
    W NS L r ans acc flag vs ∘ eN NS L = ![r, flag] := by
  funext j; fin_cases j <;> simp [W, eN, tC, tFlag] <;> (try split_ifs) <;> first | rfl | omega

theorem W_eV (r ans acc flag : List Bool) (vs : Fin (KT NS L) → List Bool) :
    W NS L r ans acc flag vs ∘ eV NS L = ![acc] := by
  funext j; fin_cases j; simp [W, eV, tAcc] <;> (try split_ifs) <;> first | rfl | omega

theorem placeWords_eG (r ans acc flag a b : List Bool) (vs : Fin (KT NS L) → List Bool) :
    placeWords (eG NS L) ![a, b] (W NS L r ans acc flag vs) = W NS L r b a flag vs := by
  refine placeWords_ext _ _ _ _ (fun j => ?_) (fun l hl => ?_)
  · fin_cases j <;> simp [W, eG, tAcc, tAns] <;> (try split_ifs) <;> first | rfl | omega
  · have h0 := hl 0; have h1 := hl 1
    simp only [eG, mkEmb_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      tAcc, tAns, ne_eq, Fin.ext_iff] at h0 h1
    simp only [W]
    split_ifs <;> first | rfl | omega

theorem placeWords_eN (r ans acc flag a b : List Bool) (vs : Fin (KT NS L) → List Bool) :
    placeWords (eN NS L) ![a, b] (W NS L r ans acc flag vs) = W NS L a ans acc b vs := by
  refine placeWords_ext _ _ _ _ (fun j => ?_) (fun l hl => ?_)
  · fin_cases j <;> simp [W, eN, tC, tFlag] <;> (try split_ifs) <;> first | rfl | omega
  · have h0 := hl 0; have h1 := hl 1
    simp only [eN, mkEmb_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      tC, tFlag, ne_eq, Fin.ext_iff] at h0 h1
    simp only [W]
    split_ifs <;> first | rfl | omega

theorem placeWords_eV (r ans acc flag a : List Bool) (vs : Fin (KT NS L) → List Bool) :
    placeWords (eV NS L) ![a] (W NS L r ans acc flag vs) = W NS L r ans a flag vs := by
  refine placeWords_ext _ _ _ _ (fun j => ?_) (fun l hl => ?_)
  · fin_cases j; simp [W, eV, tAcc] <;> (try split_ifs) <;> first | rfl | omega
  · have h0 := hl 0
    simp only [eV, mkEmb_apply, Matrix.cons_val_zero, tAcc, ne_eq, Fin.ext_iff] at h0
    simp only [W]
    split_ifs <;> first | rfl | omega

/-- After the Horner chain: only the Horner tapes hold words. -/
theorem placeWords_eI (vs : Fin (KT NS L) → List Bool) (hvs : ∀ l : Fin (KT NS L),
    l.val < 6 + NS → vs l = []) (C A : List Bool) :
    placeWords (eI NS L) ![vs (tU NS L), C, A, [true], [true]] vs = W NS L C [] A [true] vs := by
  refine placeWords_ext _ _ _ _ (fun j => ?_) (fun l hl => ?_)
  · fin_cases j <;> simp [W, eI, tU, tC, tAcc, tFlag, tOrg] <;> (try split_ifs) <;> first | rfl | omega
  · have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3; have h4 := hl 4
    simp only [eI, mkEmb_apply, tU, tC, tAcc, tFlag, tOrg, ne_eq, Fin.ext_iff] at h0 h1 h2 h3 h4
    simp at h0 h1 h2 h3 h4
    simp only [W]
    split_ifs <;> first | omega | exact (hvs l (by omega)).symm | rfl

end Layout

/-! ### The round on the common tapes -/

section Body

variable {Symbol : Type} [Fintype Symbol] [Inhabited Symbol] (tm : SingleTapeTM Symbol)
  (ι : Bool → Symbol) (L : ℕ)

omit [Inhabited Symbol] in
theorem W_eR (r ans acc flag : List Bool) (vs : Fin (KT (ntapes Symbol) L) → List Bool) :
    W (ntapes Symbol) L r ans acc flag vs ∘ eR (ntapes Symbol) L = rWords (Symbol := Symbol) r ans := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · fin_cases i <;> simp [W, eR, rWords] <;> (try split_ifs) <;> first | rfl | omega
  · have hj := j.isLt
    simp only [Function.comp_apply, rWords, Fin.append_right]
    simp only [W, eR, Fin.castLEEmb_apply, Fin.val_castLE, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega

omit [Inhabited Symbol] in
theorem placeWords_eR (r ans acc flag b : List Bool) (vs : Fin (KT (ntapes Symbol) L) → List Bool) :
    placeWords (eR (ntapes Symbol) L) (rWords (Symbol := Symbol) r b)
      (W (ntapes Symbol) L r ans acc flag vs) = W (ntapes Symbol) L r b acc flag vs := by
  refine placeWords_ext _ _ _ _ (fun j => ?_) (fun l hl => ?_)
  · rw [← W_eR (Symbol := Symbol) L r b acc flag vs]; rfl
  · have hl' : 4 + ntapes Symbol ≤ l.val := by
      by_contra h
      exact hl ⟨l.val, by omega⟩ (Fin.ext rfl)
    simp only [W]
    split_ifs <;> first | rfl | omega

/-- One round on the common tapes: the round machine, the guarded increment of the tally and the
increment of the counter. -/
def bodyTM := ((roundTM tm ι).extendTapes (eR (ntapes Symbol) L)).seq
  (((incrTM true).extendTapes (eG (ntapes Symbol) L)).seq
    ((incrTM false).extendTapes (eN (ntapes Symbol) L)))

/-- The time of one round. -/
def bodyTime (q : Polynomial ℕ) (n m : ℕ) : ℕ :=
  roundTime q n m + ((2 * (m + 1) + 3) + (2 * m + 2))

/-- The space of one round. -/
def bodySpace (NS : ℕ) (q : Polynomial ℕ) (n m : ℕ) : ℕ :=
  ((4 + NS) * (2 * roundTime q n m + 1) + (KT NS L - (4 + NS))) +
    ((2 * (2 * (2 * (m + 1) + 3) + 1) + (KT NS L - 2)) +
      (2 * (2 * (2 * m + 2) + 1) + (KT NS L - 2)))

variable {tm ι L}

/-- **One round.** On an input of length `n`, with `r` (of length `m`) on `CNT` and `acc` (of
length `m + 1`) on `ACC`, one round adds `R (x, r)` to the tally and increments the counter,
clearing `FLAG` on overflow. -/
theorem transformsTapes_body (hι : Function.Injective ι) (R : List Bool × List Bool → Bool)
    (q : Polynomial ℕ)
    (hdec : ∀ p, tm.OutputsWithinTime ((MetaMathlibExt.BitstringEncoding.bitEncode p).map ι)
      [ι (R p)] (q.eval (MetaMathlibExt.BitstringEncoding.bitEncode p).length))
    (n m : ℕ) (r acc : List Bool) (vs : Fin (KT (ntapes Symbol) L) → List Bool)
    (hr : r.length = m) (hacc : acc.length = m + 1) :
    MultiTapeTM.TransformsTapes (bodyTM tm ι L)
      (fun input ws => input.length = n ∧ ws = W (ntapes Symbol) L r [] acc [true] vs)
      (fun input _ ws' e => ws' = W (ntapes Symbol) L (incr r) []
          (if R (input, r) then incr acc else acc) (if (incrList r).2 then [] else [true]) vs ∧
        e = [])
      (bodyTime q n m) (bodySpace L (ntapes Symbol) q n m) := by
  have h0 := (transformsTapes_extendTapes (eR (ntapes Symbol) L)
    (transformsTapes_round (tm := tm) hι R q hdec n m)).imp
    (P' := fun input ws => input.length = n ∧ ws = W (ntapes Symbol) L r [] acc [true] vs)
    (Q' := fun input _ ws' e => ws' = W (ntapes Symbol) L r [R (input, r)] acc [true] vs ∧ e = [])
    (fun input ws ⟨hn, hws⟩ => ⟨hn, r, hr, by rw [hws, W_eR]⟩)
    (fun input ws ws' e ⟨_, hws⟩ ⟨v, ⟨r', h1, h2, h3⟩, h4⟩ => by
      rw [hws, W_eR] at h1
      have : r = r' := by simpa [rWords_iC] using congrFun h1 iC
      subst this
      exact ⟨by rw [h4, h2, hws, placeWords_eR], h3⟩) le_rfl le_rfl
  have h1 := (transformsTapes_extendTapes (eG (ntapes Symbol) L)
    (transformsTapes_incrGuarded acc)).imp
    (P' := fun input ws => ws = W (ntapes Symbol) L r [R (input, r)] acc [true] vs)
    (Q' := fun input _ ws' e => ws' = W (ntapes Symbol) L r []
      (if R (input, r) then incr acc else acc) [true] vs ∧ e = [])
    (fun input ws hws => by rw [hws, W_eG]; simp)
    (fun input ws ws' e hws ⟨v, ⟨h1, h2⟩, h3⟩ => by
      rw [hws, W_eG] at h1
      refine ⟨?_, h2⟩
      rw [h3, h1, hws, placeWords_eG]
      cases R (input, r) <;> simp [incr]) le_rfl le_rfl
  have h2 := (transformsTapes_extendTapes (eN (ntapes Symbol) L)
    (transformsTapes_incr r)).imp
    (P' := fun input ws => ws = W (ntapes Symbol) L r []
      (if R (input, r) then incr acc else acc) [true] vs)
    (Q' := fun input _ ws' e => ws' = W (ntapes Symbol) L (incr r) []
      (if R (input, r) then incr acc else acc) (if (incrList r).2 then [] else [true]) vs ∧ e = [])
    (fun input ws hws => by rw [hws, W_eN]; simp)
    (fun input ws ws' e hws ⟨v, ⟨h1, h2⟩, h3⟩ => by
      rw [hws, W_eN] at h1
      refine ⟨?_, h2⟩
      rw [h3, h1, hws, placeWords_eN]
      simp [incr]) le_rfl le_rfl
  have h12 := MultiTapeTM.transformsTapes_seq h1 h2 (fun _ _ _ _ _ hQ => hQ.1)
  have h := MultiTapeTM.transformsTapes_seq h0 h12 (fun _ _ _ _ _ hQ => hQ.1)
  refine h.imp (fun _ _ hP => hP) ?_ (by rw [hr, hacc]; unfold bodyTime; omega)
    (by rw [hr, hacc]; unfold bodySpace; omega)
  rintro input ws ws'' e - ⟨ws', e₀, e₁, ⟨-, rfl⟩, ⟨w2, e₂, e₃, ⟨-, rfl⟩, ⟨h, rfl⟩, rfl⟩, rfl⟩
  exact ⟨h, rfl⟩

end Body

/-! ### The loop -/

section Loop

/-- The number of accepted words among the first `k` counter values. -/
def tally (R : List Bool × List Bool → Bool) (x : List Bool) (m k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => R (x, cnt m j) = true)).card

theorem tally_succ (R : List Bool × List Bool → Bool) (x : List Bool) (m k : ℕ) :
    tally R x m (k + 1) = tally R x m k + if R (x, cnt m k) then 1 else 0 := by
  unfold tally
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem tally_le (R : List Bool × List Bool → Bool) (x : List Bool) (m k : ℕ) :
    tally R x m k ≤ k :=
  (Finset.card_filter_le _ _).trans (Finset.card_range k).le

theorem iterate_incr_tally_succ (R : List Bool × List Bool → Bool) (x : List Bool) (m k : ℕ) :
    incr^[tally R x m (k + 1)] (accInit m) =
      if R (x, cnt m k) then incr (incr^[tally R x m k] (accInit m))
      else incr^[tally R x m k] (accInit m) := by
  rw [tally_succ]
  split_ifs
  · rw [Function.iterate_succ_apply']
  · rfl

variable {Symbol : Type} [Fintype Symbol] [Inhabited Symbol] {tm : SingleTapeTM Symbol}
  {ι : Bool → Symbol} {L : ℕ}

/-- The loop invariant after `k` rounds. -/
def loopInv (R : List Bool × List Bool → Bool) (NS L n m k : ℕ) (input : List Bool)
    (ws : Fin (KT NS L) → List Bool) (emitted : List Bool) : Prop :=
  emitted = [] ∧ input.length = n ∧ ∃ vs, ws = W NS L (cnt m k) []
    (incr^[tally R input m k] (accInit m)) [true] vs

/-- What the loop leaves. -/
def loopPost (R : List Bool × List Bool → Bool) (NS L m : ℕ) (input : List Bool)
    (ws : Fin (KT NS L) → List Bool) (emitted : List Bool) : Prop :=
  emitted = [] ∧ ∃ vs, ws = W NS L (cnt m (2 ^ m)) []
    (incr^[tally R input m (2 ^ m)] (accInit m)) [] vs

/-- **The loop.** From the counters set up, `2 ^ m` rounds leave on `ACC` the tally of all words
of length `m`. -/
theorem transformsTapes_loop (hι : Function.Injective ι) (R : List Bool × List Bool → Bool)
    (q : Polynomial ℕ)
    (hdec : ∀ p, tm.OutputsWithinTime ((MetaMathlibExt.BitstringEncoding.bitEncode p).map ι)
      [ι (R p)] (q.eval (MetaMathlibExt.BitstringEncoding.bitEncode p).length))
    (n m : ℕ) :
    MultiTapeTM.TransformsTapes (MultiTapeTM.repeatUntilBlank (tFlag (ntapes Symbol) L) (bodyTM tm ι L))
      (fun input ws => loopInv R (ntapes Symbol) L n m 0 input ws [])
      (fun input _ ws' emitted => loopPost R (ntapes Symbol) L m input ws' emitted)
      ((2 ^ m - 1 + 1) * (bodyTime q n m + 1))
      (2 * KT (ntapes Symbol) L * bodySpace L (ntapes Symbol) q n m + KT (ntapes Symbol) L) := by
  have hbody (k : ℕ) (hk : k < 2 ^ m) (emitted : List Bool) : MultiTapeTM.TransformsTapes
      (bodyTM tm ι L) (fun input ws => loopInv R (ntapes Symbol) L n m k input ws emitted)
      (fun input _ ws' e => emitted ++ e = [] ∧ ∃ vs, ws' = W (ntapes Symbol) L (cnt m (k + 1)) []
        (incr^[tally R input m (k + 1)] (accInit m))
        (if k + 1 = 2 ^ m then [] else [true]) vs)
      (bodyTime q n m) (bodySpace L (ntapes Symbol) q n m) := by
    rintro input ws out ⟨rfl, hn, vs, hws⟩
    have hacc := (getLast_acc m (tally R input m k)
      ((tally_le R input m k).trans hk.le)).1
    obtain ⟨ws', e, ⟨hws', he⟩, hp⟩ := transformsTapes_body (L := L) hι R q hdec n m (cnt m k)
      _ vs (length_cnt m k) hacc input ws out ⟨hn, hws⟩
    refine ⟨ws', e, ⟨by simp [he], vs, ?_⟩, hp⟩
    have hf : (if (incrList (cnt m k)).2 then ([] : List Bool) else [true]) =
        if k + 1 = 2 ^ m then [] else [true] := by
      have := overflow_cnt m k hk
      by_cases h : k + 1 = 2 ^ m
      · rw [ite_eq_left (this.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
    rw [hws', cnt_succ, iterate_incr_tally_succ, hf]
  refine MultiTapeTM.transformsTapes_repeatUntilBlank (tFlag (ntapes Symbol) L)
    (P := fun k input ws emitted => loopInv R (ntapes Symbol) L n m k input ws emitted)
    (R := fun input ws' emitted => loopPost R (ntapes Symbol) L m input ws' emitted)
    (rounds := 2 ^ m - 1) (fun k hk emitted => ?_) (fun emitted => ?_)
  · have h1 := Nat.one_le_two_pow (n := m)
    refine (hbody k (by omega) emitted).imp (fun _ _ h => h) ?_ le_rfl le_rfl
    rintro input ws ws' e ⟨rfl, hn, -⟩ ⟨he, vs, rfl⟩
    refine ⟨⟨he, hn, vs, by rw [ite_eq_right (by omega)]⟩, ?_⟩
    rw [ite_eq_right (by omega)]
    simp [W, tFlag]; omega
  · have h1 := Nat.one_le_two_pow (n := m)
    refine (hbody (2 ^ m - 1) (by omega) emitted).imp (fun _ _ h => h) ?_ le_rfl le_rfl
    rintro input ws ws' e ⟨rfl, hn, -⟩ ⟨he, vs, rfl⟩
    rw [Nat.sub_add_cancel h1, ite_eq_left rfl]
    exact ⟨⟨he, vs, rfl⟩, by simp [W, tFlag]; omega⟩

end Loop

/-! ### The whole machine -/

section Whole

variable {Symbol : Type} [Fintype Symbol] [Inhabited Symbol] (tm : SingleTapeTM Symbol)
  (ι : Bool → Symbol) (cs : List ℕ)

theorem horner_lt : 6 + ntapes Symbol + cs.length < KT (ntapes Symbol) cs.length := by
  unfold KT; omega

/-- **The enumerate-and-count machine.** -/
def ppTM := (hornerTM (KT (ntapes Symbol) cs.length) cs (6 + ntapes Symbol)
  (horner_lt (Symbol := Symbol) cs)).seq
  ((initTM.extendTapes (eI (ntapes Symbol) cs.length)).seq
    ((MultiTapeTM.repeatUntilBlank (tFlag (ntapes Symbol) cs.length) (bodyTM tm ι cs.length)).seq
      (verdictTM.extendTapes (eV (ntapes Symbol) cs.length))))

/-- The time of the machine. -/
def ppTime (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  hornerTime cs 0 n + ((2 * hornerVal cs 0 n + 4) +
    ((2 ^ hornerVal cs 0 n - 1 + 1) * (bodyTime q n (hornerVal cs 0 n) + 1) +
      (2 * hornerVal cs 0 n + 4)))

/-- The space of the machine. -/
def ppSpace (NS : ℕ) (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  hornerSpace (KT NS cs.length) cs 0 n +
    ((5 * (2 * (2 * hornerVal cs 0 n + 4) + 1) + (KT NS cs.length - 5)) +
      ((2 * KT NS cs.length * bodySpace cs.length NS q n (hornerVal cs 0 n) + KT NS cs.length) +
        (1 * (2 * (2 * hornerVal cs 0 n + 4) + 1) + (KT NS cs.length - 1))))

variable {tm ι cs}

/-- **The machine counts.** On an input `x` of length `n`, from blank tapes, the machine emits
exactly the bit `2 ^ m < 2 c`, where `m` is `hornerVal cs 0 n` and `c` is the number of counter
values `k < 2 ^ m` whose word `r` has `R (x, r)`. -/
theorem transformsTapes_pp (hι : Function.Injective ι) (R : List Bool × List Bool → Bool)
    (q : Polynomial ℕ)
    (hdec : ∀ p, tm.OutputsWithinTime ((MetaMathlibExt.BitstringEncoding.bitEncode p).map ι)
      [ι (R p)] (q.eval (MetaMathlibExt.BitstringEncoding.bitEncode p).length))
    (n : ℕ) :
    MultiTapeTM.TransformsTapes (ppTM tm ι cs)
      (fun input ws => input.length = n ∧ ws = fun _ => [])
      (fun input _ _ e => e = [decide (2 ^ hornerVal cs 0 n <
        2 * tally R input (hornerVal cs 0 n) (2 ^ hornerVal cs 0 n))])
      (ppTime cs q n) (ppSpace cs (ntapes Symbol) q n) := by
  set NS := ntapes Symbol
  set L := cs.length
  set m := hornerVal cs 0 n with hm
  have hH := (transformsTapes_horner (KT NS L) cs (6 + NS) (horner_lt (Symbol := Symbol) cs)
    0 n).imp
    (P' := fun input ws => input.length = n ∧ ws = fun _ => [])
    (Q' := fun input _ ws' e => input.length = n ∧ (ws' (tU NS L)).length = m ∧
      (∀ l : Fin (KT NS L), l.val < 6 + NS → ws' l = []) ∧ e = [])
    (fun input ws ⟨hn, hws⟩ => ⟨hn, fun l _ => by simp [hws], fun l _ _ => by simp [hws]⟩)
    (fun input ws ws' e ⟨hn, hws⟩ ⟨h1, h2, h3⟩ => ⟨hn, h1 _ (by simp [tU, L]),
      fun l hl => by rw [h2 l (by omega), hws], h3⟩) le_rfl le_rfl
  have hI := (transformsTapes_extendTapes (eI NS L) (transformsTapes_init m)).imp
    (P' := fun input ws => input.length = n ∧ (ws (tU NS L)).length = m ∧
      (∀ l : Fin (KT NS L), l.val < 6 + NS → ws l = []))
    (Q' := fun input _ ws' e => loopInv R NS L n m 0 input ws' [] ∧ e = [])
    (fun input ws ⟨_, hU, h0⟩ => by
      refine ⟨by simpa [eI] using hU, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Function.comp_apply, eI, mkEmb_apply] <;> refine h0 _ ?_ <;>
        simp [tC, tAcc, tFlag, tOrg] <;> omega)
    (fun input ws ws' e ⟨hn, _, h0⟩ ⟨v, ⟨hv, he⟩, hws'⟩ => by
      refine ⟨⟨rfl, hn, ws, ?_⟩, he⟩
      rw [hws', hv]
      have := placeWords_eI ws h0 (List.replicate m false) (accInit m)
      simp only [Function.comp_apply, eI, mkEmb_apply, Matrix.cons_val_zero] at this ⊢
      rw [this, show tally R input m 0 = 0 from
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (by simp))]
      rfl) le_rfl le_rfl
  have hV := (transformsTapes_extendTapes (eV NS L) (transformsTapes_verdict m)).imp
    (P' := fun input ws => ∃ vs, ws = W NS L (cnt m (2 ^ m)) []
      (incr^[tally R input m (2 ^ m)] (accInit m)) [] vs)
    (Q' := fun input _ _ e => e = [decide (2 ^ m < 2 * tally R input m (2 ^ m))])
    (fun input ws ⟨vs, hws⟩ => by
      rw [hws, W_eV]
      exact (getLast_acc m _ (tally_le R input m _)).1)
    (fun input ws ws' e ⟨vs, hws⟩ ⟨v, ⟨_, he⟩, _⟩ => by
      rw [he, hws, W_eV]
      simp [(getLast_acc m _ (tally_le R input m _)).2]) le_rfl le_rfl
  have hL := transformsTapes_loop (tm := tm) (L := L) hι R q hdec n m
  have hLV := MultiTapeTM.transformsTapes_seq hL hV (fun _ _ _ _ _ hQ => hQ.2)
  have hILV := MultiTapeTM.transformsTapes_seq hI hLV (fun _ _ _ _ _ hQ => hQ.1)
  have hAll := MultiTapeTM.transformsTapes_seq hH hILV
    (fun _ _ _ _ _ hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩)
  refine hAll.imp (fun _ _ h => h) ?_ le_rfl le_rfl
  rintro input ws w4 e - ⟨w1, e1, e2, ⟨-, -, -, rfl⟩, ⟨w2, e3, e4, ⟨-, rfl⟩,
    ⟨w3, e5, e6, ⟨rfl, -⟩, rfl, rfl⟩, rfl⟩, rfl⟩
  rfl

end Whole

end

end Cslib.Complexity.Counting
