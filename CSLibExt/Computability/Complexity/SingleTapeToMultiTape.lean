/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.SingleTape.PolyTime
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import CSLibExt.Computability.Complexity.CookLevin.Hardness
public import CSLibExt.Computability.Complexity.Classes

/-!
# Single-tape machines over a finite alphabet on binary multi-tape machines

A single-tape machine of CSLib (`Cslib.Turing.SingleTapeTM Symbol`) works over an arbitrary finite
alphabet, while the classes `DTIME`, `DSPACE`, `Classes.P` and `Classes.PSPACE` of the multi-tape
model ask for a machine over the binary alphabet. This file simulates the former by the latter
step for step, with the alphabet spread one-hot over parallel tapes: the binary machine has one
work tape for every symbol, all heads move together, and a cell of the simulated tape holding the
symbol `a` is the cell of the tape of `a` holding `true`, every other tape blank there.

The binary machine first copies the input, mapped by an injective `ι : Bool → Symbol`, onto its
tapes (`n + 1` steps on an input of length `n`), walks its heads back to the start of the word
(`n + 1` steps, the input head counting the way), runs the single-tape machine one step per step,
and finally emits the bit whose image is under the head. So a single-tape decider that halts
within `t` steps gives a binary multi-tape decider that halts within `2 n + 3 + t` steps.

## Main results

- `Cslib.Complexity.OneHot.singleTapeP_subset_multiTapeP`: every problem in `SingleTapeP` has its
  language in the multi-tape class `Classes.P`.
- `Cslib.Complexity.OneHot.P_subset_multiTapeP`: every problem in the canonical class `P` (defined
  with Mathlib's multi-stack machines) has its language in the multi-tape class `Classes.P`. This
  is the forward direction of the bridge `multiTape_P_eq_canonical_P` (BACKLOG MT5).
- `Cslib.Complexity.OneHot.P_subset_multiTapePSPACE`: the same languages lie in `Classes.PSPACE`.

## References

* M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, Theorem 3.13
  and §7.1 (robustness of the machine model).
-/

@[expose] public section

namespace Cslib.Complexity.OneHot

open _root_.Turing (MultiTapeTM Action Cfg)
open Cslib.Turing (BiTape StackTape SingleTapeTM)

noncomputable section

/-! ### Reading tapes cell by cell -/

/-- The `n`-th cell of a stack tape. -/
def stNth {Symbol : Type} (l : StackTape Symbol) : ℕ → Option Symbol
  | 0 => l.head
  | n + 1 => stNth l.tail n

@[simp] theorem stNth_zero {Symbol : Type} (l : StackTape Symbol) : stNth l 0 = l.head := rfl

@[simp] theorem stNth_succ {Symbol : Type} (l : StackTape Symbol) (n : ℕ) :
    stNth l (n + 1) = stNth l.tail n := rfl

@[simp] theorem stNth_cons {Symbol : Type} (o : Option Symbol) (l : StackTape Symbol) (n : ℕ) :
    stNth (StackTape.cons o l) (n + 1) = stNth l n := by
  simp

theorem stNth_nil {Symbol : Type} (n : ℕ) : stNth (StackTape.nil : StackTape Symbol) n = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [StackTape.tail, StackTape.nil] using ih

theorem stNth_mapSome {Symbol : Type} (l : List Symbol) (n : ℕ) :
    stNth (StackTape.mapSome l) n = l[n]? := by
  induction l generalizing n with
  | nil =>
    have : StackTape.mapSome ([] : List Symbol) = StackTape.nil := rfl
    rw [this, stNth_nil]; rfl
  | cons a t ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have : (StackTape.mapSome (a :: t)).tail = StackTape.mapSome t := rfl
      simp [this, ih]

/-- The cell of a two-way tape at offset `z` from the head. -/
def cell {Symbol : Type} (t : BiTape Symbol) : ℤ → Option Symbol
  | .ofNat 0 => t.head
  | .ofNat (n + 1) => stNth t.right n
  | .negSucc n => stNth t.left n

@[simp] theorem cell_zero {Symbol : Type} (t : BiTape Symbol) : cell t 0 = t.head := rfl

theorem cell_write {Symbol : Type} (t : BiTape Symbol) (a : Option Symbol) (z : ℤ) :
    cell (t.write a) z = if z = 0 then a else cell t z := by
  rcases z with (_ | n) | n
  · simp [cell, BiTape.write]
  · simp only [cell, BiTape.write]
    split_ifs with h
    · exact absurd h (by simp [Int.ofNat_eq_natCast]; omega)
    · rfl
  · simp [cell, BiTape.write]

theorem cell_moveRight {Symbol : Type} (t : BiTape Symbol) (z : ℤ) :
    cell t.moveRight z = cell t (z + 1) := by
  rcases z with (_ | n) | n
  · rfl
  · rfl
  · cases n with
    | zero => simp [cell, BiTape.moveRight]
    | succ n =>
      have : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [this]; simp [cell, BiTape.moveRight]

theorem cell_moveLeft {Symbol : Type} (t : BiTape Symbol) (z : ℤ) :
    cell t.moveLeft z = cell t (z - 1) := by
  have h := cell_moveRight t.moveLeft (z - 1)
  rw [BiTape.moveLeft_moveRight, sub_add_cancel] at h
  exact h.symm

/-- The head move of a single-tape statement as a signed step. -/
def dirSign : Option _root_.Turing.Dir → SignType
  | none => 0
  | some .left => -1
  | some .right => 1

theorem cell_optionMove {Symbol : Type} (t : BiTape Symbol) (d : Option _root_.Turing.Dir)
    (z : ℤ) : cell (t.optionMove d) z = cell t (z + (dirSign d : ℤ)) := by
  rcases d with _ | _ | _
  · simp [BiTape.optionMove, dirSign]
  · simp [BiTape.optionMove, BiTape.move, dirSign, cell_moveLeft, sub_eq_add_neg]
  · simp [BiTape.optionMove, BiTape.move, dirSign, cell_moveRight]

theorem cell_mk₁ {Symbol : Type} (l : List Symbol) (z : ℤ) :
    cell (BiTape.mk₁ l) z = if 0 ≤ z then l[z.toNat]? else none := by
  rcases l with _ | ⟨a, l⟩
  · rcases z with (_ | n) | n <;>
      simp [cell, BiTape.mk₁, BiTape.nil, stNth_nil]
  · rcases z with (_ | n) | n
    · rfl
    · simp [cell, BiTape.mk₁, stNth_mapSome]; omega
    · simp [cell, BiTape.mk₁, stNth_nil]

/-! ### One-hot cells -/

variable {Symbol : Type} [Fintype Symbol]

/-- The number of tapes of the simulator: one per symbol. -/
abbrev ntapes (Symbol : Type) [Fintype Symbol] : ℕ := Fintype.card Symbol

/-- The symbol of each simulator tape. -/
def sym : Fin (ntapes Symbol) ≃ Symbol := (Fintype.equivFin Symbol).symm

/-- A cell of the simulated tape, spread over the simulator tapes. -/
def oneHot (o : Option Symbol) (j : Fin (ntapes Symbol)) : Option Bool := by
  classical exact if o = some (sym j) then some true else none

/-- The simulated cell read off the simulator tapes. -/
def decode (r : Fin (ntapes Symbol) → Option Bool) : Option Symbol := by
  classical exact if h : ∃ j, r j = some true then some (sym h.choose) else none

@[simp] theorem decode_oneHot (o : Option Symbol) : decode (oneHot o) = o := by
  classical
  unfold decode oneHot
  rcases o with _ | a
  · simp
  · have hex : ∃ j, (if (some a : Option Symbol) = some (sym j) then some true else none)
        = some true := ⟨sym.symm a, by simp⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have := hex.choose_spec
    split_ifs at this with h
    · simpa using h.symm

@[simp] theorem oneHot_none (j : Fin (ntapes Symbol)) : oneHot (none : Option Symbol) j = none := by
  simp [oneHot]

/-! ### The simulator -/

/-- The control states of the simulator. -/
inductive Ctl (S : Type)
  /-- Copy the input onto the work tapes. -/
  | copy
  /-- Walk the heads back to the start of the copied word. -/
  | rewind
  /-- Simulate the single-tape machine in state `q`. -/
  | sim (q : S)
  /-- Emit the answer bit read under the heads. -/
  | out
deriving DecidableEq, Fintype

variable [Inhabited Symbol] (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)

/-- The answer bit of a simulated cell: `true` exactly on the image of `true`. -/
def outBit (r : Fin (ntapes Symbol) → Option Bool) : Bool := by
  classical exact decide (decode r = some (ι true))

/-- The simulated state, or the output phase once the simulated machine halts. -/
def ctlOf : Option tm.State → Ctl tm.State
  | some q => .sim q
  | none => .out

/-- The transition function of the simulator. -/
def simTr : Ctl tm.State → Option Bool → (Fin (ntapes Symbol) → Option Bool) →
    Action (ntapes Symbol) Bool (Ctl tm.State)
  | .copy, some b, _ => ⟨1, fun j => (some (oneHot (some (ι b)) j), 1), none, some .copy⟩
  | .copy, none, _ => ⟨-1, fun _ => (none, -1), none, some .rewind⟩
  | .rewind, some _, _ => ⟨-1, fun _ => (none, -1), none, some .rewind⟩
  | .rewind, none, _ => ⟨1, fun _ => (none, 1), none, some (.sim tm.q₀)⟩
  | .sim q, _, r =>
    ⟨0, fun j => (some (oneHot (tm.tr q (decode r)).1.symbol j),
        dirSign (tm.tr q (decode r)).1.movement), none, some (ctlOf tm (tm.tr q (decode r)).2)⟩
  | .out, _, r => ⟨0, fun _ => (none, 0), some (outBit ι r), none⟩

/-- The binary multi-tape simulator of `tm`, reading its input through `ι`. -/
def simTM : MultiTapeTM (ntapes Symbol) Bool (Ctl tm.State) :=
  MultiTapeTM.ofTr .copy (simTr tm ι)

/-! ### Copying and rewinding -/

variable {tm ι} (w : List Bool)

/-- The first `i` cells of the input word, mapped by `ι`. -/
def pre (i : ℕ) (a : ℤ) : Option Symbol :=
  if 0 ≤ a ∧ a < i then (w.map ι)[a.toNat]? else none

/-- The simulator after copying `i` input symbols. -/
def copyCfg (i : ℕ) (hi : i ≤ w.length) : Cfg (ntapes Symbol) Bool (Ctl tm.State) w :=
  ⟨some .copy, ⟨i + 1, by omega⟩, fun j a => oneHot (pre (ι := ι) w i a) j, fun _ => i, []⟩

/-- The simulator walking back, with its input head at `r`. -/
def rewCfg (r : ℕ) (hr : r ≤ w.length) : Cfg (ntapes Symbol) Bool (Ctl tm.State) w :=
  ⟨some .rewind, ⟨r, by omega⟩, fun j a => oneHot (pre (ι := ι) w w.length a) j,
    fun _ => (r : ℤ) - 1, []⟩

/-- The simulator about to run the single-tape machine. -/
def startCfg : Cfg (ntapes Symbol) Bool (Ctl tm.State) w :=
  ⟨some (.sim tm.q₀), ⟨1, by omega⟩, fun j a => oneHot (pre (ι := ι) w w.length a) j,
    fun _ => 0, []⟩

omit [Inhabited Symbol] in
theorem pre_succ (i : ℕ) (hi : i < w.length) (j : Fin (ntapes Symbol)) :
    Function.update (fun a => oneHot (pre (ι := ι) w i a) j) (i : ℤ)
        (oneHot (some (ι w[i])) j) = fun a => oneHot (pre (ι := ι) w (i + 1) a) j := by
  funext a
  rcases eq_or_ne a i with rfl | ha
  · simp [pre, hi]
  · rw [Function.update_of_ne ha]
    congr 1
    unfold pre
    congr 1
    apply propext
    omega

theorem init_eq_copyCfg :
    (simTM tm ι).initCfg w = copyCfg (tm := tm) (ι := ι) w 0 (Nat.zero_le _) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext j a
    have : ¬ (0 ≤ a ∧ a < 0) := by omega
    simp [copyCfg, pre, this]
  · funext j; simp [copyCfg]

theorem step_copy (i : ℕ) (hi : i < w.length) :
    Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι) (copyCfg (tm := tm) (ι := ι) w i hi.le) =
      copyCfg (tm := tm) (ι := ι) w (i + 1) hi := by
  have hin : (copyCfg (tm := tm) (ι := ι) w i hi.le).inputSymbol = some w[i] :=
    _root_.Turing.inputSymbolInner i (by simp [copyCfg]; omega) hi
  unfold Cslib.Turing.MultiTapeTM.stepWith
  rw [show (copyCfg (tm := tm) (ι := ι) w i hi.le).state = some .copy from rfl]
  dsimp only
  rw [hin]
  simp only [simTr]
  refine Cfg.ext rfl ?_ ?_ ?_ (by simp [Action.apply, copyCfg])
  · simp only [Action.apply, copyCfg]
    exact _root_.Turing.moveInputPos_pos_of_ne_right (n := w.length) ⟨i + 1, by omega⟩
      (by simp; omega)
  · funext j
    simp only [Action.apply, copyCfg]
    exact pre_succ w i hi j
  · funext j
    simp [Action.apply, copyCfg]

theorem iterate_copy (i : ℕ) (hi : i ≤ w.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι))^[i]
        (copyCfg (tm := tm) (ι := ι) w 0 (Nat.zero_le _)) =
      copyCfg (tm := tm) (ι := ι) w i hi := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact step_copy w i (by omega)

theorem step_copy_end :
    Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι)
        (copyCfg (tm := tm) (ι := ι) w w.length le_rfl) =
      rewCfg (tm := tm) (ι := ι) w w.length le_rfl := by
  have hin : (copyCfg (tm := tm) (ι := ι) w w.length le_rfl).inputSymbol = none :=
    _root_.Turing.inputSymbol_eq_none_of_boundary (Or.inr (by simp [copyCfg]))
  unfold Cslib.Turing.MultiTapeTM.stepWith
  rw [show (copyCfg (tm := tm) (ι := ι) w w.length le_rfl).state = some .copy from rfl]
  dsimp only
  rw [hin]
  simp only [simTr]
  refine Cfg.ext rfl ?_ ?_ ?_ (by simp [Action.apply, copyCfg, rewCfg])
  · simp only [Action.apply, copyCfg, rewCfg]
    exact _root_.Turing.moveInputPos_neg_of_ne_left (n := w.length) ⟨w.length + 1, by omega⟩
      (by simp [Fin.ext_iff])
  · funext j
    simp [Action.apply, copyCfg, rewCfg]
  · funext j
    simp [Action.apply, copyCfg, rewCfg]
    omega

theorem step_rewind (r : ℕ) (hr : r < w.length) :
    Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι) (rewCfg (tm := tm) (ι := ι) w (r + 1) hr) =
      rewCfg (tm := tm) (ι := ι) w r hr.le := by
  have hin : (rewCfg (tm := tm) (ι := ι) w (r + 1) hr).inputSymbol = some w[r] :=
    _root_.Turing.inputSymbolInner r (by simp [rewCfg]; omega) hr
  unfold Cslib.Turing.MultiTapeTM.stepWith
  rw [show (rewCfg (tm := tm) (ι := ι) w (r + 1) hr).state = some .rewind from rfl]
  dsimp only
  rw [hin]
  simp only [simTr]
  refine Cfg.ext rfl ?_ ?_ ?_ (by simp [Action.apply, rewCfg])
  · simp only [Action.apply, rewCfg]
    exact _root_.Turing.moveInputPos_neg_of_ne_left (n := w.length) ⟨r + 1, by omega⟩
      (by simp [Fin.ext_iff])
  · funext j
    simp [Action.apply, rewCfg]
  · funext j
    simp [Action.apply, rewCfg]
    omega

theorem iterate_rewind (r : ℕ) (hr : r ≤ w.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι))^[r]
        (rewCfg (tm := tm) (ι := ι) w w.length le_rfl) =
      rewCfg (tm := tm) (ι := ι) w (w.length - r) (Nat.sub_le _ _) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := step_rewind (tm := tm) (ι := ι) w (w.length - (r + 1)) (by omega)
    have e : w.length - (r + 1) + 1 = w.length - r := by omega
    simp only [e] at h
    exact h

theorem step_rewind_end :
    Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι) (rewCfg (tm := tm) (ι := ι) w 0 (Nat.zero_le _)) =
      startCfg (tm := tm) (ι := ι) w := by
  have hin : (rewCfg (tm := tm) (ι := ι) w 0 (Nat.zero_le _)).inputSymbol = none :=
    _root_.Turing.inputSymbol_eq_none_of_boundary (Or.inl rfl)
  unfold Cslib.Turing.MultiTapeTM.stepWith
  rw [show (rewCfg (tm := tm) (ι := ι) w 0 (Nat.zero_le _)).state = some .rewind from rfl]
  dsimp only
  rw [hin]
  simp only [simTr]
  refine Cfg.ext rfl ?_ ?_ ?_ (by simp [Action.apply, rewCfg, startCfg])
  · simp only [Action.apply, rewCfg, startCfg]
    exact _root_.Turing.moveInputPos_pos_of_ne_right (n := w.length) ⟨0, by omega⟩
      (by simp)
  · funext j
    simp [Action.apply, rewCfg, startCfg]
  · funext j
    simp [Action.apply, rewCfg, startCfg]

/-- After `2 |w| + 2` steps the simulator is ready to run the single-tape machine. -/
theorem iterate_start :
    (Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι))^[w.length + 1 + (w.length + 1)]
        ((simTM tm ι).initCfg w) = startCfg (tm := tm) (ι := ι) w := by
  rw [init_eq_copyCfg, Function.iterate_add_apply, Function.iterate_succ_apply' _ w.length
    (copyCfg _ _ _), iterate_copy w w.length le_rfl, step_copy_end, Function.iterate_succ_apply',
    iterate_rewind w w.length le_rfl]
  simp only [Nat.sub_self]
  exact step_rewind_end w

/-! ### Running the single-tape machine -/

/-- The simulator configuration `c` represents the single-tape configuration `s`: the control is
the state of `s` (or the output phase once `s` has halted), every head is at `h`, and the
simulator tapes hold the cells of `s` one-hot, the head of `s` at `h`. -/
def Rep (c : Cfg (ntapes Symbol) Bool (Ctl tm.State) w) (s : tm.Cfg) (h : ℤ) : Prop :=
  c.state = some (ctlOf tm s.state) ∧ (∀ j, c.workTapePos j = h) ∧
    (∀ j a, c.workTapes j a = oneHot (cell s.BiTape (a - h)) j) ∧ c.output = []

theorem rep_start : Rep w (startCfg (tm := tm) (ι := ι) w) (tm.initCfg (w.map ι)) 0 := by
  refine ⟨rfl, fun _ => rfl, fun j a => ?_, rfl⟩
  simp only [startCfg, SingleTapeTM.initCfg, sub_zero, cell_mk₁, pre]
  congr 1
  by_cases h0 : 0 ≤ a
  · by_cases hl : a < w.length
    · simp [h0, hl]
    · have : (w.map ι).length ≤ a.toNat := by simp; omega
      simp [h0, hl]
  · simp [h0]

theorem rep_step {c : Cfg (ntapes Symbol) Bool (Ctl tm.State) w} {s s' : tm.Cfg} {h : ℤ}
    (hr : Rep w c s h) (hs : tm.step s = some s') :
    ∃ h', Rep w (Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι) c) s' h' := by
  obtain ⟨st, t⟩ := s
  cases st with
  | none => simp at hs
  | some q =>
    simp only [SingleTapeTM.step] at hs
    generalize hM : tm.tr q t.head = res at hs
    obtain ⟨⟨wr, dir⟩, q''⟩ := res
    cases hs
    obtain ⟨hst, hpos, htape, hout⟩ := hr
    have hdec : decode c.workTapeSymbols = t.head := by
      have : c.workTapeSymbols = oneHot t.head := by
        funext j
        simp [_root_.Turing.Cfg.workTapeSymbols, htape, hpos]
      rw [this, decode_oneHot]
    refine ⟨h + (dirSign dir : ℤ), ?_⟩
    unfold Cslib.Turing.MultiTapeTM.stepWith
    rw [hst]
    simp only [ctlOf, simTr, hdec, hM]
    refine ⟨rfl, fun j => by simp [Action.apply, hpos], fun j a => ?_, by
      simp [Action.apply, hout]⟩
    simp only [Action.apply, hpos]
    rw [cell_optionMove, cell_write]
    rcases eq_or_ne a h with rfl | ha
    · simp
    · rw [Function.update_of_ne ha, htape]
      have h1 : a - (h + (dirSign dir : ℤ)) + (dirSign dir : ℤ) = a - h := by ring
      have h2 : a - h ≠ 0 := sub_ne_zero.mpr ha
      simp [h1, h2]

theorem rep_run {s s' : tm.Cfg} {m : ℕ}
    (hrel : Relation.RelatesInSteps tm.TransitionRelation s s' m)
    {c : Cfg (ntapes Symbol) Bool (Ctl tm.State) w} {h : ℤ} (hr : Rep w c s h) :
    ∃ h', Rep w ((Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι))^[m] c) s' h' := by
  induction hrel with
  | refl => exact ⟨h, hr⟩
  | tail t' t'' n _ h₂ ih =>
    obtain ⟨h', hr'⟩ := ih
    rw [Function.iterate_succ_apply']
    exact rep_step w hr' h₂

theorem step_out (hι : Function.Injective ι) {b : Bool}
    {c : Cfg (ntapes Symbol) Bool (Ctl tm.State) w} {h : ℤ}
    (hr : Rep w c (tm.haltCfg [ι b]) h) :
    (Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι) c).state = none ∧
      (Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι) c).output = [b] := by
  obtain ⟨hst, hpos, htape, hout⟩ := hr
  have hsyms : c.workTapeSymbols = oneHot (some (ι b)) := by
    funext j
    simp [_root_.Turing.Cfg.workTapeSymbols, htape, hpos, SingleTapeTM.haltCfg, BiTape.mk₁]
  unfold Cslib.Turing.MultiTapeTM.stepWith
  rw [hst]
  simp only [SingleTapeTM.haltCfg, ctlOf, simTr, hsyms]
  refine ⟨rfl, ?_⟩
  change c.output ++ (some (outBit ι (oneHot (some (ι b))))).toList = [b]
  rw [hout]
  unfold outBit
  cases b
  · simpa using fun h => Bool.false_ne_true (hι h)
  · simp

/-- **The simulator on one input.** If the single-tape machine outputs `[ι b]` on the word
`w.map ι` within `T` steps, the binary simulator halts on `w` with output `[b]` within
`2 |w| + 3 + T` steps. -/
theorem simTM_run (hι : Function.Injective ι) {b : Bool} {T : ℕ}
    (hw : tm.OutputsWithinTime (w.map ι) [ι b] T) :
    ∃ u ≤ 1 + (T + (w.length + 1 + (w.length + 1))),
      ((simTM tm ι).runFrom ((simTM tm ι).initCfg w) u).Halted ∧
      ((simTM tm ι).runFrom ((simTM tm ι).initCfg w) u).output = [b] := by
  obtain ⟨m, hm, hrel⟩ := hw
  obtain ⟨h', hr⟩ := rep_run (ι := ι) w hrel (rep_start (tm := tm) (ι := ι) w)
  obtain ⟨hs, ho⟩ := step_out w hι hr
  have hrun : ∀ u, (simTM tm ι).runFrom ((simTM tm ι).initCfg w) u =
      (Cslib.Turing.MultiTapeTM.stepWith (simTr tm ι))^[u] ((simTM tm ι).initCfg w) :=
    fun u => Cslib.Turing.MultiTapeTM.runFrom_ofTr _ _ _ u
  refine ⟨1 + (m + (w.length + 1 + (w.length + 1))), by omega, ?_⟩
  rw [hrun, Function.iterate_add_apply, Function.iterate_add_apply, iterate_start,
    Function.iterate_one]
  exact ⟨hs, ho⟩

end

/-! ### The classes -/

/-- A polynomial is bounded by `C n ^ d + C`. -/
theorem exists_eval_le (q : Polynomial ℕ) : ∃ d C : ℕ, ∀ n, q.eval n ≤ C * n ^ d + C := by
  obtain ⟨c, e, hc, hq⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow q
  refine ⟨e, (2 * c) ^ e, fun n => (hq n).trans ?_⟩
  rcases le_or_gt c n with h | h
  · have : n + c ≤ 2 * c * n := by nlinarith
    calc (n + c) ^ e ≤ (2 * c * n) ^ e := Nat.pow_le_pow_left this e
      _ = (2 * c) ^ e * n ^ e := mul_pow _ _ _
      _ ≤ _ := Nat.le_add_right _ _
  · calc (n + c) ^ e ≤ (2 * c) ^ e := Nat.pow_le_pow_left (by omega) e
      _ ≤ _ := Nat.le_add_left _ _

open MetaMathlibExt.ComplexityTheory in
/-- **Single-tape polynomial time on binary multi-tape machines.** For every decision problem $L$
decided in polynomial time by a single-tape machine over a finite alphabet (the class
`SingleTapeP`), the language $\{x : L(x)\}$ lies in the multi-tape class $\mathrm{P}$ of
binary multi-tape machines. -/
theorem singleTapeP_subset_multiTapeP {L : DecisionProblem} (hL : L ∈ SingleTapeP) :
    Cslib.Complexity.Classes.langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.P := by
  obtain ⟨Symbol, _, _, ι, hι, tm, p, hp⟩ := hL
  obtain ⟨d, C, hC⟩ := exists_eval_le (p + 2 * Polynomial.X + 3)
  have hrun := fun w => simTM_run w hι (hp w)
  have htime : Cslib.Turing.MultiTapeTM.TimeBoundedBy (simTM tm ι) (fun n => C * n ^ d + C) := by
    intro w
    obtain ⟨u, hu, hh, -⟩ := hrun w
    apply _root_.Turing.MultiTapeTM.runsInTime_of_halted
    refine Cslib.Turing.MultiTapeTM.halted_runFrom_mono ?_ hh
    refine hu.trans (le_of_eq_of_le ?_ (hC w.length))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    ring
  refine Set.mem_iUnion.mpr ⟨d, Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr
    ⟨C, C, ntapes Symbol, Ctl tm.State, inferInstance, simTM tm ι, fun w => ?_, htime, _,
      htime.spaceBoundedBy⟩⟩
  obtain ⟨u, -, hh, ho⟩ := hrun w
  refine ⟨u, hh, ho.trans ?_⟩
  cases h : L w <;> simp [_root_.Turing.MultiTapeTM.indicator, Cslib.Complexity.Classes.langOf, h]

open MetaMathlibExt.ComplexityTheory in
/-- **Canonical polynomial time on binary multi-tape machines.** For every decision problem $L$
in the canonical class $\mathrm{P}$ (polynomial time on Mathlib's multi-stack machines), the
language $\{x : L(x)\}$ lies in the multi-tape class $\mathrm{P}$. This is the forward direction
of the bridge `multiTape_P_eq_canonical_P` (BACKLOG MT5). -/
theorem P_subset_multiTapeP {L : DecisionProblem} (hL : L ∈ P) :
    Cslib.Complexity.Classes.langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.P :=
  singleTapeP_subset_multiTapeP (Cslib.Complexity.P_subset_singleTapeP hL)

/-- **Canonical P is contained in PSPACE.** Every decision problem in the canonical class
$\mathrm{P}$ lies in $\mathrm{PSPACE}$, polynomial space on binary multi-tape machines. -/
theorem P_subset_PSPACE : MetaMathlibExt.ComplexityTheory.P ⊆ Cslib.Complexity.Classes.PSPACE :=
  fun _ hL => Cslib.Turing.MultiTapeTM.Classes.P_subset_PSPACE (P_subset_multiTapeP hL)


/-! ### Pair verifiers on single-tape machines -/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding in
/-- Reversing and dropping the first bit, read on pairs: from the reversed raw encoding of a pair
followed by `true`, it writes the raw encoding of the pair. -/
noncomputable def revPair : _root_.Turing.TM2ComputableInPolyTime
    (fun p : List Bool × List Bool ↦ (bitEncode p).reverse ++ [true])
    (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode id where
  toTM2ComputableAux := Cslib.Turing.RevTail.computable.toTM2ComputableAux
  time := Cslib.Turing.RevTail.computable.time
  outputsFun p := by
    have := Cslib.Turing.RevTail.computable.outputsFun ((bitEncode p).reverse ++ [true])
    simpa [bitEncode] using this

open MetaMathlibExt MetaMathlibExt.BitstringEncoding in
/-- **Single-tape deciders for polynomial-time pair predicates.** For every polynomial-time
`R : List Bool × List Bool → Bool` there are a finite alphabet, an injective `ι : Bool → Symbol`,
a single-tape machine and a polynomial `q` such that the machine, started on the raw encoding of
a pair `(x, r)` mapped by `ι`, halts on the one-cell tape `ι (R (x, r))` within `q` of the length
of that encoding. -/
theorem exists_singleTape_pair {R : List Bool × List Bool → Bool}
    (hR : MetaMathlibExt.ComplexityTheory.IsPolyTime R) :
    ∃ (Symbol : Type) (_ : Inhabited Symbol) (_ : Fintype Symbol) (ι : Bool → Symbol),
      Function.Injective ι ∧ ∃ (tm : SingleTapeTM Symbol) (q : Polynomial ℕ),
        ∀ p, tm.OutputsWithinTime ((bitEncode p).map ι) [ι (R p)]
          (q.eval (bitEncode p).length) :=
  Cslib.Complexity.exists_singleTape_decider (fun p ↦ bitEncode p) R
    (hR.map fun T ↦ MetaMathlibExt.TM2Composition.compComputable revPair T)

end Cslib.Complexity.OneHot
