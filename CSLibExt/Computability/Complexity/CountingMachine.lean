/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SingleTapeToMultiTape
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

/-!
# Gadgets for an enumerate-and-count machine

Small binary multi-tape machines, each specified as a `Turing.MultiTapeTM.TransformsTapes`
transformation of the words on its tapes, for the machine that decides a `PP` language in
polynomial space: it enumerates the random strings with a binary counter, runs the verifier on
each one, and tallies the acceptances.

* `exists_runPath_of_runFrom`: every head moves at most one cell per step, so a run of `T` steps
  from the cells `0` uses at most `k (2 T + 1)` cells. A gadget is specified by computing its run.
* `incrTM`: binary increment (least significant bit first) of the word on tape `0`, either
  unconditionally, emptying tape `1` on overflow, or guarded by the bit on tape `1`, which it
  erases.
-/

@[expose] public section

namespace Cslib.Complexity.Counting

open _root_.Turing

noncomputable section

/-! ### Runs as run paths -/

section Runs

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

theorem abs_step_sub_le (tm : MultiTapeTM k Symbol State) (c : Cfg k Symbol State input)
    (i : Fin k) : |(tm.step c).workTapePos i - c.workTapePos i| ≤ 1 := by
  cases h : c.state with
  | none => rw [MultiTapeTM.step_of_halt h]; simp
  | some q =>
    rw [MultiTapeTM.step_of_state h]
    simp only [Action.apply, add_sub_cancel_left]
    rcases ((tm.tr q c.inputSymbol c.workTapeSymbols).workTapes i).2 with _ | _ | _ <;> simp

theorem abs_runFrom_sub_le (tm : MultiTapeTM k Symbol State) (c : Cfg k Symbol State input)
    (i : Fin k) (n : ℕ) : |(tm.runFrom c n).workTapePos i - c.workTapePos i| ≤ n := by
  induction n with
  | zero => simp [MultiTapeTM.runFrom]
  | succ n ih =>
    have h := abs_step_sub_le tm (tm.runFrom c n) i
    have e : tm.runFrom c (n + 1) = tm.step (tm.runFrom c n) := by
      simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    rw [e]
    calc |(tm.step (tm.runFrom c n)).workTapePos i - c.workTapePos i|
        ≤ |(tm.step (tm.runFrom c n)).workTapePos i - (tm.runFrom c n).workTapePos i| +
          |(tm.runFrom c n).workTapePos i - c.workTapePos i| := abs_sub_le _ _ _
      _ ≤ 1 + n := add_le_add h ih
      _ = (n + 1 : ℕ) := by push_cast; ring

/-- **Runs give run paths.** The run of `T` steps from a configuration with every head at cell `0`
is a run path of `T` steps that visits at most `k (2 T + 1)` cells. -/
theorem exists_runPath_of_runFrom (tm : MultiTapeTM k Symbol State) (start : Cfg k Symbol State input)
    (T : ℕ) (hstart : ∀ i, start.workTapePos i = 0) :
    ∃ p : tm.RunPath input, p.head = start ∧ p.last = tm.runFrom start T ∧ p.time ≤ T ∧
      p.space ≤ k * (2 * T + 1) := by
  let p := MultiTapeNTM.RunPath.ofDeterministic tm start T
  refine ⟨p, rfl, MultiTapeTM.runPath_last_eq_runFrom p, le_rfl, ?_⟩
  refine MultiTapeNTM.RunPath.InWindow.space_le (fun c hc i => ?_)
  obtain ⟨n, rfl⟩ := hc
  rw [MultiTapeTM.runPath_apply_eq_runFrom, mem_window]
  have hn : (n : ℕ) ≤ T := Nat.lt_succ_iff.mp n.isLt
  have h := abs_runFrom_sub_le tm start i n
  change ((tm.runFrom start n).workTapePos i).natAbs ≤ T
  rw [hstart, sub_zero, Int.abs_eq_natAbs] at h
  omega

end Runs

/-! ### Placing a machine on some of the tapes -/

section Embed

variable {k k' : ℕ} {Symbol State : Type*}

/-- The words on the tapes of a larger machine after a machine placed on the tapes selected by
`e` turned `ws ∘ e` into `v`: tape `e j` holds `v j`, every other tape keeps its word. -/
def placeWords (e : Fin k ↪ Fin k') (v : Fin k → List Symbol) (ws : Fin k' → List Symbol) :
    Fin k' → List Symbol :=
  fun l => match MultiTapeTM.partialInv e l with
    | some j => v j
    | none => ws l

@[simp] theorem placeWords_apply_emb (e : Fin k ↪ Fin k') (v : Fin k → List Symbol)
    (ws : Fin k' → List Symbol) (j : Fin k) : placeWords e v ws (e j) = v j := by
  simp [placeWords]

theorem placeWords_of_notMem (e : Fin k ↪ Fin k') (v : Fin k → List Symbol)
    (ws : Fin k' → List Symbol) {l : Fin k'} (hl : l ∉ Set.range e) :
    placeWords e v ws l = ws l := by
  simp [placeWords, MultiTapeTM.partialInv_eq_none e hl]

/-- **A specification on the selected tapes.** A machine placed on the tapes selected by `e`
transforms the words there as it did on its own tapes and leaves every other word alone; each
remaining tape costs one cell. -/
theorem transformsTapes_extendTapes {tm : MultiTapeTM k Symbol State} (e : Fin k ↪ Fin k')
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t s : ℕ}
    (h : MultiTapeTM.TransformsTapes tm P Q t s) :
    MultiTapeTM.TransformsTapes (tm.extendTapes e)
      (fun input ws => P input (ws ∘ e))
      (fun input ws ws' emitted => ∃ v, Q input (ws ∘ e) v emitted ∧ ws' = placeWords e v ws)
      t (s + (k' - k)) := by
  intro input ws out hP
  obtain ⟨v, emitted, hQ, p, hhead, hlast, htime, hspace⟩ := h input (ws ∘ e) out hP
  have hplace (q : Option State) (v : Fin k → List Symbol) (o : List Symbol) :
      MultiTapeTM.embed e (wordsCfg input q v o) (fun l => tapeOfList (ws l)) (fun _ => 0) =
        wordsCfg input q (placeWords e v ws) o := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;>
      simp only [MultiTapeTM.embed, wordsCfg, placeWords] <;> cases MultiTapeTM.partialInv e l <;>
      rfl
  have hstart : wordsCfg input (some tm.q₀) (placeWords e (ws ∘ e) ws) out =
      wordsCfg input (some tm.q₀) ws out := by
    congr 1
    funext l
    simp only [placeWords]
    cases hl : MultiTapeTM.partialInv e l with
    | none => rfl
    | some j => simp [← MultiTapeTM.partialInv_eq_some e hl]
  exact ⟨placeWords e v ws, emitted, ⟨v, hQ, rfl⟩,
    p.map (MultiTapeTM.embedHom tm e (fun l => tapeOfList (ws l)) fun _ => 0),
    by simp [hhead, hplace, hstart], by simp [hlast, hplace], htime,
    (MultiTapeTM.space_map_embedHom_le ..).trans (Nat.add_le_add_right hspace _)⟩

end Embed

/-! ### Binary increment -/

/-- Binary increment of a word, least significant bit first, with its overflow flag: the
incremented word has the same length and is all `false` exactly on overflow. -/
def incrList : List Bool → List Bool × Bool
  | [] => ([], true)
  | true :: t => ((incrList t).1.cons false, (incrList t).2)
  | false :: t => (true :: t, false)

@[simp] theorem length_incrList (l : List Bool) : (incrList l).1.length = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => cases b <;> simp [incrList, ih]

/-- The control states of the increment machine. -/
inductive IncState
  /-- Read and erase the guard bit. -/
  | start
  /-- Propagate the carry to the right. -/
  | carry
  /-- Walk back to the start of the word. -/
  | back
deriving DecidableEq

instance : Fintype IncState where
  elems := {.start, .carry, .back}
  complete := fun q => by cases q <;> simp

/-- The action that moves tape `0` by `d`, writing `w₀` there and `w₁` on tape `1`. -/
def incAct (d : SignType) (w₀ w₁ : Option (Option Bool)) (q : Option IncState) :
    Action 2 Bool IncState :=
  ⟨0, ![(w₀, d), (w₁, 0)], none, q⟩

/-- The transition function of the increment machine. -/
def incTr : IncState → Option Bool → (Fin 2 → Option Bool) → Action 2 Bool IncState
  | .start, _, r => incAct 0 none (some none) (if r 1 = some true then some .carry else none)
  | .carry, _, r => match r 0 with
    | some true => incAct 1 (some (some false)) none (some .carry)
    | some false => incAct (-1) (some (some true)) none (some .back)
    | none => incAct (-1) none (some none) (some .back)
  | .back, _, r => match r 0 with
    | some _ => incAct (-1) none none (some .back)
    | none => incAct 1 none none none

/-- **The increment machine.** On tapes `0` (a binary word, least significant bit first) and `1`:
unguarded (`guarded = false`) it increments the word and erases the first cell of tape `1` on
overflow; guarded it first erases the bit on tape `1` and increments only if that bit was
`true`. -/
def incrTM (guarded : Bool) : MultiTapeTM 2 Bool IncState :=
  MultiTapeTM.ofTr (if guarded then .start else .carry) incTr

variable {input : List Bool}

/-- A configuration of the increment machine with tape `0` holding `a` and tape `1` holding `b`,
head `0` at `z` and head `1` at `0`. -/
def incCfg (q : Option IncState) (a b : List Bool) (z : ℤ) (out : List Bool) :
    Cfg 2 Bool IncState input :=
  ⟨q, 1, ![tapeOfList a, tapeOfList b], ![z, 0], out⟩

theorem incCfg_zero (q : Option IncState) (a b out : List Bool) :
    incCfg (input := input) q a b 0 out = wordsCfg input q ![a, b] out := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl

/-! #### Runs of the increment machine -/

theorem tapeOfList_update_set {Symbol : Type*} (l : List Symbol) (j : ℕ) (y : Symbol)
    (hj : j < l.length) :
    Function.update (tapeOfList l) (j : ℤ) (some y) = tapeOfList (l.set j y) := by
  funext z
  rcases z with n | n
  · rcases eq_or_ne n j with rfl | hn
    · simp [hj]
    · rw [Function.update_of_ne (by simpa using hn)]
      simp [Ne.symm hn]
  · simp

theorem tapeOfList_update_none_zero {Symbol : Type*} (b : List Symbol) (hb : b.length ≤ 1) :
    Function.update (tapeOfList b) (0 : ℤ) none = tapeOfList ([] : List Symbol) := by
  funext z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [Function.update_of_ne hz]
    rcases z with n | n
    · have : n ≠ 0 := fun h => hz (by simp [h])
      simp only [tapeOfList_nil]
      exact List.getElem?_eq_none (by omega)
    · simp

/-- Running a machine given by a transition function past its halting step changes nothing. -/
theorem iterate_stepWith_of_halted {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    {tr : State → Option Symbol → (Fin k → Option Symbol) → Action k Symbol State}
    {c d : Cfg k Symbol State input} {n T : ℕ} (hn : n ≤ T)
    (h : (Cslib.Turing.MultiTapeTM.stepWith tr)^[n] c = d) (hd : d.state = none) :
    (Cslib.Turing.MultiTapeTM.stepWith tr)^[T] c = d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply, h]
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [Cslib.Turing.MultiTapeTM.stepWith, hd]

theorem step_incCfg (q : IncState) (a b : List Bool) (z : ℤ) (out : List Bool) :
    Cslib.Turing.MultiTapeTM.stepWith incTr (incCfg (input := input) (some q) a b z out) =
      (incTr q (incCfg (input := input) (some q) a b z out).inputSymbol
        ![tapeOfList a z, tapeOfList b 0]).apply (incCfg (some q) a b z out) := by
  simp only [Cslib.Turing.MultiTapeTM.stepWith, incCfg]
  congr
  funext i
  fin_cases i <;> rfl

theorem carry_run (l : List Bool) (i : ℕ) (b out : List Bool) (hb : b.length ≤ 1) :
    ∃ (n : ℕ) (z : ℤ), n ≤ l.length + 1 ∧ -1 ≤ z ∧ z < (i : ℤ) + l.length ∧
      (Cslib.Turing.MultiTapeTM.stepWith incTr)^[n]
        (incCfg (input := input) (some .carry) (List.replicate i false ++ l) b i out) =
      incCfg (some .back) (List.replicate i false ++ (incrList l).1)
        (if (incrList l).2 then [] else b) z out := by
  induction l generalizing i with
  | nil =>
    refine ⟨1, (i : ℤ) - 1, le_rfl, by omega, by simp, ?_⟩
    rw [Function.iterate_one, step_incCfg]
    have h0 : tapeOfList (List.replicate i false ++ []) (i : ℤ) = none := by simp
    simp only [h0, incTr, incAct]
    refine Cfg.ext rfl ?_ ?_ ?_ ?_
    · simp [Action.apply, incCfg]
    · funext j
      fin_cases j
      · simp [Action.apply, incCfg, incrList]
      · simp [Action.apply, incCfg, incrList, tapeOfList_update_none_zero b hb]
    · funext j
      fin_cases j <;> simp [Action.apply, incCfg, sub_eq_add_neg]
    · simp [Action.apply, incCfg]
  | cons x t ih =>
    have hcell : tapeOfList (List.replicate i false ++ x :: t) (i : ℤ) = some x := by simp
    cases x with
    | false =>
      refine ⟨1, (i : ℤ) - 1, by simp, by omega, by simp; omega, ?_⟩
      rw [Function.iterate_one, step_incCfg, hcell]
      simp only [incTr, incAct]
      refine Cfg.ext rfl ?_ ?_ ?_ ?_
      · simp [Action.apply, incCfg]
      · funext j
        fin_cases j
        · simp only [Action.apply, incCfg, incrList]
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          rw [tapeOfList_update_set _ _ _ (by simp)]
          simp
        · simp [Action.apply, incCfg, incrList]
      · funext j
        fin_cases j <;> simp [Action.apply, incCfg, sub_eq_add_neg]
      · simp [Action.apply, incCfg]
    | true =>
      obtain ⟨n, z, hn, hz1, hz2, hrun⟩ := ih (i + 1)
      refine ⟨n + 1, z, by simp; omega, hz1, by simp at hz2 ⊢; omega, ?_⟩
      rw [Function.iterate_succ_apply, step_incCfg, hcell]
      simp only [incTr, incAct, Matrix.cons_val_zero]
      have e : (Action.apply (⟨0, ![(some (some false), 1), (none, 0)], none, some .carry⟩ :
          Action 2 Bool IncState) (incCfg (input := input) (some .carry)
            (List.replicate i false ++ true :: t) b i out)) =
          incCfg (some .carry) (List.replicate (i + 1) false ++ t) b ((i + 1 : ℕ) : ℤ) out := by
        refine Cfg.ext rfl ?_ ?_ ?_ ?_
        · simp [Action.apply, incCfg]
        · funext j
          fin_cases j
          · simp only [Action.apply, incCfg]
            simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
            rw [tapeOfList_update_set _ _ _ (by simp)]
            simp [List.replicate_succ', List.append_assoc]
          · simp [Action.apply, incCfg]
        · funext j
          fin_cases j <;> simp [Action.apply, incCfg]
        · simp [Action.apply, incCfg]
      rw [e, hrun]
      simp only [incrList, List.replicate_succ', List.append_assoc, List.singleton_append]
      congr 1

theorem back_run (L b out : List Bool) (j : ℕ) (hj : j ≤ L.length) :
    (Cslib.Turing.MultiTapeTM.stepWith incTr)^[j + 1]
        (incCfg (input := input) (some .back) L b ((j : ℤ) - 1) out) =
      incCfg none L b 0 out := by
  induction j with
  | zero =>
    rw [Function.iterate_one, step_incCfg]
    have h0 : tapeOfList L ((0 : ℕ) - 1 : ℤ) = none := by simp; rfl
    simp only [h0, incTr, incAct]
    refine Cfg.ext rfl ?_ ?_ ?_ ?_
    · simp [Action.apply, incCfg]
    · funext i
      fin_cases i <;> simp [Action.apply, incCfg]
    · funext i
      fin_cases i <;> simp [Action.apply, incCfg]
    · simp [Action.apply, incCfg]
  | succ j ih =>
    rw [Function.iterate_succ_apply, step_incCfg]
    have h0 : tapeOfList L (((j + 1 : ℕ) : ℤ) - 1) = some L[j] := by
      have : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℕ) := by push_cast; ring
      rw [this, tapeOfList_ofNat, List.getElem?_eq_getElem (by omega)]
    simp only [h0, incTr, incAct, Matrix.cons_val_zero]
    have e : (Action.apply (⟨0, ![(none, -1), (none, 0)], none, some .back⟩ :
          Action 2 Bool IncState) (incCfg (input := input) (some .back) L b
            (((j + 1 : ℕ) : ℤ) - 1) out)) = incCfg (some .back) L b ((j : ℤ) - 1) out := by
      refine Cfg.ext rfl ?_ ?_ ?_ ?_
      · simp [Action.apply, incCfg]
      · funext i
        fin_cases i <;> simp [Action.apply, incCfg]
      · funext i
        fin_cases i <;> simp [Action.apply, incCfg]
        ring
      · simp [Action.apply, incCfg]
    rw [e, ih (by omega)]

/-! #### Specification of the increment machine -/

/-- **A run that halts gives a specification.** If from every admissible start the machine halts
within `t` steps on words satisfying the postcondition, with nothing emitted beforehand, it
transforms its tapes within time `t` and space `k (2 t + 1)`. -/
theorem transformsTapes_of_runFrom {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State}
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t : ℕ}
    (h : ∀ input ws, P input ws → ∃ n ws' e, n ≤ t ∧ Q input ws ws' e ∧
      tm.runFrom (wordsCfg input (some tm.q₀) ws []) n = wordsCfg input none ws' e) :
    MultiTapeTM.TransformsTapes tm P Q t (k * (2 * t + 1)) := by
  rw [MultiTapeTM.transformsTapes_iff_nil_output]
  intro input ws hP
  obtain ⟨n, ws', e, hn, hQ, hrun⟩ := h input ws hP
  obtain ⟨p, hh, hl, ht, hs⟩ := exists_runPath_of_runFrom tm
    (wordsCfg input (some tm.q₀) ws []) t (fun _ => rfl)
  refine ⟨ws', e, hQ, p, hh, ?_, ht, hs⟩
  rw [hl, MultiTapeTM.runFrom_eq_of_halt tm _ hn (by rw [hrun]; rfl), hrun]

theorem incr_run (a b out : List Bool) (hb : b.length ≤ 1) :
    ∃ n, n ≤ 2 * a.length + 2 ∧
      (Cslib.Turing.MultiTapeTM.stepWith incTr)^[n]
        (incCfg (input := input) (some .carry) a b 0 out) =
      incCfg none (incrList a).1 (if (incrList a).2 then [] else b) 0 out := by
  obtain ⟨n, z, hn, hz1, hz2, hrun⟩ := carry_run (input := input) a 0 b out hb
  simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_add] at hrun hz2
  obtain ⟨j, hj⟩ : ∃ j : ℕ, z = (j : ℤ) - 1 := ⟨(z + 1).toNat, by omega⟩
  refine ⟨j + 1 + n, by omega, ?_⟩
  rw [Function.iterate_add_apply, hrun, hj]
  exact back_run _ _ _ j (by simp; omega)

/-- **Unguarded increment.** Tape `0` holding `a` is incremented (least significant bit first);
tape `1`, holding at most one symbol, is emptied exactly on overflow. -/
theorem transformsTapes_incr (a : List Bool) :
    MultiTapeTM.TransformsTapes (incrTM false)
      (fun _ ws => ws 0 = a ∧ (ws 1).length ≤ 1)
      (fun _ ws ws' e => ws' = ![(incrList a).1, if (incrList a).2 then [] else ws 1] ∧ e = [])
      (2 * a.length + 2) (2 * (2 * (2 * a.length + 2) + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨h0, h1⟩ => ?_
  obtain ⟨n, hn, hrun⟩ := incr_run (input := input) a (ws 1) [] h1
  refine ⟨n, _, [], hn, ⟨rfl, rfl⟩, ?_⟩
  rw [show (incrTM false).q₀ = .carry from rfl,
    show incrTM false = MultiTapeTM.ofTr .carry incTr from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  have hws : ws = ![a, ws 1] := by funext i; fin_cases i <;> simp [h0]
  rw [hws, ← incCfg_zero, ← incCfg_zero]
  simpa using hrun

/-- **Guarded increment.** Tape `1` holds at most one symbol, which is erased; tape `0` holding
`a` is incremented (wrapping around on overflow) exactly when that symbol was `true`. -/
theorem transformsTapes_incrGuarded (a : List Bool) :
    MultiTapeTM.TransformsTapes (incrTM true)
      (fun _ ws => ws 0 = a ∧ (ws 1).length ≤ 1)
      (fun _ ws ws' e => ws' = ![if ws 1 = [true] then (incrList a).1 else a, []] ∧ e = [])
      (2 * a.length + 3) (2 * (2 * (2 * a.length + 3) + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨h0, h1⟩ => ?_
  have hws : ws = ![a, ws 1] := by funext i; fin_cases i <;> simp [h0]
  rw [show (incrTM true).q₀ = .start from rfl,
    show incrTM true = MultiTapeTM.ofTr .start incTr from rfl]
  simp only [Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  rw [hws, ← incCfg_zero]
  -- the first step reads and erases the guard
  have hstep (q : Option IncState) : Cslib.Turing.MultiTapeTM.stepWith incTr
      (incCfg (input := input) (some .start) a (ws 1) 0 []) = incCfg q a [] 0 [] ↔
      q = if ws 1 = [true] then some .carry else none := by
    rw [step_incCfg]
    have hg : (tapeOfList (ws 1) 0 = some true) ↔ ws 1 = [true] := by
      rw [tapeOfList_zero]
      rcases hw : ws 1 with _ | ⟨x, _ | ⟨y, l⟩⟩
      · simp
      · simp
      · simp at h1 ⊢; rw [hw] at h1; simp at h1
    simp only [incTr, incAct, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor
    · intro h
      have := congrArg Cfg.state h
      simp only [Action.apply, incCfg] at this
      rw [← this]
      simp only [hg]
    · rintro rfl
      refine Cfg.ext ?_ rfl ?_ ?_ rfl
      · simp [Action.apply, incCfg, hg]
      · funext i
        fin_cases i
        · simp [Action.apply, incCfg]
        · simp [Action.apply, incCfg, tapeOfList_update_none_zero _ h1]
      · funext i
        fin_cases i <;> simp [Action.apply, incCfg]
  by_cases hc : ws 1 = [true]
  · obtain ⟨n, hn, hrun⟩ := incr_run (input := input) a [] [] (by simp)
    refine ⟨n + 1, _, [], by omega, ⟨rfl, rfl⟩, ?_⟩
    rw [Function.iterate_succ_apply, (hstep (some .carry)).mpr (by simp [hc]), hrun,
      incCfg_zero]
    congr 1
    funext i
    fin_cases i <;> simp [hc]
  · refine ⟨1, _, [], by omega, ⟨rfl, rfl⟩, ?_⟩
    rw [Function.iterate_one, (hstep none).mpr (by simp [hc]), incCfg_zero]
    congr 1
    funext i
    fin_cases i <;> simp [hc]

end

end Cslib.Complexity.Counting
