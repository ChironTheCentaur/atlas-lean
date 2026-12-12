/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingRound

/-!
# Setting up the counters, and reading off the verdict

* `initTM`: from a word of length `m` on tape `U`, writes `m` symbols `false` on `CNT` (the
  counter of random strings), the word `accInit m` on `ACC` (the tally, started at
  `2 ^ (m - 1) - 1` so that its top bit ends up as the verdict), and `[true]` on `FLAG` and `ORG`.
* `verdictTM`: emits the last symbol of the word on its tape.
-/

@[expose] public section

namespace Cslib.Complexity.Counting

open _root_.Turing

noncomputable section

/-! ### Initialisation -/

/-- The start value of the tally: `m - 1` symbols `true` followed by two `false` (just `[false]`
when `m = 0`), least significant bit first. -/
def accInit (m : ℕ) : List Bool := (List.replicate m true ++ [false]).set (m - 1) false

/-- The control states of `initTM`. -/
inductive IState
  /-- Write the marks on `FLAG` and `ORG`. -/
  | st
  /-- Copy `U` onto `CNT` and `ACC`. -/
  | copy
  /-- Clear the last copied cell of `ACC`. -/
  | fix
  /-- Walk back. -/
  | rew
deriving DecidableEq

instance : Fintype IState where
  elems := {.st, .copy, .fix, .rew}
  complete := fun q => by cases q <;> simp

/-- An action of `initTM`: tapes `U`, `CNT`, `ACC` move by `d`; it writes `wc` on `CNT`, `wa` on
`ACC` and `wm` on `FLAG` and `ORG`. -/
def iAct (d : SignType) (wc wa wm : Option (Option Bool)) (q : Option IState) :
    Action 5 Bool IState :=
  ⟨0, ![(none, d), (wc, d), (wa, d), (wm, 0), (wm, 0)], none, q⟩

/-- The transition function of `initTM`. -/
def iTr : IState → Option Bool → (Fin 5 → Option Bool) → Action 5 Bool IState
  | .st, _, _ => iAct 0 none none (some (some true)) (some .copy)
  | .copy, _, r => match r 0 with
    | some _ => iAct 1 (some (some false)) (some (some true)) none (some .copy)
    | none => iAct (-1) none (some (some false)) none (some .fix)
  | .fix, _, r => match r 2 with
    | some _ => iAct 0 none (some (some false)) none (some .rew)
    | none => iAct 0 none none none (some .rew)
  | .rew, _, r => match r 0 with
    | some _ => iAct (-1) none none none (some .rew)
    | none => iAct 1 none none none none

/-- **Initialisation** on the tapes `U, CNT, ACC, FLAG, ORG`. -/
def initTM : MultiTapeTM 5 Bool IState := MultiTapeTM.ofTr .st iTr

variable {input : List Bool} (U : List Bool)

/-- A configuration of `initTM`. -/
def iCfg (q : Option IState) (g : ℤ) (C A F : List Bool) : Cfg 5 Bool IState input :=
  ⟨q, ⟨1, by omega⟩, ![tapeOfList U, tapeOfList C, tapeOfList A, tapeOfList F, tapeOfList F],
    ![g, g, g, 0, 0], []⟩

theorem iCfg_syms (q : Option IState) (g : ℤ) (C A F : List Bool) :
    (iCfg (input := input) U q g C A F).workTapeSymbols =
      ![tapeOfList U g, tapeOfList C g, tapeOfList A g, tapeOfList F 0, tapeOfList F 0] := by
  funext i; fin_cases i <;> rfl

theorem iAct_apply (d : SignType) (wc wa wm : Option (Option Bool)) (q' q : Option IState)
    (g : ℤ) (C A F : List Bool) :
    (iAct d wc wa wm q').apply (iCfg (input := input) U q g C A F) =
      ⟨q', ⟨1, by omega⟩, ![tapeOfList U, upd (tapeOfList C) g wc, upd (tapeOfList A) g wa,
        upd (tapeOfList F) 0 wm, upd (tapeOfList F) 0 wm], ![g + d, g + d, g + d, 0, 0], []⟩ := by
  refine Cfg.ext rfl (by simp [Action.apply, iAct, iCfg]) ?_ ?_ (by simp [Action.apply, iAct, iCfg])
  · funext i
    fin_cases i <;> cases wc <;> cases wa <;> cases wm <;> simp [Action.apply, iAct, iCfg, upd]
  · funext i
    fin_cases i <;> simp [Action.apply, iAct, iCfg]

/-! #### Runs of `initTM` -/

theorem step_st :
    Cslib.Turing.MultiTapeTM.stepWith iTr (iCfg (input := input) U (some .st) 0 [] [] []) =
      iCfg U (some .copy) 0 [] [] [true] := by
  rw [stepWith_of_state _ _ rfl]
  simp only [iTr]
  rw [iAct_apply]
  unfold iCfg
  have hT : Function.update (fun _ => none) (0 : ℤ) (some true) = tapeOfList [true] := by
    simpa using (tapeOfList_append_single ([] : List Bool) true).symm
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> fin_cases x <;> simp [upd, hT]

theorem step_copy (i : ℕ) (hi : i < U.length) :
    Cslib.Turing.MultiTapeTM.stepWith iTr (iCfg (input := input) U (some .copy) i
      (List.replicate i false) (List.replicate i true) [true]) =
      iCfg U (some .copy) (i + 1 : ℕ) (List.replicate (i + 1) false)
        (List.replicate (i + 1) true) [true] := by
  rw [stepWith_of_state _ _ rfl, iCfg_syms]
  have hU : tapeOfList U (i : ℤ) = some U[i] := by simp [hi]
  simp only [iTr, Matrix.cons_val_zero, hU]
  rw [iAct_apply]
  unfold iCfg
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> fin_cases x <;>
    simp [upd, tapeOfList_replicate_succ]

theorem step_copy_end :
    Cslib.Turing.MultiTapeTM.stepWith iTr (iCfg (input := input) U (some .copy) U.length
      (List.replicate U.length false) (List.replicate U.length true) [true]) =
      iCfg U (some .fix) ((U.length : ℤ) - 1) (List.replicate U.length false)
        (List.replicate U.length true ++ [false]) [true] := by
  rw [stepWith_of_state _ _ rfl, iCfg_syms]
  have hU : tapeOfList U (U.length : ℤ) = none := by simp
  simp only [iTr, Matrix.cons_val_zero, hU]
  rw [iAct_apply]
  unfold iCfg
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> fin_cases x <;>
    simp [upd, tapeOfList_append_single, sub_eq_add_neg]

theorem step_fix (C : List Bool) :
    Cslib.Turing.MultiTapeTM.stepWith iTr (iCfg (input := input) U (some .fix)
      ((U.length : ℤ) - 1) C (List.replicate U.length true ++ [false]) [true]) =
      iCfg U (some .rew) ((U.length : ℤ) - 1) C (accInit U.length) [true] := by
  rw [stepWith_of_state _ _ rfl, iCfg_syms]
  rcases Nat.eq_zero_or_pos U.length with h0 | hpos
  · have hA : tapeOfList (List.replicate U.length true ++ [false]) ((U.length : ℤ) - 1) = none :=
      by rw [h0]; rfl
    simp only [iTr, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hA]
    rw [iAct_apply]
    unfold iCfg
    have hacc : List.replicate U.length true ++ [false] = accInit U.length := by
      rw [h0]; rfl
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> fin_cases x <;> simp [upd, hacc]
  · have hc : ((U.length : ℤ) - 1) = ((U.length - 1 : ℕ) : ℤ) := by omega
    have hA : tapeOfList (List.replicate U.length true ++ [false]) ((U.length : ℤ) - 1) =
        some true := by
      rw [hc, tapeOfList_ofNat, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate, ite_eq_left (by omega)]
    simp only [iTr, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hA]
    rw [iAct_apply]
    unfold iCfg
    have hset : Function.update (tapeOfList (List.replicate U.length true ++ [false]))
        ((U.length : ℤ) - 1) (some false) = tapeOfList (accInit U.length) := by
      rw [hc, tapeOfList_update_set _ _ _ (by simp)]; rfl
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> fin_cases x <;> simp [upd, hset]

theorem step_rew (C A : List Bool) (j : ℕ) (hj : j < U.length) :
    Cslib.Turing.MultiTapeTM.stepWith iTr (iCfg (input := input) U (some .rew)
      ((j + 1 : ℕ) - 1 : ℤ) C A [true]) = iCfg U (some .rew) ((j : ℕ) - 1 : ℤ) C A [true] := by
  rw [stepWith_of_state _ _ rfl, iCfg_syms]
  have hU : tapeOfList U (((j + 1 : ℕ) : ℤ) - 1) = some U[j] := by
    rw [show (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) by omega]; simp [hj]
  simp only [iTr, Matrix.cons_val_zero, hU]
  rw [iAct_apply]
  unfold iCfg
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> fin_cases x <;> simp [upd] <;> omega

theorem step_rew_end (C A : List Bool) :
    Cslib.Turing.MultiTapeTM.stepWith iTr (iCfg (input := input) U (some .rew)
      ((0 : ℕ) - 1 : ℤ) C A [true]) = iCfg U none 0 C A [true] := by
  rw [stepWith_of_state _ _ rfl, iCfg_syms]
  have hU : tapeOfList U (((0 : ℕ) : ℤ) - 1) = none := rfl
  simp only [iTr, Matrix.cons_val_zero, hU]
  rw [iAct_apply]
  unfold iCfg
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> fin_cases x <;> simp [upd]

theorem iterate_copy (i : ℕ) (hi : i ≤ U.length) :
    (Cslib.Turing.MultiTapeTM.stepWith iTr)^[i] (iCfg (input := input) U (some .copy) (0 : ℕ)
      [] [] [true]) =
      iCfg U (some .copy) (i : ℕ) (List.replicate i false) (List.replicate i true) [true] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih (by omega), step_copy U i (by omega)]

theorem iterate_rew (C A : List Bool) (j : ℕ) (hj : j ≤ U.length) :
    (Cslib.Turing.MultiTapeTM.stepWith iTr)^[j] (iCfg (input := input) U (some .rew)
      ((U.length : ℕ) - 1 : ℤ) C A [true]) =
      iCfg U (some .rew) ((U.length - j : ℕ) - 1 : ℤ) C A [true] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := step_rew (input := input) U C A (U.length - (j + 1)) (by omega)
    rw [show U.length - (j + 1) + 1 = U.length - j by omega] at h
    exact h

theorem iCfg_zero (q : Option IState) (C A F : List Bool) :
    iCfg (input := input) U q 0 C A F = wordsCfg input q ![U, C, A, F, F] [] := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl

/-- The whole run of `initTM`: `2 m + 4` steps. -/
theorem init_run :
    (Cslib.Turing.MultiTapeTM.stepWith iTr)^[2 * U.length + 4]
      (iCfg (input := input) U (some .st) 0 [] [] []) =
      iCfg U none 0 (List.replicate U.length false) (accInit U.length) [true] := by
  rw [show 2 * U.length + 4 = (1 + U.length + 1 + 1 + U.length) + 1 by omega,
    Function.iterate_add_apply, Function.iterate_one, step_st,
    show (iCfg (input := input) U (some .copy) 0 [] [] [true]) =
      iCfg U (some .copy) ((0 : ℕ) : ℤ) [] [] [true] from rfl,
    Function.iterate_add_apply _ _ U.length, iterate_copy U _ le_rfl,
    Function.iterate_add_apply, Function.iterate_one, step_copy_end,
    Function.iterate_add_apply, Function.iterate_one, step_fix,
    Function.iterate_add_apply, iterate_rew U _ _ _ le_rfl, Nat.sub_self, Function.iterate_one,
    step_rew_end]

/-- **Initialisation.** On tapes `U, CNT, ACC, FLAG, ORG`, with `U` holding a word of length `m`
and the other four tapes blank, `initTM` writes `m` symbols `false` on `CNT`, `accInit m` on
`ACC` and `[true]` on `FLAG` and `ORG`. -/
theorem transformsTapes_init (m : ℕ) :
    MultiTapeTM.TransformsTapes initTM
      (fun _ ws => (ws 0).length = m ∧ ws 1 = [] ∧ ws 2 = [] ∧ ws 3 = [] ∧ ws 4 = [])
      (fun _ ws ws' e =>
        ws' = ![ws 0, List.replicate m false, accInit m, [true], [true]] ∧ e = [])
      (2 * m + 4) (5 * (2 * (2 * m + 4) + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨hm, h1, h2, h3, h4⟩ => ?_
  refine ⟨2 * m + 4, _, [], le_rfl, ⟨rfl, rfl⟩, ?_⟩
  have hws : ws = ![ws 0, [], [], [], []] := by
    funext i; fin_cases i <;> simp [h1, h2, h3, h4]
  rw [show initTM.q₀ = .st from rfl, show initTM = MultiTapeTM.ofTr .st iTr from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr, hws, ← iCfg_zero, ← iCfg_zero, ← hm]
  simpa using init_run (input := input) (ws 0)

/-! ### The verdict -/

/-- The control states of `verdictTM`. -/
inductive VState
  /-- Walk to the end of the word. -/
  | walk
  /-- Emit the symbol under the head. -/
  | emit
  /-- Walk back. -/
  | rew
deriving DecidableEq

instance : Fintype VState where
  elems := {.walk, .emit, .rew}
  complete := fun q => by cases q <;> simp

/-- An action of `verdictTM`. -/
def vAct (d : SignType) (o : Option Bool) (q : Option VState) : Action 1 Bool VState :=
  ⟨0, ![(none, d)], o, q⟩

/-- The transition function of `verdictTM`. -/
def vTr : VState → Option Bool → (Fin 1 → Option Bool) → Action 1 Bool VState
  | .walk, _, r => match r 0 with
    | some _ => vAct 1 none (some .walk)
    | none => vAct (-1) none (some .emit)
  | .emit, _, r => match r 0 with
    | some b => vAct (-1) (some b) (some .rew)
    | none => vAct 1 none none
  | .rew, _, r => match r 0 with
    | some _ => vAct (-1) none (some .rew)
    | none => vAct 1 none none

/-- **The verdict machine**: emits the last symbol of the word on its only tape. -/
def verdictTM : MultiTapeTM 1 Bool VState := MultiTapeTM.ofTr .walk vTr

variable (w : List Bool)

/-- A configuration of `verdictTM`. -/
def vCfg (q : Option VState) (g : ℤ) (o : List Bool) : Cfg 1 Bool VState input :=
  ⟨q, ⟨1, by omega⟩, ![tapeOfList w], ![g], o⟩

theorem vAct_apply (d : SignType) (o : Option Bool) (q' q : Option VState) (g : ℤ)
    (out : List Bool) :
    (vAct d o q').apply (vCfg (input := input) w q g out) = vCfg w q' (g + d) (out ++ o.toList) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl

theorem vCfg_syms (q : Option VState) (g : ℤ) (o : List Bool) :
    (vCfg (input := input) w q g o).workTapeSymbols = ![tapeOfList w g] := by
  funext i; fin_cases i; rfl

theorem step_walk (i : ℕ) (hi : i < w.length) :
    Cslib.Turing.MultiTapeTM.stepWith vTr (vCfg (input := input) w (some .walk) i []) =
      vCfg w (some .walk) (i + 1 : ℕ) [] := by
  rw [stepWith_of_state _ _ rfl, vCfg_syms]
  have h : tapeOfList w (i : ℤ) = some w[i] := by simp [hi]
  simp only [vTr, Matrix.cons_val_zero, h]
  rw [vAct_apply]; simp

theorem step_walk_end :
    Cslib.Turing.MultiTapeTM.stepWith vTr (vCfg (input := input) w (some .walk) w.length []) =
      vCfg w (some .emit) ((w.length : ℤ) - 1) [] := by
  rw [stepWith_of_state _ _ rfl, vCfg_syms]
  have h : tapeOfList w (w.length : ℤ) = none := by simp
  simp only [vTr, Matrix.cons_val_zero, h]
  rw [vAct_apply]; simp [sub_eq_add_neg]

theorem step_emit (hw : w ≠ []) :
    Cslib.Turing.MultiTapeTM.stepWith vTr (vCfg (input := input) w (some .emit)
      ((w.length : ℤ) - 1) []) =
      vCfg w (some .rew) (((w.length - 1 : ℕ) : ℤ) - 1) [w.getLast hw] := by
  rw [stepWith_of_state _ _ rfl, vCfg_syms]
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  have h : tapeOfList w ((w.length : ℤ) - 1) = some (w.getLast hw) := by
    rw [show (w.length : ℤ) - 1 = ((w.length - 1 : ℕ) : ℤ) by omega, tapeOfList_ofNat,
      List.getLast_eq_getElem, List.getElem?_eq_getElem (by omega)]
  simp only [vTr, Matrix.cons_val_zero, h]
  rw [vAct_apply]
  simp only [List.nil_append, Option.toList_some]
  congr 1; simp; omega

theorem step_vrew (o : List Bool) (j : ℕ) (hj : j < w.length) :
    Cslib.Turing.MultiTapeTM.stepWith vTr (vCfg (input := input) w (some .rew)
      ((j + 1 : ℕ) - 1 : ℤ) o) = vCfg w (some .rew) ((j : ℕ) - 1 : ℤ) o := by
  rw [stepWith_of_state _ _ rfl, vCfg_syms]
  have h : tapeOfList w (((j + 1 : ℕ) : ℤ) - 1) = some w[j] := by
    rw [show (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) by omega]; simp [hj]
  simp only [vTr, Matrix.cons_val_zero, h]
  rw [vAct_apply]
  simp only [List.append_nil, Option.toList_none]
  congr 1; simp; omega

theorem step_vrew_end (o : List Bool) :
    Cslib.Turing.MultiTapeTM.stepWith vTr (vCfg (input := input) w (some .rew)
      ((0 : ℕ) - 1 : ℤ) o) = vCfg w none 0 o := by
  rw [stepWith_of_state _ _ rfl, vCfg_syms]
  have h : tapeOfList w (((0 : ℕ) : ℤ) - 1) = none := rfl
  simp only [vTr, Matrix.cons_val_zero, h]
  rw [vAct_apply]
  simp only [List.append_nil, Option.toList_none]
  congr 1

theorem iterate_walk (i : ℕ) (hi : i ≤ w.length) :
    (Cslib.Turing.MultiTapeTM.stepWith vTr)^[i] (vCfg (input := input) w (some .walk) (0 : ℕ) []) =
      vCfg w (some .walk) (i : ℕ) [] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih (by omega), step_walk w i (by omega)]

theorem iterate_vrew (o : List Bool) (n j : ℕ) (hn : n ≤ w.length) (hj : j ≤ n) :
    (Cslib.Turing.MultiTapeTM.stepWith vTr)^[j] (vCfg (input := input) w (some .rew)
      ((n : ℕ) - 1 : ℤ) o) = vCfg w (some .rew) ((n - j : ℕ) - 1 : ℤ) o := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := step_vrew (input := input) w o (n - (j + 1)) (by omega)
    rw [show n - (j + 1) + 1 = n - j by omega] at h
    exact h

theorem verdict_run (hw : w ≠ []) :
    (Cslib.Turing.MultiTapeTM.stepWith vTr)^[2 * w.length + 2]
      (vCfg (input := input) w (some .walk) 0 []) = vCfg w none 0 [w.getLast hw] := by
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  rw [show 2 * w.length + 2 = (1 + (w.length - 1) + 1 + 1 + w.length) by omega,
    Function.iterate_add_apply _ _ w.length,
    show (vCfg (input := input) w (some .walk) 0 []) = vCfg w (some .walk) ((0 : ℕ) : ℤ) [] from rfl,
    iterate_walk w _ le_rfl, Function.iterate_add_apply, Function.iterate_one, step_walk_end,
    Function.iterate_add_apply, Function.iterate_one, step_emit w hw,
    Function.iterate_add_apply, iterate_vrew w _ _ _ (by omega) le_rfl, Nat.sub_self,
    Function.iterate_one, step_vrew_end]

/-- **The verdict.** `verdictTM` emits the last symbol of the nonempty word on its tape and leaves
the tape as it was. -/
theorem transformsTapes_verdict (n : ℕ) :
    MultiTapeTM.TransformsTapes verdictTM
      (fun _ ws => (ws 0).length = n + 1)
      (fun _ ws ws' e => ws' = ws ∧ e = ((ws 0).getLast?).toList)
      (2 * n + 4) (1 * (2 * (2 * n + 4) + 1)) := by
  refine transformsTapes_of_runFrom fun input ws hn => ?_
  have hw : ws 0 ≠ [] := by intro h; rw [h] at hn; simp at hn
  refine ⟨2 * (ws 0).length + 2, ws, [(ws 0).getLast hw], by omega,
    ⟨rfl, by rw [List.getLast?_eq_some_getLast hw]; rfl⟩, ?_⟩
  have hv (q : Option VState) (o : List Bool) :
      vCfg (input := input) (ws 0) q 0 o = wordsCfg input q ws o := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  rw [show verdictTM.q₀ = .walk from rfl, show verdictTM = MultiTapeTM.ofTr .walk vTr from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr, ← hv, ← hv]
  exact verdict_run (ws 0) hw

end

end Cslib.Complexity.Counting
