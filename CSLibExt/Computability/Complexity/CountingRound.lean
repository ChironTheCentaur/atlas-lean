/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingHorner

/-!
# One round of the counting machine: run a single-tape decider on `(x, r)`

`roundTM tm ι` has the tapes `CNT` (a word `r`), `ANS` (empty), `SIDE` (empty), `ORG` (the word
`[true]`, a permanent mark at cell `0`) and one tape per symbol of the single-tape machine `tm`
(empty). On the input `x` it

1. writes `(bitEncode (x, r)).map ι` one-hot on the symbol tapes and walks back to the mark;
2. runs `tm` step for step (as in `SingleTapeToMultiTape`), marking every visited cell on `SIDE`;
3. once `tm` halts on the one-cell tape `ι b`, writes `b` on `ANS` and erases the cell;
4. walks to the left end of the marks, erases them going right, and walks back to the mark.

So it leaves `CNT` and `ORG` as they were, `ANS` holding `[b]` and every other tape empty
(`transformsTapes_round`).
-/

@[expose] public section

namespace Cslib.Complexity.Counting

open _root_.Turing
open Cslib.Turing (BiTape SingleTapeTM)
open Cslib.Complexity.OneHot

noncomputable section

/-! ### Tapes, actions and configurations -/

section Layout

variable {N : ℕ}

/-- The counter tape `CNT`. -/
def iC : Fin (4 + N) := Fin.castAdd N 0
/-- The answer tape `ANS`. -/
def iA : Fin (4 + N) := Fin.castAdd N 1
/-- The tape `SIDE` of visited cells. -/
def iS : Fin (4 + N) := Fin.castAdd N 2
/-- The origin tape `ORG`. -/
def iO : Fin (4 + N) := Fin.castAdd N 3
/-- The symbol tape `j`. -/
def iSim (j : Fin N) : Fin (4 + N) := Fin.natAdd 4 j

/-- Writing an optional symbol. -/
def upd (t : ℤ → Option Bool) (z : ℤ) : Option (Option Bool) → ℤ → Option Bool
  | none => t
  | some s => Function.update t z s

/-- The tapes of the round machine. -/
def rTapes (cntT ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) :
    Fin (4 + N) → ℤ → Option Bool :=
  Fin.append ![cntT, ansT, side, tapeOfList [true]] sims

/-- The heads of the round machine: `CNT` at `zC`, `ANS` at `0`, every other head at `g`. -/
def rHeads (zC g : ℤ) : Fin (4 + N) → ℤ := Fin.append ![zC, 0, g, g] (fun _ => g)

/-- An action of the round machine: the input head moves by `di`, the `CNT` head by `dc`, all of
`SIDE`, `ORG` and the symbol tapes by `dg`; it writes `wa` on `ANS`, `ws` on `SIDE` and `wsim` on
the symbol tapes. -/
def rAct {St : Type} (di dc dg : SignType) (wa ws : Option (Option Bool))
    (wsim : Fin N → Option (Option Bool)) (q : Option St) : Action (4 + N) Bool St :=
  ⟨di, Fin.append ![(none, dc), (wa, 0), (ws, dg), (none, dg)] (fun j => (wsim j, dg)), none, q⟩

variable {St : Type} {input : List Bool} (r : List Bool)

/-- A configuration of the round machine. -/
def rCfg (q : Option St) (ip : Fin (input.length + 2)) (zC g : ℤ) (ansT side : ℤ → Option Bool)
    (sims : Fin N → ℤ → Option Bool) : Cfg (4 + N) Bool St input :=
  ⟨q, ip, rTapes (tapeOfList r) ansT side sims, rHeads zC g, []⟩

theorem rAct_apply (di dc dg : SignType) (wa ws : Option (Option Bool))
    (wsim : Fin N → Option (Option Bool)) (q' q : Option St) (ip : Fin (input.length + 2))
    (zC g : ℤ) (ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) :
    (rAct di dc dg wa ws wsim q').apply (rCfg r q ip zC g ansT side sims) =
      rCfg r q' (moveInputPos ip di) (zC + dc) (g + dg) (upd ansT 0 wa) (upd side g ws)
        (fun j => upd (sims j) g (wsim j)) := by
  refine Cfg.ext rfl rfl ?_ ?_ (by simp [Action.apply, rAct, rCfg])
  · funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · fin_cases i <;> cases wa <;> cases ws <;> simp [Action.apply, rAct, rCfg, rTapes, rHeads, upd]
    · simp only [Action.apply, rAct, rCfg, rTapes, rHeads, Fin.append_right]
      cases wsim j <;> rfl
  · funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · fin_cases i <;> simp [Action.apply, rAct, rCfg, rHeads]
    · simp [Action.apply, rAct, rCfg, rHeads]

@[simp] theorem rCfg_syms_C (q : Option St) (ip : Fin (input.length + 2)) (zC g : ℤ)
    (ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) :
    (rCfg r q ip zC g ansT side sims).workTapeSymbols iC = tapeOfList r zC := by
  simp [Cfg.workTapeSymbols, rCfg, rTapes, rHeads, iC]

@[simp] theorem rCfg_syms_S (q : Option St) (ip : Fin (input.length + 2)) (zC g : ℤ)
    (ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) :
    (rCfg r q ip zC g ansT side sims).workTapeSymbols iS = side g := by
  simp [Cfg.workTapeSymbols, rCfg, rTapes, rHeads, iS]

@[simp] theorem rCfg_syms_O (q : Option St) (ip : Fin (input.length + 2)) (zC g : ℤ)
    (ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) :
    (rCfg r q ip zC g ansT side sims).workTapeSymbols iO = tapeOfList [true] g := by
  simp [Cfg.workTapeSymbols, rCfg, rTapes, rHeads, iO]

@[simp] theorem rCfg_syms_sim (q : Option St) (ip : Fin (input.length + 2)) (zC g : ℤ)
    (ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) (j : Fin N) :
    (rCfg r q ip zC g ansT side sims).workTapeSymbols (iSim j) = sims j g := by
  simp [Cfg.workTapeSymbols, rCfg, rTapes, rHeads, iSim]

@[simp] theorem rCfg_state (q : Option St) (ip : Fin (input.length + 2)) (zC g : ℤ)
    (ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) :
    (rCfg r q ip zC g ansT side sims).state = q := rfl

theorem rCfg_input (q : Option St) (ip : ℕ) (hip : ip < input.length + 2) (zC g : ℤ)
    (ansT side : ℤ → Option Bool) (sims : Fin N → ℤ → Option Bool) :
    (rCfg r q ⟨ip, hip⟩ zC g ansT side sims).inputSymbol =
      if h : 1 ≤ ip ∧ ip ≤ input.length then some input[ip - 1] else none := by
  split_ifs with h
  · exact _root_.Turing.inputSymbolInner (ip - 1) (by simp [rCfg]; omega) (by omega)
  · exact _root_.Turing.inputSymbol_eq_none_of_boundary (by simp [rCfg]; omega)

end Layout

/-! ### The machine -/

/-- The cells written for one bit of `x`: `bitEncode` writes `true, b, false` for it, and the
pair encoding delimits each of these three bits with a `true`. -/
def pat6 (b : Bool) : List Bool := [true, true, true, b, true, false]

/-- The cells written for one bit of `r`. -/
def pat3 (b : Bool) : List Bool := [true, b, false]

/-- The control states of the round machine. -/
inductive RState (S : Type)
  /-- Write cell `k` of the block of the current bit of `x`. -/
  | xw (k : Fin 6)
  /-- Walk the input head back. -/
  | rewIn
  /-- Write cell `k` of the block of the current bit of `r`. -/
  | rb (k : Fin 3)
  /-- Walk the `CNT` head back. -/
  | rewC
  /-- Walk the group of heads back to the origin mark. -/
  | rewG
  /-- Simulate the single-tape machine in state `q`. -/
  | sim (q : S)
  /-- Record the answer and erase the answer cell. -/
  | out
  /-- Walk to the left end of the marks. -/
  | goL
  /-- Erase the marks, going right. -/
  | era
  /-- Walk back to the origin mark. -/
  | home
deriving DecidableEq, Fintype

variable {Symbol : Type} [Fintype Symbol] [Inhabited Symbol] (tm : SingleTapeTM Symbol)
  (ι : Bool → Symbol)

/-- The symbol tapes holding a word one-hot. -/
def simT (w : List Symbol) : Fin (ntapes Symbol) → ℤ → Option Bool :=
  fun j z => oneHot (tapeOfList w z) j

/-- Writing a symbol on every symbol tape. -/
def wSym (s : Symbol) : Fin (ntapes Symbol) → Option (Option Bool) :=
  fun j => some (oneHot (some s) j)

/-- The transition function of the round machine. -/
def rTr : RState tm.State → Option Bool → (Fin (4 + ntapes Symbol) → Option Bool) →
    Action (4 + ntapes Symbol) Bool (RState tm.State)
  | .xw k, some b, _ => rAct (if (k : ℕ) = 5 then 1 else 0) 0 1 none none
      (wSym (ι ((pat6 b).getD k false)))
      (some (if h : (k : ℕ) < 5 then .xw ⟨k + 1, by omega⟩ else .xw 0))
  | .xw _, none, _ => rAct (-1) 0 1 none none (wSym (ι false)) (some .rewIn)
  | .rewIn, some _, _ => rAct (-1) 0 0 none none (fun _ => none) (some .rewIn)
  | .rewIn, none, _ => rAct 1 0 0 none none (fun _ => none) (some (.rb 0))
  | .rb k, _, r => match r iC with
    | some b => rAct 0 (if (k : ℕ) = 2 then 1 else 0) 1 none none
        (wSym (ι ((pat3 b).getD k false)))
        (some (if h : (k : ℕ) < 2 then .rb ⟨k + 1, by omega⟩ else .rb 0))
    | none => rAct 0 (-1) 0 none none (fun _ => none) (some .rewC)
  | .rewC, _, r => match r iC with
    | some _ => rAct 0 (-1) 0 none none (fun _ => none) (some .rewC)
    | none => rAct 0 1 0 none none (fun _ => none) (some .rewG)
  | .rewG, _, r => match r iO with
    | none => rAct 0 0 (-1) none none (fun _ => none) (some .rewG)
    | some _ => rAct 0 0 0 none none (fun _ => none) (some (.sim tm.q₀))
  | .sim q, _, r =>
    rAct 0 0 (dirSign (tm.tr q (decode fun j => r (iSim j))).1.movement) none (some (some true))
      (fun j => some (oneHot (tm.tr q (decode fun j => r (iSim j))).1.symbol j))
      (some (match (tm.tr q (decode fun j => r (iSim j))).2 with
        | some q' => .sim q'
        | none => .out))
  | .out, _, r => rAct 0 0 0 (some (some (outBit ι fun j => r (iSim j)))) (some (some true))
      (fun _ => some none) (some .goL)
  | .goL, _, r => match r iS with
    | some _ => rAct 0 0 (-1) none none (fun _ => none) (some .goL)
    | none => rAct 0 0 1 none none (fun _ => none) (some .era)
  | .era, _, r => match r iS with
    | some _ => rAct 0 0 1 none (some none) (fun _ => none) (some .era)
    | none => rAct 0 0 (-1) none none (fun _ => none) (some .home)
  | .home, _, r => match r iO with
    | none => rAct 0 0 (-1) none none (fun _ => none) (some .home)
    | some _ => rAct 0 0 0 none none (fun _ => none) none

/-- **The round machine** of the single-tape machine `tm`, reading bits through `ι`. -/
def roundTM : MultiTapeTM (4 + ntapes Symbol) Bool (RState tm.State) :=
  MultiTapeTM.ofTr (.xw 0) (rTr tm ι)

/-! ### Writing the encoding of `(x, r)` -/

variable {tm ι} {input : List Bool} (r : List Bool)

omit [Inhabited Symbol] in
theorem simT_append (w : List Symbol) (s : Symbol) :
    (fun j => upd (simT w j) (w.length : ℤ) (wSym s j)) = simT (w ++ [s]) := by
  funext j z
  simp only [upd, wSym, simT, tapeOfList_append_single]
  rcases eq_or_ne z w.length with rfl | hz
  · simp
  · simp [simT, Function.update_of_ne hz]

/-- The cells written once `i` bits of `x` and `k` cells of the next block are done. -/
def wx (x : List Bool) (i k : ℕ) : List Bool :=
  ((x.take i).map pat6).flatten ++ (pat6 (x.getD i false)).take k

theorem wx_succ_k (x : List Bool) (i k : ℕ) (hk : k < 6) :
    wx x i (k + 1) = wx x i k ++ [(pat6 (x.getD i false)).getD k false] := by
  unfold wx
  rw [List.append_assoc]
  congr 1
  interval_cases k <;> cases x.getD i false <;> rfl

theorem wx_six (x : List Bool) (i : ℕ) (hi : i < x.length) : wx x i 6 = wx x (i + 1) 0 := by
  simp only [wx, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.take_zero, List.append_nil, List.getD_eq_getElem _ _ hi]
  rfl

theorem length_wx (x : List Bool) (i k : ℕ) (hi : i ≤ x.length) (hk : k ≤ 6) :
    (wx x i k).length = 6 * i + k := by
  unfold wx
  simp [pat6, List.length_flatten, Function.comp_def, Nat.min_eq_left hi]
  omega

/-- Writing cell `k` of the block of bit `i` of `x`. -/
def xCfg (i k : ℕ) (hi : i ≤ input.length) (hk : k < 6) :
    Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some (.xw ⟨k, hk⟩)) ⟨i + 1, by omega⟩ 0 ((wx input i k).length)
    (fun _ => none) (fun _ => none) (simT ((wx input i k).map ι))

theorem upd_none_fun (t : ℤ → Option Bool) (z : ℤ) : upd t z none = t := rfl

theorem step_xw (i k : ℕ) (hi : i < input.length) (hk : k < 5) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (xCfg (tm := tm) (ι := ι) r i k hi.le (by omega)) =
      xCfg (tm := tm) (ι := ι) r i (k + 1) hi.le (by omega) := by
  unfold xCfg
  rw [stepWith_of_state _ _ rfl, rCfg_input, dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [rTr, show (k : ℕ) ≠ 5 by omega, ↓reduceIte, hk, dite_true, Nat.add_sub_cancel]
  rw [rAct_apply]
  have hw := simT_append ((wx input i k).map ι)
    (ι ((pat6 input[i]).getD k false))
  simp only [List.length_map] at hw
  rw [hw]
  congr 1
  · simp
  · simp [wx_succ_k input i k (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
  · simp [wx_succ_k input i k (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem step_xw5 (i : ℕ) (hi : i < input.length) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (xCfg (tm := tm) (ι := ι) r i 5 hi.le (by omega)) =
      xCfg (tm := tm) (ι := ι) r (i + 1) 0 hi (by omega) := by
  unfold xCfg
  rw [stepWith_of_state _ _ rfl, rCfg_input, dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [rTr, ↓reduceIte, lt_irrefl, dite_false, Nat.add_sub_cancel]
  rw [rAct_apply]
  have hw := simT_append ((wx input i 5).map ι) (ι ((pat6 input[i]).getD 5 false))
  simp only [List.length_map] at hw
  rw [hw]
  have e : wx input (i + 1) 0 = wx input i 5 ++ [(pat6 input[i]).getD 5 false] := by
    rw [← wx_six input i hi, wx_succ_k input i 5 (by omega), List.getD_eq_getElem _ _ hi]
  congr 1
  all_goals first | exact moveInputPos_one (i + 1) (by omega) | simp [e]

/-- The cells written once `x` and the separator are done. -/
def wsep (x : List Bool) : List Bool := wx x x.length 0 ++ [false]

/-- Walking the input head back, at `i`. -/
def rewInCfg (i : ℕ) (hi : i ≤ input.length) :
    Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some .rewIn) ⟨i, by omega⟩ 0 ((wsep input).length) (fun _ => none) (fun _ => none)
    (simT ((wsep input).map ι))

theorem step_sep :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (xCfg (tm := tm) (ι := ι) r input.length 0 le_rfl (by omega)) =
      rewInCfg (tm := tm) (ι := ι) r input.length le_rfl := by
  unfold xCfg rewInCfg
  rw [stepWith_of_state _ _ rfl, rCfg_input, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [rTr]
  rw [rAct_apply]
  have hw := simT_append ((wx input input.length 0).map ι) (ι false)
  simp only [List.length_map] at hw
  rw [hw]
  congr 1
  all_goals first | exact moveInputPos_neg_one input.length (by omega) | simp [wsep]

theorem step_rewIn (i : ℕ) (hi : i < input.length) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (rewInCfg (tm := tm) (ι := ι) r (i + 1) hi) =
      rewInCfg (tm := tm) (ι := ι) r i hi.le := by
  unfold rewInCfg
  rw [stepWith_of_state _ _ rfl, rCfg_input, dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [rTr]
  rw [rAct_apply]
  congr 1
  exact moveInputPos_neg_one i (by omega)

/-- The cells written once `x`, the separator, `i` bits of `r` and `k` cells of the next block
are done. -/
def wr (x : List Bool) (i k : ℕ) : List Bool :=
  wsep x ++ ((r.take i).map pat3).flatten ++ (pat3 (r.getD i false)).take k

theorem wr_succ_k (x : List Bool) (i k : ℕ) (hk : k < 3) :
    wr r x i (k + 1) = wr r x i k ++ [(pat3 (r.getD i false)).getD k false] := by
  unfold wr
  simp only [List.append_assoc]
  congr 2
  interval_cases k <;> cases r.getD i false <;> rfl

theorem wr_three (x : List Bool) (i : ℕ) (hi : i < r.length) : wr r x i 3 = wr r x (i + 1) 0 := by
  simp only [wr, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.take_zero, List.append_nil, List.getD_eq_getElem _ _ hi,
    List.append_assoc]
  rfl

/-- Writing cell `k` of the block of bit `i` of `r`. -/
def rbCfg (i k : ℕ) (hk : k < 3) :
    Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some (.rb ⟨k, hk⟩)) ⟨1, by omega⟩ i ((wr r input i k).length) (fun _ => none)
    (fun _ => none) (simT ((wr r input i k).map ι))

theorem step_rewIn_end :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (rewInCfg (tm := tm) (ι := ι) (input := input) r 0 (by omega)) =
      rbCfg (tm := tm) (ι := ι) r 0 0 (by omega) := by
  unfold rewInCfg rbCfg
  rw [stepWith_of_state _ _ rfl, rCfg_input, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [rTr]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | exact moveInputPos_one 0 (by omega) | simp [wr, upd]

theorem step_rb (i k : ℕ) (hi : i < r.length) (hk : k < 2) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (rbCfg (tm := tm) (ι := ι) (input := input) r i k (by omega)) =
      rbCfg (tm := tm) (ι := ι) r i (k + 1) (by omega) := by
  unfold rbCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_C, tapeOfList_ofNat, List.getElem?_eq_getElem hi,
    show (k : ℕ) ≠ 2 by omega, ↓reduceIte, hk, dite_true]
  rw [rAct_apply]
  have hw := simT_append ((wr r input i k).map ι) (ι ((pat3 r[i]).getD k false))
  simp only [List.length_map] at hw
  rw [hw]
  congr 1
  all_goals simp [wr_succ_k r input i k (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]

theorem step_rb2 (i : ℕ) (hi : i < r.length) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (rbCfg (tm := tm) (ι := ι) (input := input) r i 2 (by omega)) =
      rbCfg (tm := tm) (ι := ι) r (i + 1) 0 (by omega) := by
  unfold rbCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_C, tapeOfList_ofNat, List.getElem?_eq_getElem hi,
    ↓reduceIte, lt_irrefl, dite_false]
  rw [rAct_apply]
  have hw := simT_append ((wr r input i 2).map ι) (ι ((pat3 r[i]).getD 2 false))
  simp only [List.length_map] at hw
  rw [hw]
  have e : wr r input (i + 1) 0 = wr r input i 2 ++ [(pat3 r[i]).getD 2 false] := by
    rw [← wr_three r input i hi, wr_succ_k r input i 2 (by omega), List.getD_eq_getElem _ _ hi]
  congr 1
  all_goals simp [e]

/-- The encoding of `(x, r)`, as written on the symbol tapes. -/
def wE (x : List Bool) : List Bool := wr r x r.length 0

/-- Walking the `CNT` head back, at `z`. -/
def rewCCfg (z : ℤ) : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some .rewC) ⟨1, by omega⟩ z ((wE r input).length) (fun _ => none) (fun _ => none)
    (simT ((wE r input).map ι))

/-- Walking the group of heads back, at `g`. -/
def rewGCfg (g : ℤ) : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some .rewG) ⟨1, by omega⟩ 0 g (fun _ => none) (fun _ => none) (simT ((wE r input).map ι))

theorem step_rb_end :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (rbCfg (tm := tm) (ι := ι) (input := input) r r.length 0 (by omega)) =
      rewCCfg (tm := tm) (ι := ι) r ((r.length : ℤ) - 1) := by
  unfold rbCfg rewCCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_C, tapeOfList_ofNat, List.getElem?_eq_none le_rfl]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp [wE, upd] | simp [sub_eq_add_neg]

theorem step_rewC (z : ℤ) (hz0 : 0 ≤ z) (hz : z < r.length) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (rewCCfg (tm := tm) (ι := ι) (input := input) r z) =
      rewCCfg (tm := tm) (ι := ι) r (z - 1) := by
  unfold rewCCfg
  rw [stepWith_of_state _ _ rfl]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
  simp only [rTr, rCfg_syms_C, tapeOfList_ofNat,
    List.getElem?_eq_getElem (show m < r.length by omega)]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp [upd] | simp [sub_eq_add_neg]

theorem step_rewC_end :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (rewCCfg (tm := tm) (ι := ι) (input := input) r (-1)) =
      rewGCfg (tm := tm) (ι := ι) r ((wE r input).length) := by
  unfold rewCCfg rewGCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_C, show tapeOfList r (-1) = none from rfl]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp [upd]

theorem step_rewG (g : ℤ) (hg : 0 < g) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (rewGCfg (tm := tm) (ι := ι) (input := input) r g) =
      rewGCfg (tm := tm) (ι := ι) r (g - 1) := by
  unfold rewGCfg
  rw [stepWith_of_state _ _ rfl]
  have h0 : tapeOfList [true] g = none := by
    rw [tapeOfList_eq_none_iff]; simp; omega
  simp only [rTr, rCfg_syms_O, h0]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp [upd] | simp [sub_eq_add_neg]

/-- The configuration in which the simulation starts. -/
def simStart : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some (.sim tm.q₀)) ⟨1, by omega⟩ 0 0 (fun _ => none) (fun _ => none)
    (simT ((wE r input).map ι))

theorem step_rewG_end :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (rewGCfg (tm := tm) (ι := ι) (input := input) r 0) =
      simStart (tm := tm) (ι := ι) r := by
  unfold rewGCfg simStart
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_O, show tapeOfList [true] 0 = some true from rfl]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp [upd]

theorem iterate_xbit (i : ℕ) (hi : i < input.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[6]
        (xCfg (tm := tm) (ι := ι) r i 0 hi.le (by omega)) =
      xCfg (tm := tm) (ι := ι) r (i + 1) 0 hi (by omega) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_xw r i 0 hi (by omega), step_xw r i 1 hi (by omega), step_xw r i 2 hi (by omega),
    step_xw r i 3 hi (by omega), step_xw r i 4 hi (by omega), step_xw5 r i hi]

theorem iterate_x (i : ℕ) (hi : i ≤ input.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[6 * i]
        (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      xCfg (tm := tm) (ι := ι) r i 0 hi (by omega) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm (6 * i) 6, Function.iterate_add_apply, ih (by omega),
      iterate_xbit r i (by omega)]

theorem iterate_rewIn (i : ℕ) (hi : i ≤ input.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[i]
        (rewInCfg (tm := tm) (ι := ι) r input.length le_rfl) =
      rewInCfg (tm := tm) (ι := ι) r (input.length - i) (Nat.sub_le _ _) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := step_rewIn (tm := tm) (ι := ι) (input := input) r (input.length - (i + 1)) (by omega)
    convert h using 3
    omega

theorem iterate_rbit (i : ℕ) (hi : i < r.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[3]
        (rbCfg (tm := tm) (ι := ι) (input := input) r i 0 (by omega)) =
      rbCfg (tm := tm) (ι := ι) r (i + 1) 0 (by omega) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_rb r i 0 hi (by omega), step_rb r i 1 hi (by omega), step_rb2 r i hi]

theorem iterate_r (i : ℕ) (hi : i ≤ r.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[3 * i]
        (rbCfg (tm := tm) (ι := ι) (input := input) r 0 0 (by omega)) =
      rbCfg (tm := tm) (ι := ι) r i 0 (by omega) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm (3 * i) 3, Function.iterate_add_apply, ih (by omega),
      iterate_rbit r i (by omega)]

theorem iterate_rewC (i : ℕ) (hi : i ≤ r.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[i]
        (rewCCfg (tm := tm) (ι := ι) (input := input) r ((r.length : ℤ) - 1)) =
      rewCCfg (tm := tm) (ι := ι) r ((r.length : ℤ) - 1 - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_rewC r _ (by omega) (by omega)]
    congr 1; push_cast; ring

theorem iterate_rewG (i : ℕ) (hi : i ≤ (wE r input).length) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[i]
        (rewGCfg (tm := tm) (ι := ι) (input := input) r ((wE r input).length)) =
      rewGCfg (tm := tm) (ι := ι) r (((wE r input).length : ℤ) - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_rewG r _ (by omega)]
    congr 1; push_cast; ring

/-- The number of steps of the writing phase. -/
def buildTime (n m : ℕ) : ℕ := 13 * n + 7 * m + 6

theorem length_wsep (x : List Bool) : (wsep x).length = 6 * x.length + 1 := by
  simp [wsep, length_wx x x.length 0 le_rfl (by omega)]

theorem length_wE (x : List Bool) : (wE r x).length = 6 * x.length + 1 + 3 * r.length := by
  simp [wE, wr, length_wsep, pat3, List.length_flatten, Function.comp_def]
  ring

theorem iterate_build :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[buildTime input.length r.length]
        (xCfg (tm := tm) (ι := ι) (input := input) r 0 0 (Nat.zero_le _) (by omega)) =
      simStart (tm := tm) (ι := ι) r := by
  set f := Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (input := input) with hf
  have h1 := iterate_x (tm := tm) (ι := ι) r input.length le_rfl
  have h2 : f^[1 + 6 * input.length] (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega))
      = rewInCfg (tm := tm) (ι := ι) r input.length le_rfl := by
    rw [Function.iterate_add_apply, h1, Function.iterate_one, hf, step_sep]
  have h3 : f^[input.length + (1 + 6 * input.length)]
      (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      rewInCfg (tm := tm) (ι := ι) r 0 (by omega) := by
    rw [Function.iterate_add_apply, h2, hf, iterate_rewIn r input.length le_rfl]
    simp
  have h4 : f^[1 + (input.length + (1 + 6 * input.length))]
      (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      rbCfg (tm := tm) (ι := ι) r 0 0 (by omega) := by
    rw [Function.iterate_add_apply, h3, Function.iterate_one, hf, step_rewIn_end]
  have h5 : f^[3 * r.length + (1 + (input.length + (1 + 6 * input.length)))]
      (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      rbCfg (tm := tm) (ι := ι) r r.length 0 (by omega) := by
    rw [Function.iterate_add_apply, h4, hf, iterate_r r r.length le_rfl]
  have h6 : f^[3 * r.length + (1 + (input.length + (1 + 6 * input.length))) + 1]
      (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      rewCCfg (tm := tm) (ι := ι) r ((r.length : ℤ) - 1) := by
    rw [Function.iterate_succ_apply', h5, hf, step_rb_end]
  have h7 : f^[r.length + (3 * r.length + (1 + (input.length + (1 + 6 * input.length))) + 1)]
      (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      rewCCfg (tm := tm) (ι := ι) r (-1) := by
    rw [Function.iterate_add_apply, h6, hf, iterate_rewC r r.length le_rfl]
    congr 1; ring
  have h8 : f^[r.length + (3 * r.length + (1 + (input.length + (1 + 6 * input.length))) + 1) + 1]
      (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      rewGCfg (tm := tm) (ι := ι) r ((wE r input).length) := by
    rw [Function.iterate_succ_apply', h7, hf, step_rewC_end]
  have h9 : f^[(wE r input).length +
      (r.length + (3 * r.length + (1 + (input.length + (1 + 6 * input.length))) + 1) + 1)]
      (xCfg (tm := tm) (ι := ι) r 0 0 (Nat.zero_le _) (by omega)) =
      rewGCfg (tm := tm) (ι := ι) r 0 := by
    rw [Function.iterate_add_apply, h8, hf, iterate_rewG r _ le_rfl]
    simp
  have e : buildTime input.length r.length = (wE r input).length +
      (r.length + (3 * r.length + (1 + (input.length + (1 + 6 * input.length))) + 1) + 1) + 1 := by
    rw [length_wE]; unfold buildTime; ring
  rw [e, Function.iterate_succ_apply', h9, hf, step_rewG_end]

/-! ### Running the single-tape machine -/

/-- The marks on cells `a, …, b`. -/
def sideI (a b : ℤ) : ℤ → Option Bool := fun z => if a ≤ z ∧ z ≤ b then some true else none

theorem sideI_move (a b h' : ℤ) (h1 : a - 1 ≤ h') (h2 : h' ≤ b + 1) :
    sideI a b = Function.update (sideI (min a h') (max b h')) h' (sideI a b h') := by
  funext z
  rcases eq_or_ne z h' with rfl | hz
  · simp
  · rw [Function.update_of_ne hz]
    unfold sideI
    congr 1
    apply propext
    omega

theorem update_sideI_self (a b h : ℤ) (o : Option Bool) (ha : a ≤ h) (hb : h ≤ b) :
    Function.update (Function.update (sideI a b) h o) h (some true) = sideI a b := by
  rw [Function.update_idem]
  funext z
  rcases eq_or_ne z h with rfl | hz
  · simp [sideI, ha, hb]
  · rw [Function.update_of_ne hz]

/-- The control of the round machine while it simulates. -/
def rctl : Option tm.State → RState tm.State
  | some q => .sim q
  | none => .out

/-- **The simulation invariant.** The round machine represents the single-tape configuration
`s` with its head at `h`; the cells `a, …, b` other than `h` are marked on `SIDE` (the visited
cells, an interval containing `0` and `h`), and `a, b` lie within `t` of the origin. -/
def RRep (c : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input) (s : tm.Cfg) (h : ℤ)
    (t : ℕ) : Prop :=
  ∃ a b : ℤ, ∃ o : Option Bool, a ≤ h ∧ h ≤ b ∧ a ≤ 0 ∧ 0 ≤ b ∧ -(t : ℤ) ≤ a ∧ b ≤ t ∧
    c = rCfg r (some (rctl s.state)) ⟨1, by omega⟩ 0 h (fun _ => none)
      (Function.update (sideI a b) h o) (fun j z => oneHot (cell s.BiTape (z - h)) j)

omit [Inhabited Symbol] in
theorem tapeOfList_eq_cell (w : List Symbol) (z : ℤ) :
    tapeOfList w z = cell (BiTape.mk₁ w) z := by
  rw [cell_mk₁]
  rcases z with n | n
  · simp
  · simp

theorem rrep_start :
    RRep (tm := tm) r (simStart (tm := tm) (ι := ι) (input := input) r)
      (tm.initCfg ((wE r input).map ι)) 0 0 := by
  refine ⟨0, 0, none, le_rfl, le_rfl, le_rfl, le_rfl, by simp, by simp, ?_⟩
  unfold simStart
  congr 1
  · funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [Function.update_of_ne hz]; simp [sideI]; omega
  · funext j z
    simp [simT, SingleTapeTM.initCfg, tapeOfList_eq_cell]

theorem rrep_step {c : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input} {s s' : tm.Cfg}
    {h : ℤ} {t : ℕ} (hr : RRep (tm := tm) r c s h t) (hs : tm.step s = some s') :
    ∃ h', RRep (tm := tm) r (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) c) s' h'
      (t + 1) := by
  obtain ⟨st, tp⟩ := s
  cases st with
  | none => simp at hs
  | some q =>
    simp only [SingleTapeTM.step] at hs
    generalize hM : tm.tr q tp.head = res at hs
    obtain ⟨⟨wr', dir⟩, q''⟩ := res
    cases hs
    obtain ⟨a, b, o, ha, hb, ha0, hb0, hat, hbt, rfl⟩ := hr
    have hdec : decode (fun j => (rCfg (input := input) r (some (RState.sim q))
        ⟨1, by omega⟩ 0 h
        (fun _ => none) (Function.update (sideI a b) h o)
        (fun j z => oneHot (cell tp (z - h)) j)).workTapeSymbols (iSim j)) = tp.head := by
      simp only [rCfg_syms_sim, sub_self, cell_zero]
      exact decode_oneHot _
    set d : ℤ := (dirSign dir : ℤ) with hd
    have hd1 : -1 ≤ d ∧ d ≤ 1 := by rcases dir with _ | _ | _ <;> simp [hd, dirSign]
    refine ⟨h + d, min a (h + d), max b (h + d), sideI a b (h + d), by omega, by omega, by omega,
      by omega, by push_cast; omega, by push_cast; omega, ?_⟩
    rw [stepWith_of_state _ _ rfl]
    simp only [rctl, rTr, hdec, hM]
    rw [rAct_apply]
    congr 1
    all_goals first
      | (cases q'' <;> rfl)
      | (simp only [upd]
         rw [update_sideI_self a b h o ha hb]
         exact sideI_move a b (h + d) (by omega) (by omega))
      | (funext j z
         simp only [upd]
         rw [cell_optionMove, cell_write]
         rcases eq_or_ne z h with rfl | hz
         · simp [hd]
         · rw [Function.update_of_ne hz]
           have h1 : z - (h + d) + d = z - h := by ring
           have h2 : z - h ≠ 0 := sub_ne_zero.mpr hz
           simp [← hd, h1, h2])
      | simp

theorem rrep_run {s s' : tm.Cfg} {m : ℕ}
    (hrel : Relation.RelatesInSteps tm.TransitionRelation s s' m)
    {c : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input} {h : ℤ} {t : ℕ}
    (hr : RRep (tm := tm) r c s h t) :
    ∃ h', RRep (tm := tm) r ((Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[m] c) s' h'
      (t + m) := by
  induction hrel with
  | refl => exact ⟨h, by simpa using hr⟩
  | tail t' t'' n _ h₂ ih =>
    obtain ⟨h', hr'⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨h'', hr''⟩ := rrep_step r hr' h₂
    exact ⟨h'', by rw [← Nat.add_assoc]; exact hr''⟩

/-! ### Recording the answer and cleaning up -/

/-- The `ANS` tape holding `bb`. -/
def ansT (bb : Bool) : ℤ → Option Bool := Function.update (fun _ => none) 0 (some bb)

/-- Walking left over the marks, at `g`. -/
def goLCfg (bb : Bool) (a b g : ℤ) : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some .goL) ⟨1, by omega⟩ 0 g (ansT bb) (sideI a b) (fun _ _ => none)

/-- Erasing the marks, at `z`. -/
def eraCfg (bb : Bool) (b z : ℤ) : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some .era) ⟨1, by omega⟩ 0 z (ansT bb) (sideI z b) (fun _ _ => none)

/-- Walking back to the origin, at `g`. -/
def homeCfg (bb : Bool) (g : ℤ) : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r (some .home) ⟨1, by omega⟩ 0 g (ansT bb) (fun _ => none) (fun _ _ => none)

/-- The configuration in which the round machine halts. -/
def endCfg (bb : Bool) : Cfg (4 + ntapes Symbol) Bool (RState tm.State) input :=
  rCfg r none ⟨1, by omega⟩ 0 0 (ansT bb) (fun _ => none) (fun _ _ => none)

theorem outBit_oneHot (hι : Function.Injective ι) (bb : Bool) :
    outBit ι (oneHot (some (ι bb))) = bb := by
  unfold outBit
  rw [decode_oneHot]
  cases bb
  · simpa using fun h => Bool.false_ne_true (hι h)
  · simp

theorem step_out (hι : Function.Injective ι) (bb : Bool) (a b h : ℤ) (o : Option Bool)
    (ha : a ≤ h) (hb : h ≤ b) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (rCfg (input := input) r (some (rctl (tm := tm) none)) ⟨1, by omega⟩ 0 h (fun _ => none)
          (Function.update (sideI a b) h o)
          (fun j z => oneHot (cell (tm.haltCfg [ι bb]).BiTape (z - h)) j)) =
      goLCfg (tm := tm) r bb a b h := by
  unfold goLCfg
  rw [stepWith_of_state _ _ rfl]
  have hsym : (fun j => oneHot (cell (tm.haltCfg [ι bb]).BiTape (h - h)) j) =
      oneHot (some (ι bb)) := by
    funext j; simp [SingleTapeTM.haltCfg, BiTape.mk₁]
  simp only [rctl, rTr, rCfg_syms_sim, hsym, outBit_oneHot hι]
  rw [rAct_apply]
  congr 1
  all_goals first
    | rfl
    | (simp only [upd]; exact update_sideI_self a b h o ha hb)
    | (funext j z
       simp only [upd]
       rcases eq_or_ne z h with rfl | hz
       · simp
       · rw [Function.update_of_ne hz]
         simp only [SingleTapeTM.haltCfg, cell_mk₁]
         split_ifs with h0
         · obtain ⟨k, hk⟩ : ∃ k, (z - h).toNat = k + 1 := ⟨(z - h).toNat - 1, by omega⟩
           simp [hk]
         · simp)
    | simp [upd]

theorem step_goL (bb : Bool) (a b g : ℤ) (ha : a ≤ g) (hb : g ≤ b) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (goLCfg (tm := tm) (input := input) r bb a b g) =
      goLCfg (tm := tm) r bb a b (g - 1) := by
  unfold goLCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_S, sideI, ha, hb, and_self, ↓reduceIte]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp [sub_eq_add_neg]

theorem step_goL_end (bb : Bool) (a b : ℤ) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (goLCfg (tm := tm) (input := input) r bb a b (a - 1)) =
      eraCfg (tm := tm) r bb b a := by
  unfold goLCfg eraCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_S, sideI, show ¬ (a ≤ a - 1 ∧ a - 1 ≤ b) by omega, ↓reduceIte]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp

theorem step_era (bb : Bool) (b z : ℤ) (hz : z ≤ b) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (eraCfg (tm := tm) (input := input) r bb b z) =
      eraCfg (tm := tm) r bb b (z + 1) := by
  unfold eraCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_S, sideI, le_refl, hz, and_self, ↓reduceIte]
  rw [rAct_apply]
  congr 1
  all_goals first
    | rfl
    | (funext w
       simp only [upd]
       rcases eq_or_ne w z with rfl | hw
       · simp [sideI]
       · rw [Function.update_of_ne hw]
         unfold sideI
         congr 1
         apply propext
         omega)
    | simp

theorem step_era_end (bb : Bool) (b : ℤ) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι)
        (eraCfg (tm := tm) (input := input) r bb b (b + 1)) = homeCfg (tm := tm) r bb b := by
  unfold eraCfg homeCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_S, sideI, show ¬ (b + 1 ≤ b + 1 ∧ b + 1 ≤ b) by omega, ↓reduceIte]
  rw [rAct_apply]
  congr 1
  all_goals first
    | rfl
    | (funext w; simp only [upd, sideI]; split_ifs <;> first | rfl | omega)
    | simp

theorem step_home (bb : Bool) (g : ℤ) (hg : 0 < g) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (homeCfg (tm := tm) (input := input) r bb g) =
      homeCfg (tm := tm) r bb (g - 1) := by
  unfold homeCfg
  rw [stepWith_of_state _ _ rfl]
  have h0 : tapeOfList [true] g = none := by
    rw [tapeOfList_eq_none_iff]; simp; omega
  simp only [rTr, rCfg_syms_O, h0]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp [sub_eq_add_neg]

theorem step_home_end (bb : Bool) :
    Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (homeCfg (tm := tm) (input := input) r bb 0) =
      endCfg (tm := tm) r bb := by
  unfold homeCfg endCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [rTr, rCfg_syms_O, show tapeOfList [true] 0 = some true from rfl]
  rw [rAct_apply]
  congr 1
  all_goals first | rfl | simp

theorem iterate_goL (bb : Bool) (a b h : ℤ) (k : ℕ) (hk : (k : ℤ) ≤ h - a + 1) (hb : h ≤ b) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[k]
        (goLCfg (tm := tm) (input := input) r bb a b h) = goLCfg (tm := tm) r bb a b (h - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_goL r bb a b _ (by omega) (by omega)]
    congr 1; push_cast; ring

theorem iterate_era (bb : Bool) (a b : ℤ) (k : ℕ) (hk : (k : ℤ) ≤ b - a + 1) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[k]
        (eraCfg (tm := tm) (input := input) r bb b a) = eraCfg (tm := tm) r bb b (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_era r bb b _ (by omega)]
    congr 1; push_cast; ring

theorem iterate_home (bb : Bool) (b : ℤ) (k : ℕ) (hk : (k : ℤ) ≤ b) :
    (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[k]
        (homeCfg (tm := tm) (input := input) r bb b) = homeCfg (tm := tm) r bb (b - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_home r bb _ (by omega)]
    congr 1; push_cast; ring

/-- **Cleaning up.** From the halted simulation, the round machine reaches `endCfg` within
`5 t + 6` steps. -/
theorem cleanup (hι : Function.Injective ι) (bb : Bool) {c : Cfg (4 + ntapes Symbol) Bool
    (RState tm.State) input} {h : ℤ} {t : ℕ} (hr : RRep (tm := tm) r c (tm.haltCfg [ι bb]) h t) :
    ∃ n ≤ 5 * t + 6, (Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι))^[n] c =
      endCfg (tm := tm) r bb := by
  obtain ⟨a, b, o, ha, hb, ha0, hb0, hat, hbt, rfl⟩ := hr
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = h - a + 1 := ⟨(h - a + 1).toNat, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = b - a + 1 := ⟨(b - a + 1).toNat, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = b := ⟨b.toNat, by omega⟩
  refine ⟨1 + (w + (1 + (v + (1 + (u + 1))))), by omega, ?_⟩
  set f := Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (input := input) with hf
  have e0 : (tm.haltCfg [ι bb]).state = none := rfl
  rw [e0]
  have s1 := step_out (tm := tm) (input := input) r hι bb a b h o ha hb
  have s2 : f^[u] (goLCfg (tm := tm) (input := input) r bb a b h) =
      goLCfg (tm := tm) r bb a b (a - 1) := by
    rw [hf, iterate_goL r bb a b h u (by omega) hb]; congr 1; omega
  have s4 : f^[v] (eraCfg (tm := tm) (input := input) r bb b a) =
      eraCfg (tm := tm) r bb b (b + 1) := by
    rw [hf, iterate_era r bb a b v (by omega)]; congr 1; omega
  have s6 : f^[w] (homeCfg (tm := tm) (input := input) r bb b) = homeCfg (tm := tm) r bb 0 := by
    rw [hf, iterate_home r bb b w (by omega)]; congr 1; omega
  rw [Function.iterate_add_apply f 1 (w + _), Function.iterate_add_apply f w (1 + _),
    Function.iterate_add_apply f 1 (v + _), Function.iterate_add_apply f v (1 + _),
    Function.iterate_add_apply f 1 (u + 1), Function.iterate_add_apply f u 1,
    Function.iterate_one, hf, s1, ← hf, s2, hf, step_goL_end, ← hf, s4,
    hf, step_era_end, ← hf, s6, hf, step_home_end]

/-! ### The specification of a round -/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding in
theorem wE_eq_bitEncode (x : List Bool) : wE r x = bitEncode (x, r) := by
  have h3 (l : List Bool) : bitEncode l = (l.map pat3).flatten := by
    show ((l.map bitEncode).map delimit).flatten = _
    simp only [List.map_map]
    rfl
  have h6 (l : List Bool) : delimit (l.map pat3).flatten = (l.map pat6).flatten ++ [false] := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [pat3, pat6, delimit, ih]
  show wr r x r.length 0 = delimit (bitEncode x) ++ bitEncode r
  rw [h3, h3, h6]
  simp [wr, wsep, wx]

omit [Inhabited Symbol] in
theorem simT_nil : simT ([] : List Symbol) = fun _ _ => none := by
  funext j z; simp [simT]

/-- The words on the tapes of a round, with `r` on `CNT` and `A` on `ANS`. -/
def rWords (r A : List Bool) : Fin (4 + ntapes Symbol) → List Bool :=
  Fin.append ![r, A, [], [true]] (fun _ => [])

theorem rCfg_eq_wordsCfg (q : Option (RState tm.State)) (A : List Bool) :
    rCfg (input := input) r q ⟨1, by omega⟩ 0 0 (tapeOfList A) (fun _ => none) (fun _ _ => none) =
      wordsCfg input q (rWords (Symbol := Symbol) r A) [] := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · fin_cases i <;> simp [rCfg, rTapes, rWords, wordsCfg]
    · simp [rCfg, rTapes, rWords, wordsCfg]
  · funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · fin_cases i <;> simp [rCfg, rHeads, wordsCfg]
    · simp [rCfg, rHeads, wordsCfg]

theorem ansT_eq (bb : Bool) : ansT bb = tapeOfList [bb] := by
  funext z
  rcases eq_or_ne z 0 with rfl | hz
  · simp [ansT, tapeOfList_zero]
  · rw [ansT, Function.update_of_ne hz]
    rcases z with (_ | n) | n
    · exact absurd rfl hz
    · exact (List.getElem?_eq_none (by simp)).symm
    · simp

/-- The number of steps of a round. -/
def roundTime (q : Polynomial ℕ) (n m : ℕ) : ℕ :=
  buildTime n m + 6 * q.eval (6 * n + 1 + 3 * m) + 6

omit [Inhabited Symbol] in
theorem rWords_iC (r A : List Bool) : rWords (Symbol := Symbol) r A iC = r := by simp [rWords, iC]
omit [Inhabited Symbol] in
theorem rWords_iA (r A : List Bool) : rWords (Symbol := Symbol) r A iA = A := by simp [rWords, iA]

/-- **One round.** If `tm` decides `R` on the encodings of pairs, mapped by `ι`, within `q` of
their length, then the round machine, on an input `x` of length `n` with a word `r` of length `m`
on `CNT`, writes `[R (x, r)]` on `ANS` and leaves every other tape as it was. -/
theorem transformsTapes_round (hι : Function.Injective ι) (R : List Bool × List Bool → Bool)
    (q : Polynomial ℕ)
    (hdec : ∀ p, tm.OutputsWithinTime ((MetaMathlibExt.BitstringEncoding.bitEncode p).map ι)
      [ι (R p)] (q.eval (MetaMathlibExt.BitstringEncoding.bitEncode p).length))
    (n m : ℕ) :
    MultiTapeTM.TransformsTapes (roundTM tm ι)
      (fun input ws => input.length = n ∧ ∃ r, r.length = m ∧ ws = rWords r [])
      (fun input ws ws' e => ∃ r, ws = rWords r [] ∧ ws' = rWords r [R (input, r)] ∧ e = [])
      (roundTime q n m) ((4 + ntapes Symbol) * (2 * roundTime q n m + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨hn, r, hm, hws⟩ => ?_
  subst hws
  set f := Cslib.Turing.MultiTapeTM.stepWith (rTr tm ι) (input := input) with hf
  have h0 : wordsCfg input (some (roundTM tm ι).q₀) (rWords (Symbol := Symbol) r []) [] =
      xCfg (tm := tm) (ι := ι) (input := input) r 0 0 (Nat.zero_le _) (by omega) := by
    rw [← rCfg_eq_wordsCfg]
    unfold xCfg
    congr 1
    all_goals first | rfl | simp [wx, simT_nil]
  have hb := iterate_build (tm := tm) (ι := ι) (input := input) r
  obtain ⟨T, hT, hrel⟩ := hdec (input, r)
  rw [← wE_eq_bitEncode] at hrel hT
  obtain ⟨h', hr⟩ := rrep_run (ι := ι) r hrel (rrep_start (tm := tm) (ι := ι) (input := input) r)
  obtain ⟨u, hu, hcl⟩ := cleanup r hι (R (input, r)) hr
  refine ⟨u + (T + buildTime input.length r.length), _, [], ?_, ⟨r, rfl, rfl, rfl⟩, ?_⟩
  · have hT' : T ≤ q.eval (6 * n + 1 + 3 * m) := by
      have := hT; rw [length_wE] at this; rwa [hn, hm] at this
    unfold roundTime
    rw [hn, hm]
    omega
  · rw [show roundTM tm ι = MultiTapeTM.ofTr (.xw 0) (rTr tm ι) from rfl,
      Cslib.Turing.MultiTapeTM.runFrom_ofTr, show (MultiTapeTM.ofTr (.xw 0) (rTr tm ι)).q₀ =
        RState.xw 0 from rfl]
    have h0' : wordsCfg input (some (RState.xw (S := tm.State) 0)) (rWords (Symbol := Symbol) r [])
        [] = xCfg (tm := tm) (ι := ι) (input := input) r 0 0 (Nat.zero_le _) (by omega) := h0
    rw [h0', Function.iterate_add_apply, Function.iterate_add_apply, hb, hcl, endCfg, ansT_eq,
      rCfg_eq_wordsCfg]

end

end Cslib.Complexity.Counting
