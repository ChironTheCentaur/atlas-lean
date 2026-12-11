/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingMachine

/-!
# A polynomial of the input length, in unary

`mulAddTM a` reads the word `S` on tape `0` and the input of length `n`, and writes
`|S| · n + a` symbols `true` on the empty tape `1` (`transformsTapes_mulAdd`). Chaining it along
the coefficients of a polynomial (Horner's rule, one fresh tape per stage) writes the value of the
polynomial at `n` in unary.
-/

@[expose] public section

namespace Cslib.Complexity.Counting

open _root_.Turing

noncomputable section

/-- One step of a machine given by a transition function, from a running configuration. -/
theorem stepWith_of_state {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    (tr : State → Option Symbol → (Fin k → Option Symbol) → Action k Symbol State)
    (c : Cfg k Symbol State input) {q : State} (hq : c.state = some q) :
    Cslib.Turing.MultiTapeTM.stepWith tr c = (tr q c.inputSymbol c.workTapeSymbols).apply c := by
  unfold Cslib.Turing.MultiTapeTM.stepWith
  rw [hq]

/-- Iterating a map along a chain of configurations. -/
theorem iterate_of_step {α : Type*} (f : α → α) (C : ℕ → α) (N : ℕ)
    (h : ∀ j < N, f (C j) = C (j + 1)) : f^[N] (C 0) = C N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega)), h N (by omega)]

theorem tapeOfList_replicate_succ {Symbol : Type*} (c : ℕ) (x : Symbol) :
    Function.update (tapeOfList (List.replicate c x)) (c : ℤ) (some x) =
      tapeOfList (List.replicate (c + 1) x) := by
  rw [List.replicate_succ', tapeOfList_append_single, List.length_replicate]

/-! ### The machine -/

/-- The control states of `mulAddTM a`. -/
inductive MAState (a : ℕ)
  /-- Read the next symbol of tape `0`. -/
  | scan
  /-- Copy the input onto tape `1`. -/
  | cin
  /-- Walk the input head back. -/
  | rin
  /-- Write the constant `a`, `j` symbols done. -/
  | wa (j : Fin (a + 1))
  /-- Walk head `0` back. -/
  | rewS
  /-- Walk head `1` back. -/
  | rewD
deriving DecidableEq

instance (a : ℕ) : Fintype (MAState a) where
  elems := {.scan, .cin, .rin, .rewS, .rewD} ∪ Finset.univ.map ⟨MAState.wa, fun _ _ h => by
    cases h; rfl⟩
  complete := fun q => by
    cases q
    all_goals simp
    exact ⟨_, rfl⟩

/-- The action moving head `0` by `d₀`, head `1` by `d₁` and the input head by `di`, writing `w`
on tape `1`. -/
def maAct {a : ℕ} (di d₀ d₁ : SignType) (w : Option (Option Bool)) (q : Option (MAState a)) :
    Action 2 Bool (MAState a) :=
  ⟨di, ![(none, d₀), (w, d₁)], none, q⟩

/-- The transition function of `mulAddTM a`. -/
def maTr (a : ℕ) : MAState a → Option Bool → (Fin 2 → Option Bool) → Action 2 Bool (MAState a)
  | .scan, _, r => match r 0 with
    | some _ => maAct 0 1 0 none (some .cin)
    | none => maAct 0 (-1) 0 none (some (.wa 0))
  | .cin, i, _ => match i with
    | some _ => maAct 1 0 1 (some (some true)) (some .cin)
    | none => maAct (-1) 0 0 none (some .rin)
  | .rin, i, _ => match i with
    | some _ => maAct (-1) 0 0 none (some .rin)
    | none => maAct 1 0 0 none (some .scan)
  | .wa j, _, _ => if h : (j : ℕ) < a then
      maAct 0 0 1 (some (some true)) (some (.wa ⟨j + 1, by omega⟩))
    else maAct 0 0 (-1) none (some .rewS)
  | .rewS, _, r => match r 0 with
    | some _ => maAct 0 (-1) 0 none (some .rewS)
    | none => maAct 0 1 0 none (some .rewD)
  | .rewD, _, r => match r 1 with
    | some _ => maAct 0 0 (-1) none (some .rewD)
    | none => maAct 0 0 1 none none

/-- **Multiply by the input length and add `a`.** On tape `0` holding `S` and tape `1` empty, it
writes `|S| · n + a` symbols `true` on tape `1`, where `n` is the input length. -/
def mulAddTM (a : ℕ) : MultiTapeTM 2 Bool (MAState a) := MultiTapeTM.ofTr .scan (maTr a)

/-! ### Runs -/

variable {a : ℕ} {input : List Bool} (S : List Bool)

/-- A configuration of `mulAddTM a`: tape `0` holds `S` with its head at `zS`, tape `1` holds `c`
symbols `true` with its head at `zD`, the input head at `ip`. -/
def maCfg (q : Option (MAState a)) (ip : ℕ) (hip : ip < input.length + 2) (zS : ℤ) (c : ℕ)
    (zD : ℤ) : Cfg 2 Bool (MAState a) input :=
  ⟨q, ⟨ip, hip⟩, ![tapeOfList S, tapeOfList (List.replicate c true)], ![zS, zD], []⟩

theorem maCfg_syms (q : Option (MAState a)) (ip : ℕ) (hip : ip < input.length + 2) (zS : ℤ)
    (c : ℕ) (zD : ℤ) :
    (maCfg (input := input) S q ip hip zS c zD).workTapeSymbols =
      ![tapeOfList S zS, tapeOfList (List.replicate c true) zD] := by
  funext i
  fin_cases i <;> rfl

theorem maCfg_input (q : Option (MAState a)) (ip : ℕ) (hip : ip < input.length + 2) (zS : ℤ)
    (c : ℕ) (zD : ℤ) :
    (maCfg (input := input) S q ip hip zS c zD).inputSymbol =
      if h : 1 ≤ ip ∧ ip ≤ input.length then some input[ip - 1] else none := by
  split_ifs with h
  · exact _root_.Turing.inputSymbolInner (ip - 1) (by simp [maCfg]; omega) (by omega)
  · exact _root_.Turing.inputSymbol_eq_none_of_boundary (by simp [maCfg]; omega)

theorem maAct_apply (di d₀ d₁ : SignType) (w : Option (Option Bool)) (q' : Option (MAState a))
    (q : Option (MAState a)) (ip : ℕ) (hip : ip < input.length + 2) (zS : ℤ) (c : ℕ) (zD : ℤ) :
    (maAct di d₀ d₁ w q').apply (maCfg (input := input) S q ip hip zS c zD) =
      ⟨q', _root_.Turing.moveInputPos ⟨ip, hip⟩ di,
        ![tapeOfList S, match w with
          | none => tapeOfList (List.replicate c true)
          | some s => Function.update (tapeOfList (List.replicate c true)) zD s],
        ![zS + d₀, zD + d₁], []⟩ := by
  refine Cfg.ext rfl rfl ?_ ?_ (by simp [Action.apply, maAct, maCfg])
  · funext i
    fin_cases i
    · rfl
    · cases w <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem moveInputPos_one {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) :
    _root_.Turing.moveInputPos (⟨i, by omega⟩ : Fin (n + 2)) 1 = ⟨i + 1, hi⟩ :=
  _root_.Turing.moveInputPos_pos_of_ne_right _ (by simp; omega)

theorem moveInputPos_neg_one {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) :
    _root_.Turing.moveInputPos (⟨i + 1, hi⟩ : Fin (n + 2)) (-1) = ⟨i, by omega⟩ :=
  _root_.Turing.moveInputPos_neg_of_ne_left _ (by simp [Fin.ext_iff])

/-- The configuration at the start of iteration `j` of the scan. -/
def scanCfg (j : ℕ) : Cfg 2 Bool (MAState a) input :=
  maCfg S (some .scan) 1 (by omega) j (j * input.length) (j * input.length)

/-- Copying the input in iteration `j`, `i` symbols done. -/
def cinCfg (j i : ℕ) (hi : i ≤ input.length) : Cfg 2 Bool (MAState a) input :=
  maCfg S (some .cin) (i + 1) (by omega) (j + 1) (j * input.length + i) (j * input.length + i)

/-- Walking the input head back in iteration `j`, at input position `i`. -/
def rinCfg (j i : ℕ) (hi : i ≤ input.length) : Cfg 2 Bool (MAState a) input :=
  maCfg S (some .rin) i (by omega) (j + 1) ((j + 1) * input.length) ((j + 1) * input.length)

theorem step_scan (j : ℕ) (hj : j < S.length) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (scanCfg (input := input) S j) =
      cinCfg S j 0 (Nat.zero_le _) := by
  unfold scanCfg cinCfg
  rw [stepWith_of_state _ _ rfl, maCfg_syms]
  simp only [maTr, Matrix.cons_val_zero, tapeOfList_ofNat, List.getElem?_eq_getElem hj]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero, maCfg]
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> simp [maCfg]

theorem step_cin (j i : ℕ) (hi : i < input.length) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (cinCfg (input := input) S j i hi.le) =
      cinCfg S j (i + 1) hi := by
  unfold cinCfg
  rw [stepWith_of_state _ _ rfl, maCfg_input]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [maTr]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp only [maCfg]
    exact moveInputPos_one (i + 1) (by omega)
  · funext t
    fin_cases t
    · rfl
    · simp only [maCfg]
      exact_mod_cast tapeOfList_replicate_succ (j * input.length + i) true
  · funext t; fin_cases t <;> simp [maCfg]; ring

theorem step_cin_end (j : ℕ) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (cinCfg (input := input) S j input.length le_rfl) =
      rinCfg S j input.length le_rfl := by
  unfold cinCfg rinCfg
  rw [stepWith_of_state _ _ rfl, maCfg_input]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [maTr]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp only [maCfg]
    exact moveInputPos_neg_one input.length (by omega)
  · funext t; fin_cases t <;> simp [maCfg, Nat.succ_mul]
  · funext t; fin_cases t <;> simp [maCfg]; ring

theorem step_rin (j i : ℕ) (hi : i < input.length) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (rinCfg (input := input) S j (i + 1) hi) =
      rinCfg S j i hi.le := by
  unfold rinCfg
  rw [stepWith_of_state _ _ rfl, maCfg_input]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [maTr]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp only [maCfg]
    exact moveInputPos_neg_one i (by omega)
  · funext t; fin_cases t <;> rfl
  · funext t; fin_cases t <;> simp [maCfg]

theorem step_rin_end (j : ℕ) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (rinCfg (input := input) S j 0 (Nat.zero_le _)) =
      scanCfg S (j + 1) := by
  unfold rinCfg scanCfg
  rw [stepWith_of_state _ _ rfl, maCfg_input]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [maTr]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp only [maCfg]
    exact moveInputPos_one 0 (by omega)
  · funext t; fin_cases t <;> rfl
  · funext t; fin_cases t <;> simp [maCfg]

theorem iterate_cin (j i : ℕ) (hi : i ≤ input.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[i] (cinCfg (input := input) S j 0 (Nat.zero_le _)) =
      cinCfg S j i hi := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih (by omega), step_cin S j i (by omega)]

theorem iterate_rin (j i : ℕ) (hi : i ≤ input.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[i]
        (rinCfg (input := input) S j input.length le_rfl) =
      rinCfg S j (input.length - i) (Nat.sub_le _ _) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := step_rin (input := input) (a := a) S j (input.length - (i + 1)) (by omega)
    convert h using 3
    omega

theorem iterate_cin_full (j : ℕ) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[input.length + 1]
        (cinCfg (input := input) S j 0 (Nat.zero_le _)) = rinCfg S j input.length le_rfl := by
  rw [Function.iterate_succ_apply', iterate_cin S j input.length le_rfl, step_cin_end]

theorem iterate_rin_full (j : ℕ) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[input.length + 1]
        (rinCfg (input := input) S j input.length le_rfl) = scanCfg S (j + 1) := by
  rw [Function.iterate_succ_apply', iterate_rin S j input.length le_rfl]
  simpa using step_rin_end (input := input) (a := a) S j

/-- One iteration of the scan copies the input once. -/
theorem iterate_scan_round (j : ℕ) (hj : j < S.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[2 * input.length + 3]
        (scanCfg (input := input) S j) = scanCfg S (j + 1) := by
  have e : 2 * input.length + 3 = (input.length + 1) + (input.length + 1) + 1 := by ring
  rw [e, Function.iterate_add_apply _ ((input.length + 1) + (input.length + 1)) 1,
    Function.iterate_add_apply _ (input.length + 1) (input.length + 1), Function.iterate_one,
    step_scan S j hj, iterate_cin_full, iterate_rin_full]

theorem iterate_scan (j : ℕ) (hj : j ≤ S.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[j * (2 * input.length + 3)]
        (scanCfg (input := input) S 0) = scanCfg S j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih (by omega),
      iterate_scan_round S j (by omega)]

/-- Writing the constant, `i` symbols done. -/
def waCfg (i : Fin (a + 1)) : Cfg 2 Bool (MAState a) input :=
  maCfg S (some (.wa i)) 1 (by omega) ((S.length : ℤ) - 1) (S.length * input.length + i)
    (S.length * input.length + i)

/-- Walking head `0` back, at `z`. -/
def rewSCfg (a : ℕ) (z : ℤ) : Cfg 2 Bool (MAState a) input :=
  maCfg S (some .rewS) 1 (by omega) z (S.length * input.length + a)
    ((S.length * input.length + a : ℕ) - 1)

/-- Walking head `1` back, at `z`. -/
def rewDCfg (a : ℕ) (z : ℤ) : Cfg 2 Bool (MAState a) input :=
  maCfg S (some .rewD) 1 (by omega) 0 (S.length * input.length + a) z

theorem step_scan_end :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (scanCfg (input := input) S S.length) =
      waCfg S 0 := by
  unfold scanCfg waCfg
  rw [stepWith_of_state _ _ rfl, maCfg_syms]
  simp only [maTr, Matrix.cons_val_zero, tapeOfList_ofNat, List.getElem?_eq_none le_rfl]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero, maCfg]
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> simp [maCfg]; ring

theorem step_wa (i : ℕ) (hi : i < a) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (waCfg (input := input) S ⟨i, by omega⟩) =
      waCfg S ⟨i + 1, by omega⟩ := by
  unfold waCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [maTr, hi, dite_true]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero, maCfg]
  · funext t
    fin_cases t
    · rfl
    · simp only [maCfg]
      exact_mod_cast tapeOfList_replicate_succ (S.length * input.length + i) true
  · funext t; fin_cases t <;> simp [maCfg]; ring

theorem step_wa_end :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (waCfg (input := input) S ⟨a, by omega⟩) =
      rewSCfg S a ((S.length : ℤ) - 1) := by
  unfold waCfg rewSCfg
  rw [stepWith_of_state _ _ rfl]
  simp only [maTr, lt_irrefl, dite_false]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero, maCfg]
  · funext t; fin_cases t <;> rfl
  · funext t; fin_cases t <;> simp [maCfg]; ring

theorem step_rewS (z : ℤ) (hz0 : 0 ≤ z) (hz : z < S.length) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (rewSCfg (input := input) S a z) =
      rewSCfg S a (z - 1) := by
  unfold rewSCfg
  rw [stepWith_of_state _ _ rfl, maCfg_syms]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
  have hm : m < S.length := by omega
  simp only [maTr, Matrix.cons_val_zero, tapeOfList_ofNat, List.getElem?_eq_getElem hm]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero, maCfg]
  · funext t; fin_cases t <;> rfl
  · funext t; fin_cases t <;> simp [maCfg, sub_eq_add_neg]

theorem step_rewS_end :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (rewSCfg (input := input) S a (-1)) =
      rewDCfg S a ((S.length * input.length + a : ℕ) - 1) := by
  unfold rewSCfg rewDCfg
  rw [stepWith_of_state _ _ rfl, maCfg_syms]
  simp only [maTr, Matrix.cons_val_zero, show tapeOfList S (-1) = none from rfl]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero, maCfg]
  · funext t; fin_cases t <;> rfl
  · funext t; fin_cases t <;> simp [maCfg]

theorem step_rewD (z : ℤ) (hz0 : 0 ≤ z) (hz : z < (S.length * input.length + a : ℕ)) :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (rewDCfg (input := input) S a z) =
      rewDCfg S a (z - 1) := by
  unfold rewDCfg
  rw [stepWith_of_state _ _ rfl, maCfg_syms]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
  have hm : m < (List.replicate (S.length * input.length + a) true).length := by
    simp; omega
  simp only [maTr, Matrix.cons_val_one, Matrix.cons_val_zero, tapeOfList_ofNat,
    List.getElem?_eq_getElem hm]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero, maCfg]
  · funext t; fin_cases t <;> rfl
  · funext t; fin_cases t <;> simp [maCfg, sub_eq_add_neg]

theorem step_rewD_end :
    Cslib.Turing.MultiTapeTM.stepWith (maTr a) (rewDCfg (input := input) S a (-1)) =
      wordsCfg input none ![S, List.replicate (S.length * input.length + a) true] [] := by
  unfold rewDCfg
  rw [stepWith_of_state _ _ rfl, maCfg_syms]
  simp only [maTr, Matrix.cons_val_one, Matrix.cons_val_zero,
    show tapeOfList (List.replicate (S.length * input.length + a) true) (-1) = none from rfl]
  rw [maAct_apply]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [moveInputPos_zero]
  · funext t; fin_cases t <;> rfl
  · funext t; fin_cases t <;> simp

theorem iterate_wa (i : ℕ) (hi : i ≤ a) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[i] (waCfg (input := input) S 0) =
      waCfg S ⟨i, by omega⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih (by omega), step_wa S i (by omega)]

theorem iterate_rewS (r : ℕ) (hr : r ≤ S.length) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[r]
        (rewSCfg (input := input) S a ((S.length : ℤ) - 1)) =
      rewSCfg S a ((S.length : ℤ) - 1 - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_rewS S _ (by omega) (by omega)]
    congr 1; push_cast; ring

theorem iterate_rewD (r : ℕ) (hr : r ≤ S.length * input.length + a) :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[r]
        (rewDCfg (input := input) S a ((S.length * input.length + a : ℕ) - 1)) =
      rewDCfg S a ((S.length * input.length + a : ℕ) - 1 - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_rewD S _ (by omega) (by omega)]
    congr 1; push_cast; ring

/-- The number of steps of `mulAddTM a` on a word of length `s` and an input of length `n`. -/
def maTime (a s n : ℕ) : ℕ := (s * n + a) + (s + (a + (s * (2 * n + 3) + 1) + 1) + 1) + 1

theorem run_mulAdd :
    (Cslib.Turing.MultiTapeTM.stepWith (maTr a))^[maTime a S.length input.length]
        (wordsCfg input (some .scan) ![S, []] []) =
      wordsCfg input none ![S, List.replicate (S.length * input.length + a) true] [] := by
  have h0 : wordsCfg input (some (MAState.scan (a := a))) ![S, []] [] = scanCfg S 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext t <;> fin_cases t <;>
      simp [scanCfg, maCfg, wordsCfg]
  rw [h0]
  set f := Cslib.Turing.MultiTapeTM.stepWith (maTr a) (input := input) with hf
  set X := S.length * (2 * input.length + 3)
  have h1 : f^[X] (scanCfg S 0) = scanCfg S S.length := iterate_scan S S.length le_rfl
  have h2 : f^[X + 1] (scanCfg S 0) = waCfg S 0 := by
    rw [Function.iterate_succ_apply', h1, hf, step_scan_end]
  have h3 : f^[a + (X + 1)] (scanCfg S 0) = waCfg S ⟨a, by omega⟩ := by
    rw [Function.iterate_add_apply, h2, hf, iterate_wa S a le_rfl]
  have h4 : f^[a + (X + 1) + 1] (scanCfg S 0) = rewSCfg S a ((S.length : ℤ) - 1) := by
    rw [Function.iterate_succ_apply', h3, hf, step_wa_end]
  have h5 : f^[S.length + (a + (X + 1) + 1)] (scanCfg S 0) = rewSCfg S a (-1) := by
    rw [Function.iterate_add_apply, h4, hf, iterate_rewS S S.length le_rfl]
    congr 1; ring
  have h6 : f^[S.length + (a + (X + 1) + 1) + 1] (scanCfg S 0) =
      rewDCfg S a ((S.length * input.length + a : ℕ) - 1) := by
    rw [Function.iterate_succ_apply', h5, hf, step_rewS_end]
  have h7 : f^[(S.length * input.length + a) + (S.length + (a + (X + 1) + 1) + 1)]
      (scanCfg S 0) = rewDCfg S a (-1) := by
    rw [Function.iterate_add_apply, h6, hf, iterate_rewD S _ le_rfl]
    congr 1; ring
  unfold maTime
  rw [Function.iterate_succ_apply', h7, hf, step_rewD_end]

/-- **Multiply by the input length and add `a`.** On an input of length `n`, with tape `0` holding
a word of length `s` and tape `1` empty, `mulAddTM a` writes `s · n + a` symbols `true` on tape
`1` and leaves tape `0` alone. -/
theorem transformsTapes_mulAdd (a s n : ℕ) :
    MultiTapeTM.TransformsTapes (mulAddTM a)
      (fun input ws => input.length = n ∧ (ws 0).length = s ∧ ws 1 = [])
      (fun _ ws ws' e => ws' = ![ws 0, List.replicate (s * n + a) true] ∧ e = [])
      (maTime a s n) (2 * (2 * maTime a s n + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨hn, hs, h1⟩ => ?_
  refine ⟨maTime a s n, _, [], le_rfl, ⟨rfl, rfl⟩, ?_⟩
  have hws : ws = ![ws 0, []] := by funext i; fin_cases i <;> simp [h1]
  rw [show (mulAddTM a).q₀ = .scan from rfl, show mulAddTM a = MultiTapeTM.ofTr .scan (maTr a)
    from rfl, Cslib.Turing.MultiTapeTM.runFrom_ofTr, hws]
  have := run_mulAdd (a := a) (input := input) (ws 0)
  rw [hn, hs] at this
  simpa using this

/-! ### Horner's rule -/

/-- Horner's rule from the top coefficient: starting from `v`, each coefficient `c` turns the
value `v` into `v · n + c`. -/
def hornerVal : List ℕ → ℕ → ℕ → ℕ
  | [], v, _ => v
  | c :: cs, v, n => hornerVal cs (v * n + c) n

theorem hornerVal_append_single (cs : List ℕ) (c v n : ℕ) :
    hornerVal (cs ++ [c]) v n = hornerVal cs v n * n + c := by
  induction cs generalizing v with
  | nil => rfl
  | cons d cs ih => exact ih _

/-- The coefficients of a polynomial, top first, padded to `k` of them. -/
noncomputable def hcoeffs : ℕ → Polynomial ℕ → List ℕ
  | 0, _ => []
  | k + 1, p => hcoeffs k p.divX ++ [p.coeff 0]

@[simp] theorem length_hcoeffs (k : ℕ) (p : Polynomial ℕ) : (hcoeffs k p).length = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp [hcoeffs, ih]

theorem hornerVal_hcoeffs (k : ℕ) (p : Polynomial ℕ) (hp : p.natDegree < k ∨ p = 0) (n : ℕ) :
    hornerVal (hcoeffs k p) 0 n = p.eval n := by
  induction k generalizing p with
  | zero =>
    rcases hp with hp | rfl
    · exact absurd hp (Nat.not_lt_zero _)
    · simp [hcoeffs, hornerVal]
  | succ k ih =>
    rw [hcoeffs, hornerVal_append_single, ih p.divX (by
      by_cases h0 : p.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.divX_C]
      · left
        rcases hp with hp | rfl
        · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
        · simp at h0)]
    conv_rhs => rw [← Polynomial.divX_mul_X_add p]
    simp

/-! #### The chain of stages -/

/-- The control states of the chain of stages along a coefficient list. -/
def HState : List ℕ → Type
  | [] => Unit
  | a :: cs => MAState a ⊕ HState cs

instance instFintypeHState : (cs : List ℕ) → Fintype (HState cs)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: cs => @instFintypeSum _ _ _ (instFintypeHState cs)

/-- The embedding of two tapes as tapes `b` and `b + 1`. -/
def pairEmb {K : ℕ} (b : ℕ) (h : b + 1 < K) : Fin 2 ↪ Fin K :=
  ⟨![⟨b, by omega⟩, ⟨b + 1, h⟩], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]⟩

theorem placeWords_pairEmb {K : ℕ} (b : ℕ) (h : b + 1 < K) (v : Fin 2 → List Bool)
    (ws : Fin K → List Bool) (l : Fin K) :
    placeWords (pairEmb b h) v ws l =
      if l.val = b then v 0 else if l.val = b + 1 then v 1 else ws l := by
  split_ifs with h0 h1
  · have : l = pairEmb b h 0 := Fin.ext (by simp [pairEmb, h0])
    rw [this, placeWords_apply_emb]
  · have : l = pairEmb b h 1 := Fin.ext (by simp [pairEmb, h1])
    rw [this, placeWords_apply_emb]
  · refine placeWords_of_notMem _ _ _ ?_
    rintro ⟨j, rfl⟩
    fin_cases j <;> simp_all [pairEmb]

/-- **Horner's rule on tapes `b, …, b + |cs|`.** Stage `i` runs `mulAddTM cs[i]` on tapes
`b + i` and `b + i + 1`. -/
noncomputable def hornerTM (K : ℕ) : (cs : List ℕ) → (b : ℕ) → b + cs.length < K →
    MultiTapeTM K Bool (HState cs)
  | [], _, _ => MultiTapeTM.nop K Bool
  | c :: cs, b, h => MultiTapeTM.seq ((mulAddTM c).extendTapes (pairEmb b (by simp at h; omega)))
      (hornerTM K cs (b + 1) (by simp at h; omega))

/-- The number of steps of the chain. -/
def hornerTime : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | c :: cs, v, n => maTime c v n + hornerTime cs (v * n + c) n

/-- The space of the chain. -/
def hornerSpace (K : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => K
  | c :: cs, v, n => 2 * (2 * maTime c v n + 1) + (K - 2) + hornerSpace K cs (v * n + c) n

/-- **The chain computes Horner's rule in unary.** On an input of length `n`, with a word of length
`v` on tape `b` and tapes `b + 1, …, b + |cs|` empty, the chain leaves a word of length
`hornerVal cs v n` on tape `b + |cs|`, and changes no tape outside `b + 1, …, b + |cs|`. -/
theorem transformsTapes_horner (K : ℕ) (cs : List ℕ) (b : ℕ) (h : b + cs.length < K)
    (v n : ℕ) :
    MultiTapeTM.TransformsTapes (hornerTM K cs b h)
      (fun input ws => input.length = n ∧ (∀ l : Fin K, l.val = b → (ws l).length = v) ∧
        ∀ l : Fin K, b < l.val → l.val ≤ b + cs.length → ws l = [])
      (fun _ ws ws' e => (∀ l : Fin K, l.val = b + cs.length →
          (ws' l).length = hornerVal cs v n) ∧
        (∀ l : Fin K, (l.val ≤ b ∨ b + cs.length < l.val) → ws' l = ws l) ∧ e = [])
      (hornerTime cs v n) (hornerSpace K cs v n) := by
  induction cs generalizing b v with
  | nil =>
    refine (MultiTapeTM.transformsTapes_nop K Bool).imp (fun _ _ _ => trivial) ?_ le_rfl le_rfl
    rintro input ws ws' e ⟨-, hv, -⟩ ⟨rfl, rfl⟩
    exact ⟨fun l hl => hv l (by simpa using hl), fun _ _ => rfl, rfl⟩
  | cons c cs ih =>
    have h1 : b + 1 < K := by simp at h; omega
    have h2 : b + 1 + cs.length < K := by simp at h; omega
    have hs := (transformsTapes_extendTapes (pairEmb b h1) (transformsTapes_mulAdd c v n)).imp
      (P' := fun input ws => input.length = n ∧ (∀ l : Fin K, l.val = b → (ws l).length = v) ∧
        ∀ l : Fin K, b < l.val → l.val ≤ b + (c :: cs).length → ws l = [])
      (Q' := fun input ws ws' e => (∃ v', (v' = ![(ws ∘ pairEmb b h1) 0,
          List.replicate (v * n + c) true] ∧ e = []) ∧ ws' = placeWords (pairEmb b h1) v' ws) ∧
        ((∀ l : Fin K, l.val = b → (ws l).length = v) ∧
        ∀ l : Fin K, b < l.val → l.val ≤ b + (c :: cs).length → ws l = []))
      (fun _ ws ⟨hn, hv, hz⟩ => ⟨hn, by simpa [pairEmb] using hv ⟨b, by omega⟩ rfl,
        by simpa [pairEmb] using hz ⟨b + 1, h1⟩ (by simp) (by simp)⟩)
      (fun _ _ _ _ hP hQ => ⟨hQ, hP.2⟩) le_rfl le_rfl
    refine (MultiTapeTM.transformsTapes_seq hs (ih (b + 1) h2 (v * n + c)) ?_).imp
      (fun _ _ hP => hP) ?_ le_rfl le_rfl
    · rintro input ws ws' e ⟨hn, -, -⟩ ⟨⟨v', ⟨rfl, -⟩, rfl⟩, hv, hz⟩
      refine ⟨hn, fun l hl => ?_, fun l hl1 hl2 => ?_⟩
      · rw [placeWords_pairEmb, ite_eq_right (by omega), ite_eq_left hl]
        simp
      · rw [placeWords_pairEmb, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hz l (by omega) (by simp; omega)
    · rintro input ws ws'' e ⟨hn, hv, hz⟩ ⟨ws', e₀, e₁, ⟨⟨v', ⟨rfl, rfl⟩, rfl⟩, -⟩,
        ⟨hlen, hout, rfl⟩, rfl⟩
      refine ⟨fun l hl => hlen l (by simp at hl; omega), fun l hl => ?_, rfl⟩
      rw [hout l (by simp at hl; omega), placeWords_pairEmb]
      split_ifs with ha hb'
      · simp [pairEmb, ← ha]
      · exfalso; simp at hl; omega
      · rfl

end

end Cslib.Complexity.Counting
