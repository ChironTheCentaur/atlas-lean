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
import CSLibExt.Computability.Complexity.PPSubsetPSPACE
import CSLibExt.Computability.Complexity.EncodingConverters
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Cleanup

/-!
# The polynomial hierarchy is contained in PSPACE

Every language in `PH = ⋃ k, SigmaK k` lies in `PSPACE`: for a fixed `k`, a polynomial bound `p`,
and a polynomial-time verifier `R : List Bool × List (List Bool) → Bool`, we encode each bounded
witness `w` (`|w| ≤ p(|x|)`) as a fixed-length bitstring `u` of length `m = 2 * p(|x|) + 1` via
self-delimited decoding (`decodeDelim`), pack the `k` current counters `c_0, …, c_{k-1}` as
`delimit c_0 ++ ⋯ ++ delimit c_{k-1}` onto `CNT`, and recursively evaluate the `k` alternating
quantifiers using `Counting`'s multi-tape `repeatUntilBlank`, `incrTM`, `hornerTM`, `roundTM`,
and `verdictTM` gadgets in polynomial space.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACE

open _root_.Turing Function Polynomial
open Cslib.Turing (SingleTapeTM)
open Cslib.Complexity.Classes Cslib.Complexity.Counting Cslib.Complexity.OneHot
open Cslib.Complexity.DenseSAT
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-! ### Part 1: Self-delimited witness decoding and quantifier equivalence -/

private def decodeDelim : List Bool → List Bool
  | true :: b :: t => b :: decodeDelim t
  | _ => []

private theorem length_decodeDelim_mul_two (u : List Bool) :
    2 * (decodeDelim u).length ≤ u.length := by
  match u with
  | [] => simp [decodeDelim]
  | [b] => cases b <;> simp [decodeDelim]
  | false :: _ :: _ => simp [decodeDelim]
  | true :: b :: t =>
      have ih := length_decodeDelim_mul_two t
      simp only [decodeDelim, List.length_cons]
      omega
termination_by u.length

private theorem decodeDelim_delimit_append (w pad : List Bool) :
    decodeDelim (delimit w ++ pad) = w := by
  induction w with
  | nil => simp [delimit, decodeDelim]
  | cons b t ih => simp [delimit, decodeDelim, ih]

private def parseChunksAux : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | fuel + 1, l =>
      match undelimit l with
      | none => []
      | some (chunk, rest) => decodeDelim chunk :: parseChunksAux fuel rest

private def parseChunks (r : List Bool) : List (List Bool) :=
  parseChunksAux r.length r

private theorem parseChunksAux_flatten_delimit (cs : List (List Bool)) (fuel : ℕ)
    (hfuel : cs.length ≤ fuel) :
    parseChunksAux fuel (cs.map delimit).flatten = cs.map decodeDelim := by
  induction cs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons c t ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          simp only [List.map_cons, List.flatten_cons, parseChunksAux, undelimit_delimit]
          rw [ih fuel (by simp at hfuel; omega)]

private theorem parseChunks_flatten_delimit (cs : List (List Bool)) :
    parseChunks (cs.map delimit).flatten = cs.map decodeDelim :=
  parseChunksAux_flatten_delimit cs _ (length_le_length_flatten_delimit cs)

private def phEval (R' : List Bool × List Bool → Bool) (x : List Bool) (m : ℕ) :
    (d : ℕ) → Bool → List (List Bool) → Bool
  | 0, _, cs => R' (x, (cs.map delimit).flatten)
  | d + 1, true, cs =>
      (List.range (2 ^ m)).any fun j => phEval R' x m d false (cs ++ [cnt m j])
  | d + 1, false, cs =>
      (List.range (2 ^ m)).all fun j => phEval R' x m d true (cs ++ [cnt m j])

private def phPartial (R' : List Bool × List Bool → Bool) (x : List Bool) (m d : ℕ)
    (pol : Bool) (cs : List (List Bool)) (t : ℕ) : Bool :=
  if pol then
    (List.range t).any fun j => phEval R' x m d false (cs ++ [cnt m j])
  else
    (List.range t).all fun j => phEval R' x m d true (cs ++ [cnt m j])

private theorem phPartial_zero (R' : List Bool × List Bool → Bool) (x : List Bool) (m d : ℕ)
    (pol : Bool) (cs : List (List Bool)) :
    phPartial R' x m d pol cs 0 = !pol := by
  cases pol <;> rfl

private theorem phPartial_succ (R' : List Bool × List Bool → Bool) (x : List Bool) (m d : ℕ)
    (pol : Bool) (cs : List (List Bool)) (t : ℕ) :
    phPartial R' x m d pol cs (t + 1) =
      if pol then phPartial R' x m d true cs t || phEval R' x m d false (cs ++ [cnt m t])
      else phPartial R' x m d false cs t && phEval R' x m d true (cs ++ [cnt m t]) := by
  cases pol <;> simp [phPartial, List.range_succ]

private theorem phPartial_full (R' : List Bool × List Bool → Bool) (x : List Bool) (m d : ℕ)
    (pol : Bool) (cs : List (List Bool)) :
    phPartial R' x m d pol cs (2 ^ m) = phEval R' x m (d + 1) pol cs := by
  cases pol <;> rfl

private theorem phEval_iff_altQuant (p : Polynomial ℕ)
    (R : List Bool × List (List Bool) → Bool) (x : List Bool) :
    ∀ (d : ℕ) (pol : Bool) (cs : List (List Bool)),
      phEval (fun q => R (q.1, parseChunks q.2)) x (2 * p.eval x.length + 1) d pol cs = true ↔
        AltQuant (fun n => p.eval n) d pol
          (fun q => R (q.1, cs.map decodeDelim ++ q.2)) x := by
  intro d
  induction d with
  | zero =>
      intro pol cs
      simp only [phEval, AltQuant, parseChunks_flatten_delimit, List.append_nil]
  | succ d ih =>
      intro pol cs
      set B := p.eval x.length
      set m := 2 * B + 1
      cases pol with
      | true =>
          simp only [phEval, AltQuant, List.any_eq_true, List.mem_range]
          constructor
          · rintro ⟨j, _, hj⟩
            have hih := (ih false (cs ++ [cnt m j])).mp hj
            refine ⟨decodeDelim (cnt m j), ?_, ?_⟩
            · have h2 := length_decodeDelim_mul_two (cnt m j)
              rw [length_cnt] at h2
              omega
            · simpa [List.map_append, List.append_assoc] using hih
          · rintro ⟨w, hw, hA⟩
            let u : List Bool := delimit w ++ List.replicate (2 * B - 2 * w.length) false
            have hu_len : u.length = m := by
              simp only [u, List.length_append, length_delimit, List.length_replicate, m]
              omega
            obtain ⟨j, hj, hcnt⟩ := exists_cnt m u hu_len
            refine ⟨j, hj, (ih false (cs ++ [cnt m j])).mpr ?_⟩
            have hdec : decodeDelim (cnt m j) = w := by
              rw [hcnt]; exact decodeDelim_delimit_append w _
            simpa [List.map_append, List.append_assoc, hdec] using hA
      | false =>
          simp only [phEval, AltQuant, List.all_eq_true, List.mem_range]
          constructor
          · intro hall w hw
            let u : List Bool := delimit w ++ List.replicate (2 * B - 2 * w.length) false
            have hu_len : u.length = m := by
              simp only [u, List.length_append, length_delimit, List.length_replicate, m]
              omega
            obtain ⟨j, hj, hcnt⟩ := exists_cnt m u hu_len
            have hih := (ih true (cs ++ [cnt m j])).mp (hall j hj)
            have hdec : decodeDelim (cnt m j) = w := by
              rw [hcnt]; exact decodeDelim_delimit_append w _
            simpa [List.map_append, List.append_assoc, hdec] using hih
          · intro hall j _
            refine (ih true (cs ++ [cnt m j])).mpr ?_
            have hlen : (decodeDelim (cnt m j)).length ≤ B := by
              have h2 := length_decodeDelim_mul_two (cnt m j)
              rw [length_cnt] at h2
              omega
            simpa [List.map_append, List.append_assoc] using hall (decodeDelim (cnt m j)) hlen

/-! ### Part 2: Polynomial-time `FinTM2` wrapper for `R(x, parseChunks r)` -/

section WrapTM

open MetaMathlibExt.TM2Program

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private theorem delimit_encSnd (a : List Bool) :
    delimit (Converter.encSnd a) = Converter.encFst a ++ [false] := by
  induction a with
  | nil => rfl
  | cons b t ih =>
      simp only [Converter.encSnd, Converter.encFst, List.flatMap_cons, List.cons_append,
        List.nil_append, delimit] at ih ⊢
      rw [ih]

private theorem bitEncode_pair_listBool (a b : List Bool) :
    bitEncode (a, b) = Converter.encFst a ++ false :: Converter.encSnd b := by
  change delimit (bitEncode a) ++ bitEncode b = _
  rw [Converter.bitEncode_list, Converter.bitEncode_list, delimit_encSnd]
  simp [List.append_assoc]

private theorem bitEncode_list_listBool_cons (w : List Bool) (ws : List (List Bool)) :
    bitEncode (w :: ws) = Converter.encFst w ++ false :: bitEncode ws := by
  change delimit (bitEncode w) ++ bitEncode ws = _
  rw [Converter.bitEncode_list, delimit_encSnd]
  simp [List.append_assoc]

private theorem bitEncode_pair_listBool_list (x : List Bool) (ws : List (List Bool)) :
    bitEncode (x, ws) = Converter.encFst x ++ false :: bitEncode ws := by
  change delimit (bitEncode x) ++ bitEncode ws = _
  rw [Converter.bitEncode_list, delimit_encSnd]
  simp [List.append_assoc]

private inductive WStk
  | inp | out | xStk | rBuf | rStk | cBuf | cStk | flatW
  deriving DecidableEq

private instance : Fintype WStk where
  elems := {.inp, .out, .xStk, .rBuf, .rStk, .cBuf, .cStk, .flatW}
  complete x := by cases x <;> simp

private inductive WLab
  | readX | readR | revR
  | undel | undelBit | revC | decC | decCBit | drainC
  | emitWs | emitXInit | emitX | readOut | clean | done
  deriving DecidableEq

private def wLabList : List WLab :=
  [.readX, .readR, .revR, .undel, .undelBit, .revC, .decC, .decCBit, .drainC,
   .emitWs, .emitXInit, .emitX, .readOut, .clean, .done]

private instance : Fintype WLab :=
  Fintype.ofList wLabList fun l => by cases l <;> simp [wLabList]

private abbrev WK (M : FinTM2) := M.K ⊕ WStk
private abbrev WΛ (M : FinTM2) := M.Λ ⊕ WLab
private abbrev Wσ (M : FinTM2) := M.σ × Option (Option Bool) × Bool

private abbrev WΓ (M : FinTM2) : WK M → Type
  | .inl k => M.Γ k
  | .inr .flatW => Option Bool
  | .inr _ => Bool

private local instance (M : FinTM2) : Flag (Wσ M) where
  tag b := (M.initialState, if b then some none else none, false)
  untag s := s.2.1.isSome
  untag_tag b := by cases b <;> rfl

private structure WHost where
  inp : List Bool := []
  out : List Bool := []
  xStk : List Bool := []
  rBuf : List Bool := []
  rStk : List Bool := []
  cBuf : List Bool := []
  cStk : List Bool := []
  flatW : List (Option Bool) := []

private def WHost.maxWork (h : WHost) : ℕ :=
  max h.inp.length <| max h.xStk.length <| max h.rBuf.length <| max h.rStk.length <|
    max h.cBuf.length <| max h.cStk.length h.flatW.length

private def wStk (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : WHost) : ∀ k : WK M, List (WΓ M k)
  | .inl k => S k
  | .inr .inp => h.inp
  | .inr .out => h.out
  | .inr .xStk => h.xStk
  | .inr .rBuf => h.rBuf
  | .inr .rStk => h.rStk
  | .inr .cBuf => h.cBuf
  | .inr .cStk => h.cStk
  | .inr .flatW => h.flatW

private theorem update_wStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : WHost) (k : M.K)
    (l : List (M.Γ k)) :
    Function.update (wStk M S h) (.inl k) l = wStk M (Function.update S k l) h := by
  funext j; cases j with
  | inl j =>
      by_cases hjk : j = k
      · subst hjk; simp [wStk]
      · simp [wStk, hjk]
  | inr j => cases j <;> simp [wStk]

private noncomputable def wWorkStks (M : FinTM2) : List (WK M) :=
  (Finset.univ : Finset M.K).toList.map Sum.inl ++
    [.inr .inp, .inr .xStk, .inr .rBuf, .inr .rStk, .inr .cBuf, .inr .cStk, .inr .flatW]

private theorem wWorkStks_nodup (M : FinTM2) : (wWorkStks M).Nodup := by
  unfold wWorkStks
  rw [List.nodup_append]
  refine ⟨(Finset.nodup_toList _).map Sum.inl_injective, by simp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hxy

private theorem mem_wWorkStks_iff (M : FinTM2) (k : WK M) :
    k ∈ wWorkStks M ↔ k ≠ .inr .out := by
  cases k with
  | inl j => simp [wWorkStks]
  | inr j => cases j <;> simp [wWorkStks]

private def liftW (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftW M q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftW M q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftW M q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftW M q₁) (liftW M q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .load f q => .load (fun s => (f s.1, s.2)) (liftW M q)
  | .halt => .goto (fun _ => .inr .readOut)

private noncomputable def wrapProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    WΛ M → TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
  | .inl l => liftW M (M.m l)
  | .inr .readX =>
      .pop (.inr .inp) (fun s o => (s.1, o.map some, s.2.2)) <|
        .branch (fun s => s.2.1 == some (some true))
          (.pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s o => (s.1, o.map some, o.getD false)) <|
            .push (.inr .xStk) (fun s => s.2.2) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .goto fun _ => .inr .readX)
          (.goto fun _ => .inr .readR)
  | .inr .readR =>
      .pop (.inr .inp) (fun s o => (s.1, o.map some, s.2.2)) <|
        .branch (fun s => s.2.1.isSome)
          (.pop (.inr .inp) (fun s o => (s.1, o.map some, o.getD false)) <|
            .push (.inr .rBuf) (fun s => s.2.2) <|
            .pop (.inr .inp) (fun s _ => s) <|
            .goto fun _ => .inr .readR)
          (.goto fun _ => .inr .revR)
  | .inr .revR =>
      .pop (.inr .rBuf) (fun s o => (s.1, o.map some, o.getD false)) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inr .rStk) (fun s => s.2.2) (.goto fun _ => .inr .revR))
          (.goto fun _ => .inr .undel)
  | .inr .undel =>
      .pop (.inr .rStk) (fun s o => (s.1, o.map some, o.getD false)) <|
        .branch (fun s => s.2.1.isSome)
          (.branch (fun s => s.2.2)
            (.goto fun _ => .inr .undelBit)
            (.goto fun _ => .inr .revC))
          (.goto fun _ => .inr .emitWs)
  | .inr .undelBit =>
      .pop (.inr .rStk) (fun s o => (s.1, o.map some, o.getD false)) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inr .cBuf) (fun s => s.2.2) (.goto fun _ => .inr .undel))
          (.goto fun _ => .inr .emitWs)
  | .inr .revC =>
      .pop (.inr .cBuf) (fun s o => (s.1, o.map some, o.getD false)) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inr .cStk) (fun s => s.2.2) (.goto fun _ => .inr .revC))
          (.goto fun _ => .inr .decC)
  | .inr .decC =>
      .pop (.inr .cStk) (fun s o => (s.1, o.map some, o.getD false)) <|
        .branch (fun s => s.2.1 == some (some true))
          (.goto fun _ => .inr .decCBit)
          (.push (.inr .flatW) (fun _ => none) (.goto fun _ => .inr .drainC))
  | .inr .decCBit =>
      .pop (.inr .cStk) (fun s o => (s.1, o.map some, o.getD false)) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inr .flatW) (fun s => some s.2.2) (.goto fun _ => .inr .decC))
          (.push (.inr .flatW) (fun _ => none) (.goto fun _ => .inr .undel))
  | .inr .drainC =>
      .pop (.inr .cStk) (fun s o => (s.1, o.map some, s.2.2)) <|
        .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr .drainC)
          (.goto fun _ => .inr .undel)
  | .inr .emitWs =>
      .pop (.inr .flatW) (fun s o => (s.1, o, s.2.2)) <|
        .branch (fun s => s.2.1.isSome)
          (.branch (fun s => (s.2.1.getD none).isSome)
            (.push (.inl M.k₀) (fun _ => eIn false) <|
              .push (.inl M.k₀) (fun _ => eIn true) <|
              .push (.inl M.k₀) (fun s => eIn ((s.2.1.getD none).getD false)) <|
              .push (.inl M.k₀) (fun _ => eIn true) <|
              .push (.inl M.k₀) (fun _ => eIn true) <|
              .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitWs))
            (.push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitWs)))
          (.goto fun _ => .inr .emitXInit)
  | .inr .emitXInit =>
      .push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitX)
  | .inr .emitX =>
      .pop (.inr .xStk) (fun s o => (s.1, o.map some, o.getD false)) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inl M.k₀) (fun _ => eIn false) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .push (.inl M.k₀) (fun s => eIn s.2.2) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitX))
          (.load (fun s => (s.1, none, false)) (.goto fun _ => .inl M.main))
  | .inr .readOut =>
      .pop (.inl M.k₁) (fun s o => (s.1, none, (o.map eOut).getD false)) <|
        .push (.inr .out) (fun s => s.2.2) (.goto fun _ => .inr .clean)
  | .inr .clean =>
      cleanS (wWorkStks M) (.inr .clean) (.inr .done)
  | .inr .done =>
      .load (fun s => (s.1, none, false)) .halt

private noncomputable def wrapTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    FinTM2 where
  K := WK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := WΓ M
  Λ := WΛ M
  main := .inr .readX
  σ := Wσ M
  initialState := (M.initialState, none, false)
  m := wrapProg M eIn eOut

private abbrev WRun (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :=
  Run (wrapProg M eIn eOut)

private abbrev WRunLe (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :=
  RunLe (wrapProg M eIn eOut)

private def flatEncWs : List (List Bool) → List (Option Bool)
  | [] => []
  | w :: ws => flatEncWs ws ++ (none :: w.reverse.map some)

private theorem wClean_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (m : ℕ) (v : Wσ M) (h : WHost) (hh : h.maxWork ≤ m) :
    WRunLe M eIn eOut (m + 2)
      ⟨some (.inr .clean), v, wStk M (fun _ => []) h⟩
      ⟨none, (M.initialState, none, false), wStk M (fun _ => []) { out := h.out }⟩ := by
  have hcl := clean_run (M := wrapProg M eIn eOut) (ks := wWorkStks M)
    (self := .inr .clean) (next := .inr .done) rfl (wWorkStks_nodup M) m v
    (wStk M (fun _ => []) h) (by
      intro k hk
      cases k with
      | inl j => simp [wStk]
      | inr j =>
          cases j <;> simp [wWorkStks] at hk
          all_goals
            simp only [wStk, WHost.maxWork] at hh ⊢
            omega)
  have hcl' : WRunLe M eIn eOut (m + 1)
      ⟨some (.inr .clean), v, wStk M (fun _ => []) h⟩
      ⟨some (.inr .done), (M.initialState, none, false),
        wStk M (fun _ => []) { out := h.out }⟩ := by
    convert hcl using 2
    · rfl
    · funext k
      split_ifs with hk
      · cases k with
        | inl j => simp [wStk]
        | inr j =>
            rw [mem_wWorkStks_iff] at hk
            cases j <;> simp_all [wStk]
      · rw [mem_wWorkStks_iff, not_not] at hk
        subst hk
        simp [wStk]
  have hdone : WRun M eIn eOut 1
      ⟨some (.inr .done), (M.initialState, none, false), wStk M (fun _ => []) { out := h.out }⟩
      ⟨none, (M.initialState, none, false), wStk M (fun _ => []) { out := h.out }⟩ := by
    refine Run.single ?_
    simp [wrapProg, TM2.stepAux]
  exact hcl'.trans (hdone.le le_rfl)

private theorem wStep_upd (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : WHost) :
    (∀ l, Function.update (wStk M S h) (.inr .inp) l = wStk M S { h with inp := l }) ∧
    (∀ l, Function.update (wStk M S h) (.inr .out) l = wStk M S { h with out := l }) ∧
    (∀ l, Function.update (wStk M S h) (.inr .xStk) l = wStk M S { h with xStk := l }) ∧
    (∀ l, Function.update (wStk M S h) (.inr .rBuf) l = wStk M S { h with rBuf := l }) ∧
    (∀ l, Function.update (wStk M S h) (.inr .rStk) l = wStk M S { h with rStk := l }) ∧
    (∀ l, Function.update (wStk M S h) (.inr .cBuf) l = wStk M S { h with cBuf := l }) ∧
    (∀ l, Function.update (wStk M S h) (.inr .cStk) l = wStk M S { h with cStk := l }) ∧
    (∀ l, Function.update (wStk M S h) (.inr .flatW) l = wStk M S { h with flatW := l }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro l; funext j
    cases j with
    | inl k => simp [wStk]
    | inr k => cases k <;> simp [wStk]

private theorem wReadX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (x rest : List Bool) (h : WHost) (v : M.σ) (o : Option (Option Bool) × Bool) :
    ∃ o', WRun M eIn eOut (x.length + 1)
      ⟨some (.inr .readX), (v, o),
        wStk M (fun _ => []) { h with inp := Converter.encFst x ++ false :: rest }⟩
      ⟨some (.inr .readR), (v, o'),
        wStk M (fun _ => []) { h with inp := rest, xStk := x.reverse ++ h.xStk }⟩ := by
  induction x generalizing h o with
  | nil =>
      refine ⟨(some (some false), o.2), Run.single ?_⟩
      simp [wrapProg, Converter.encFst, TM2.stepAux, wStk, wStep_upd]
  | cons b t ih =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .readX), (v, o),
            wStk M (fun _ => []) { h with inp := Converter.encFst (b :: t) ++ false :: rest }⟩ =
          some ⟨some (.inr .readX), (v, some (some b), b),
            wStk M (fun _ => [])
              { h with inp := Converter.encFst t ++ false :: rest, xStk := b :: h.xStk }⟩ := by
        simp [TM2.step, wrapProg, Converter.encFst, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨o', hih⟩ := ih { h with xStk := b :: h.xStk } (some (some b), b)
      refine ⟨o', ?_⟩
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem wReadR_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (r : List Bool) (h : WHost) (v : M.σ) (o : Option (Option Bool) × Bool) :
    ∃ o', WRun M eIn eOut (r.length + 1)
      ⟨some (.inr .readR), (v, o), wStk M (fun _ => []) { h with inp := Converter.encSnd r }⟩
      ⟨some (.inr .revR), (v, o'),
        wStk M (fun _ => []) { h with inp := [], rBuf := r.reverse ++ h.rBuf }⟩ := by
  induction r generalizing h o with
  | nil =>
      refine ⟨(none, o.2), Run.single ?_⟩
      simp [wrapProg, Converter.encSnd, TM2.stepAux, wStk, wStep_upd]
  | cons b t ih =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .readR), (v, o),
            wStk M (fun _ => []) { h with inp := Converter.encSnd (b :: t) }⟩ =
          some ⟨some (.inr .readR), (v, some (some b), b),
            wStk M (fun _ => []) { h with inp := Converter.encSnd t, rBuf := b :: h.rBuf }⟩ := by
        simp [TM2.step, wrapProg, Converter.encSnd, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨o', hih⟩ := ih { h with rBuf := b :: h.rBuf } (some (some b), b)
      refine ⟨o', ?_⟩
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem wRevR_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (rb : List Bool) (h : WHost) (v : M.σ) (o : Option (Option Bool) × Bool) :
    ∃ o', WRun M eIn eOut (rb.length + 1)
      ⟨some (.inr .revR), (v, o), wStk M (fun _ => []) { h with rBuf := rb }⟩
      ⟨some (.inr .undel), (v, o'),
        wStk M (fun _ => []) { h with rBuf := [], rStk := rb.reverse ++ h.rStk }⟩ := by
  induction rb generalizing h o with
  | nil =>
      refine ⟨(none, false), Run.single ?_⟩
      simp [wrapProg, TM2.stepAux, wStk, wStep_upd]
  | cons b t ih =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .revR), (v, o), wStk M (fun _ => []) { h with rBuf := b :: t }⟩ =
          some ⟨some (.inr .revR), (v, some (some b), b),
            wStk M (fun _ => []) { h with rBuf := t, rStk := b :: h.rStk }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨o', hih⟩ := ih { h with rStk := b :: h.rStk } (some (some b), b)
      refine ⟨o', ?_⟩
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem wRevC_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cb : List Bool) (h : WHost) (v : M.σ) (o : Option (Option Bool) × Bool) :
    ∃ o', WRun M eIn eOut (cb.length + 1)
      ⟨some (.inr .revC), (v, o), wStk M (fun _ => []) { h with cBuf := cb }⟩
      ⟨some (.inr .decC), (v, o'),
        wStk M (fun _ => []) { h with cBuf := [], cStk := cb.reverse ++ h.cStk }⟩ := by
  induction cb generalizing h o with
  | nil =>
      refine ⟨(none, false), Run.single ?_⟩
      simp [wrapProg, TM2.stepAux, wStk, wStep_upd]
  | cons b t ih =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .revC), (v, o), wStk M (fun _ => []) { h with cBuf := b :: t }⟩ =
          some ⟨some (.inr .revC), (v, some (some b), b),
            wStk M (fun _ => []) { h with cBuf := t, cStk := b :: h.cStk }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨o', hih⟩ := ih { h with cStk := b :: h.cStk } (some (some b), b)
      refine ⟨o', ?_⟩
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem wDrainC_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List Bool) (h : WHost) (v : M.σ) (o : Option (Option Bool) × Bool) :
    ∃ o', WRun M eIn eOut (cs.length + 1)
      ⟨some (.inr .drainC), (v, o), wStk M (fun _ => []) { h with cStk := cs }⟩
      ⟨some (.inr .undel), (v, o'), wStk M (fun _ => []) { h with cStk := [] }⟩ := by
  induction cs generalizing o with
  | nil =>
      refine ⟨(none, o.2), Run.single ?_⟩
      simp [wrapProg, TM2.stepAux, wStk, wStep_upd]
  | cons b t ih =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .drainC), (v, o), wStk M (fun _ => []) { h with cStk := b :: t }⟩ =
          some ⟨some (.inr .drainC), (v, some (some b), o.2),
            wStk M (fun _ => []) { h with cStk := t }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨o', hih⟩ := ih (some (some b), o.2)
      refine ⟨o', ?_⟩
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem wDecC_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List Bool) (h : WHost) (v : M.σ) (o : Option (Option Bool) × Bool) :
    ∃ s ≤ cs.length + 2, ∃ o', WRun M eIn eOut s
      ⟨some (.inr .decC), (v, o), wStk M (fun _ => []) { h with cStk := cs }⟩
      ⟨some (.inr .undel), (v, o'),
        wStk M (fun _ => [])
          { h with
            cStk := [], flatW := (none :: (decodeDelim cs).reverse.map some) ++ h.flatW }⟩ := by
  match cs with
  | [] =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .decC), (v, o), wStk M (fun _ => []) { h with cStk := [] }⟩ =
          some ⟨some (.inr .drainC), (v, none, false),
            wStk M (fun _ => []) { h with cStk := [], flatW := none :: h.flatW }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨o', h2⟩ := wDrainC_run M eIn eOut [] { h with flatW := none :: h.flatW } v
        (none, false)
      exact ⟨2, by simp, o', by simpa [decodeDelim] using Run.head h1 h2⟩
  | false :: t =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .decC), (v, o), wStk M (fun _ => []) { h with cStk := false :: t }⟩ =
          some ⟨some (.inr .drainC), (v, some (some false), false),
            wStk M (fun _ => []) { h with cStk := t, flatW := none :: h.flatW }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨o', h2⟩ := wDrainC_run M eIn eOut t { h with flatW := none :: h.flatW } v
        (some (some false), false)
      refine ⟨t.length + 2, by simp, o', ?_⟩
      simpa [decodeDelim, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 h2
  | [true] =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .decC), (v, o), wStk M (fun _ => []) { h with cStk := [true] }⟩ =
          some ⟨some (.inr .decCBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with cStk := [] }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      have h2 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .decCBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with cStk := [] }⟩ =
          some ⟨some (.inr .undel), (v, none, false),
            wStk M (fun _ => []) { h with cStk := [], flatW := none :: h.flatW }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      exact ⟨2, by simp, (none, false), by
        simpa [decodeDelim] using
          Run.head h1 (Run.single (Option.some.inj (by simpa [TM2.step] using h2)))⟩
  | true :: b :: t =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .decC), (v, o), wStk M (fun _ => []) { h with cStk := true :: b :: t }⟩ =
          some ⟨some (.inr .decCBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with cStk := b :: t }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      have h2 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .decCBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with cStk := b :: t }⟩ =
          some ⟨some (.inr .decC), (v, some (some b), b),
            wStk M (fun _ => []) { h with cStk := t, flatW := some b :: h.flatW }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      obtain ⟨s, hs, o', hrec⟩ := wDecC_run M eIn eOut t { h with flatW := some b :: h.flatW }
        v (some (some b), b)
      refine ⟨s + 2, by simp only [List.length_cons]; omega, o', ?_⟩
      simpa [decodeDelim, List.reverse_cons, List.map_append, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 (Run.head h2 hrec)
termination_by cs.length

private theorem wUndelOne_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (l : List Bool) (h : WHost) (v : M.σ) (o : Option (Option Bool) × Bool) :
    match undelimit l with
    | none =>
        ∃ s ≤ l.length + 1, ∃ o' cb', cb'.length ≤ h.cBuf.length + l.length ∧
          WRun M eIn eOut s
            ⟨some (.inr .undel), (v, o), wStk M (fun _ => []) { h with rStk := l }⟩
            ⟨some (.inr .emitWs), (v, o'), wStk M (fun _ => []) { h with rStk := [], cBuf := cb' }⟩
    | some (chunk, rest) =>
        ∃ o', WRun M eIn eOut (2 * chunk.length + 1)
          ⟨some (.inr .undel), (v, o), wStk M (fun _ => []) { h with rStk := l }⟩
          ⟨some (.inr .revC), (v, o'),
            wStk M (fun _ => []) { h with rStk := rest, cBuf := chunk.reverse ++ h.cBuf }⟩ := by
  match l with
  | [] =>
      simp only [undelimit]
      refine ⟨1, by simp, (none, false), h.cBuf, by simp, Run.single ?_⟩
      simp [wrapProg, TM2.stepAux, wStk, wStep_upd]
  | false :: rest =>
      simp only [undelimit]
      refine ⟨(some (some false), false), Run.single ?_⟩
      simp [wrapProg, TM2.stepAux, wStk, wStep_upd]
  | [true] =>
      simp only [undelimit]
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .undel), (v, o), wStk M (fun _ => []) { h with rStk := [true] }⟩ =
          some ⟨some (.inr .undelBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with rStk := [] }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      have h2 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .undelBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with rStk := [] }⟩ =
          some ⟨some (.inr .emitWs), (v, none, false),
            wStk M (fun _ => []) { h with rStk := [] }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      exact ⟨2, by simp, (none, false), h.cBuf, by simp,
        Run.head h1 (Run.single (Option.some.inj (by simpa [TM2.step] using h2)))⟩
  | true :: b :: rest =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .undel), (v, o), wStk M (fun _ => []) { h with rStk := true :: b :: rest }⟩ =
          some ⟨some (.inr .undelBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with rStk := b :: rest }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      have h2 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .undelBit), (v, some (some true), true),
            wStk M (fun _ => []) { h with rStk := b :: rest }⟩ =
          some ⟨some (.inr .undel), (v, some (some b), b),
            wStk M (fun _ => []) { h with rStk := rest, cBuf := b :: h.cBuf }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, wStep_upd]
      have hih := wUndelOne_run M eIn eOut rest { h with cBuf := b :: h.cBuf } v (some (some b), b)
      simp only [undelimit]
      cases hu : undelimit rest with
      | none =>
          simp only [hu, Option.map_none] at hih ⊢
          obtain ⟨s, hs, o', cb', hcb', hrec⟩ := hih
          refine ⟨s + 2, by simp only [List.length_cons]; omega, o', cb',
            by simp only [List.length_cons] at hcb' ⊢; omega, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hrec)
      | some p =>
          rcases p with ⟨chunk, rest'⟩
          simp only [hu, Option.map_some] at hih ⊢
          obtain ⟨o', hrec⟩ := hih
          refine ⟨o', ?_⟩
          simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.mul_succ,
            Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hrec)
termination_by l.length

private theorem undelimit_len :
    ∀ l a t, undelimit l = some (a, t) → 2 * a.length + 1 + t.length = l.length
  | [], _, _, h => by simp [undelimit] at h
  | false :: rest, a, t, h => by
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [Nat.add_comm]
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: rest, a, t, h => by
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨a', t'⟩, hrec, hpair⟩
      injection hpair with ha ht; subst ha; subst ht
      have := undelimit_len rest a' t' hrec
      simp only [List.length_cons] at this ⊢; omega

private theorem wParseAll_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (fuel : ℕ) (r : List Bool) (hfuel : r.length ≤ fuel) (h : WHost)
    (hcB : h.cBuf = []) (hcS : h.cStk = []) (v : M.σ) (o : Option (Option Bool) × Bool) :
    ∃ s ≤ 6 * r.length + 2, ∃ o' cb', cb'.length ≤ r.length ∧
      WRun M eIn eOut s
        ⟨some (.inr .undel), (v, o), wStk M (fun _ => []) { h with rStk := r }⟩
        ⟨some (.inr .emitWs), (v, o'),
          wStk M (fun _ => [])
            { h with
              rStk := []
              cBuf := cb'
              flatW := flatEncWs (parseChunksAux fuel r) ++ h.flatW }⟩ := by
  induction fuel generalizing r h o with
  | zero =>
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr0
      refine ⟨1, by simp, (none, false), [], by simp, Run.single ?_⟩
      simp [parseChunksAux, flatEncWs, wrapProg, TM2.stepAux, wStk, wStep_upd, hcB]
  | succ fuel ih =>
      rcases h with ⟨inp, out, xStk, rBuf, rStk, cBuf, cStk, flatW⟩
      simp only at hcB hcS; subst hcB; subst hcS
      let h : WHost := ⟨inp, out, xStk, rBuf, rStk, [], [], flatW⟩
      have hu := wUndelOne_run M eIn eOut r h v o
      cases hU : undelimit r with
      | none =>
          simp only [hU] at hu
          obtain ⟨s, hs, o', cb', hcb', hrun⟩ := hu
          refine ⟨s, by omega, o', cb', by simpa [h] using hcb', ?_⟩
          simpa [h, parseChunksAux, hU, flatEncWs] using hrun
      | some p =>
          rcases p with ⟨chunk, rest⟩
          simp only [hU] at hu
          obtain ⟨o1, hrun1⟩ := hu
          have hlen := undelimit_len r chunk rest hU
          simp only [h, List.append_nil] at hrun1
          obtain ⟨o2, hrun2⟩ := wRevC_run M eIn eOut chunk.reverse { h with rStk := rest } v o1
          simp only [h, List.append_nil, List.reverse_reverse, List.length_reverse] at hrun2
          obtain ⟨s3, hs3, o3, hrun3⟩ := wDecC_run M eIn eOut chunk { h with rStk := rest } v o2
          obtain ⟨s4, hs4, o4, cb', hcb', hrun4⟩ := ih rest (by omega)
            { h with flatW := (none :: (decodeDelim chunk).reverse.map some) ++ flatW }
            rfl rfl o3
          have htot := ((hrun1.trans hrun2).trans hrun3).trans hrun4
          have hst : { h with
              rStk := [], cBuf := cb',
              flatW := flatEncWs (parseChunksAux fuel rest) ++
                ((none :: (decodeDelim chunk).reverse.map some) ++ flatW) } =
              { h with
                rStk := [], cBuf := cb',
                flatW := flatEncWs (parseChunksAux (fuel + 1) r) ++ flatW } := by
            simp [parseChunksAux, hU, flatEncWs, List.append_assoc]
          rw [hst] at htot
          have hcb_le : cb'.length ≤ r.length := by omega
          exact ⟨_, by omega, o4, cb', hcb_le, htot⟩

private theorem wEmitWs_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ws : List (List Bool)) (acc : List (M.Γ M.k₀)) (h : WHost) (v : M.σ)
    (o : Option (Option Bool) × Bool) :
    ∃ o', WRun M eIn eOut ((flatEncWs ws).length + 1)
      ⟨some (.inr .emitWs), (v, o),
        wStk M (Function.update (fun _ => []) M.k₀ acc) { h with flatW := flatEncWs ws }⟩
      ⟨some (.inr .emitXInit), (v, o'),
        wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode ws).map eIn ++ acc))
          { h with flatW := [] }⟩ := by
  have hbits : ∀ (bs : List Bool) (tail : List (Option Bool)) (acc' : List (M.Γ M.k₀))
      (o0 : Option (Option Bool) × Bool),
      ∃ o', WRun M eIn eOut bs.length
        ⟨some (.inr .emitWs), (v, o0),
          wStk M (Function.update (fun _ => []) M.k₀ acc') { h with flatW := bs.map some ++ tail }⟩
        ⟨some (.inr .emitWs), (v, o'),
          wStk M (Function.update (fun _ => []) M.k₀
            ((Converter.encFst bs.reverse).map eIn ++ acc')) { h with flatW := tail }⟩ := by
    intro bs
    induction bs with
    | nil =>
        intro tail acc' o0
        refine ⟨o0, ?_⟩
        simp only [List.length_nil, List.map_nil, List.nil_append, List.reverse_nil,
          Converter.encFst, List.flatMap_nil]
        exact Run.zero _
    | cons b t ih =>
        intro tail acc' o0
        have h1 : TM2.step (wrapProg M eIn eOut)
            ⟨some (.inr .emitWs), (v, o0),
              wStk M (Function.update (fun _ => []) M.k₀ acc')
                { h with flatW := some b :: (t.map some ++ tail) }⟩ =
            some ⟨some (.inr .emitWs), (v, some (some b), o0.2),
              wStk M (Function.update (fun _ => []) M.k₀
                (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc'))
                { h with flatW := t.map some ++ tail }⟩ := by
          simp [TM2.step, wrapProg, TM2.stepAux, wStk, update_wStk_inl, wStep_upd,
            Function.update_idem]
        obtain ⟨o', hih⟩ := ih tail
          (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc')
          (some (some b), o0.2)
        have henc : (Converter.encFst t.reverse).map eIn ++
            (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc') =
            (Converter.encFst (b :: t).reverse).map eIn ++ acc' := by
          simp [Converter.encFst, List.reverse_cons, List.flatMap_append, List.map_append]
        rw [henc] at hih
        exact ⟨o', by simpa [List.length_cons, Nat.add_comm 1] using Run.head h1 hih⟩
  have hgen : ∀ (ws : List (List Bool)) (tail : List (Option Bool)) (acc' : List (M.Γ M.k₀))
      (o0 : Option (Option Bool) × Bool),
      ∃ o', WRun M eIn eOut (flatEncWs ws).length
        ⟨some (.inr .emitWs), (v, o0),
          wStk M (Function.update (fun _ => []) M.k₀ acc')
            { h with flatW := flatEncWs ws ++ tail }⟩
        ⟨some (.inr .emitWs), (v, o'),
          wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode ws).map eIn ++ acc'))
            { h with flatW := tail }⟩ := by
    intro ws
    induction ws with
    | nil =>
        intro tail acc' o0
        have hnil : bitEncode ([] : List (List Bool)) = [] := rfl
        refine ⟨o0, ?_⟩
        simp only [flatEncWs, hnil, List.length_nil, List.map_nil, List.nil_append]
        exact Run.zero _
    | cons w ws ih =>
        intro tail acc' o0
        obtain ⟨o1, hr1⟩ := ih ((none :: w.reverse.map some) ++ tail) acc' o0
        have hsep : TM2.step (wrapProg M eIn eOut)
            ⟨some (.inr .emitWs), (v, o1),
              wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode ws).map eIn ++ acc'))
                { h with flatW := none :: (w.reverse.map some ++ tail) }⟩ =
            some ⟨some (.inr .emitWs), (v, some none, o1.2),
              wStk M (Function.update (fun _ => []) M.k₀
                (eIn false :: ((bitEncode ws).map eIn ++ acc')))
                { h with flatW := w.reverse.map some ++ tail }⟩ := by
          simp [TM2.step, wrapProg, TM2.stepAux, wStk, update_wStk_inl, wStep_upd,
            Function.update_idem]
        obtain ⟨o2, hr2⟩ := hbits w.reverse tail
          (eIn false :: ((bitEncode ws).map eIn ++ acc')) (some none, o1.2)
        have henc : (Converter.encFst w.reverse.reverse).map eIn ++
            (eIn false :: ((bitEncode ws).map eIn ++ acc')) =
            (bitEncode (w :: ws)).map eIn ++ acc' := by
          rw [List.reverse_reverse, bitEncode_list_listBool_cons]
          simp [List.map_append, List.append_assoc]
        rw [henc] at hr2
        refine ⟨o2, ?_⟩
        have htot := hr1.trans (Run.head hsep hr2)
        simpa [flatEncWs, List.append_assoc, List.length_append, List.length_cons,
          List.length_map, List.length_reverse, Nat.add_assoc] using htot
  obtain ⟨o1, h1⟩ := hgen ws [] acc o
  simp only [List.append_nil] at h1
  have h2 : WRun M eIn eOut 1
      ⟨some (.inr .emitWs), (v, o1),
        wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode ws).map eIn ++ acc))
          { h with flatW := [] }⟩
      ⟨some (.inr .emitXInit), (v, none, o1.2),
        wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode ws).map eIn ++ acc))
          { h with flatW := [] }⟩ := by
    refine Run.single ?_
    simp [wrapProg, TM2.stepAux, wStk, wStep_upd]
  exact ⟨(none, o1.2), h1.trans h2⟩

private theorem wEmitX_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (xs : List Bool) (acc : List (M.Γ M.k₀)) (h : WHost) (v : M.σ)
    (o : Option (Option Bool) × Bool) :
    WRun M eIn eOut (xs.length + 1)
      ⟨some (.inr .emitX), (v, o),
        wStk M (Function.update (fun _ => []) M.k₀ acc) { h with xStk := xs }⟩
      ⟨some (.inl M.main), (v, none, false),
        wStk M (Function.update (fun _ => []) M.k₀ ((Converter.encFst xs.reverse).map eIn ++ acc))
          { h with xStk := [] }⟩ := by
  induction xs generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [wrapProg, Converter.encFst, TM2.stepAux, wStk, wStep_upd]
  | cons b t ih =>
      have h1 : TM2.step (wrapProg M eIn eOut)
          ⟨some (.inr .emitX), (v, o),
            wStk M (Function.update (fun _ => []) M.k₀ acc) { h with xStk := b :: t }⟩ =
          some ⟨some (.inr .emitX), (v, some (some b), b),
            wStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc))
              { h with xStk := t }⟩ := by
        simp [TM2.step, wrapProg, TM2.stepAux, wStk, update_wStk_inl, wStep_upd,
          Function.update_idem]
      have hih := ih (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc)
        (some (some b), b)
      have henc : (Converter.encFst t.reverse).map eIn ++
          (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc) =
          (Converter.encFst (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encFst, List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private def labW (M : FinTM2) : Option M.Λ → Option (WΛ M)
  | some l => some (.inl l)
  | none => some (.inr .readOut)

private def embW (M : FinTM2) (h : WHost) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (WΓ M) (WΛ M) (Wσ M) :=
  ⟨labW M c.l, (c.var, none, false), wStk M c.stk h⟩

private theorem stepAux_liftW (M : FinTM2) (h : WHost)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftW M q) (v, none, false) (wStk M S h) =
      embW M h (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftW, TM2.stepAux, update_wStk_inl]; exact ih v _
  | peek k f q ih => simp only [liftW, TM2.stepAux, wStk]; exact ih _ S
  | pop k f q ih => simp only [liftW, TM2.stepAux, wStk, update_wStk_inl]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
      simp only [liftW, TM2.stepAux]
      cases p v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [liftW, TM2.stepAux, embW, labW]
  | load f q ih => simp only [liftW, TM2.stepAux]; exact ih _ S
  | halt => simp [liftW, TM2.stepAux, embW, labW]

private theorem run_embW (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (h : WHost) {n : ℕ} {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (hrun : (flip bind (TM2.step M.m))^[n] (some c) = some c') :
    WRun M eIn eOut n (embW M h c) (embW M h c') := by
  refine TM2Composition.iter_sim (embW M h) (fun a b hab => ?_) n c c' hrun
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hab
  · simp only [TM2.step] at hab
    rw [← Option.some.inj hab]
    simp [TM2.step, embW, labW, wrapProg, stepAux_liftW]

private theorem length_flatEncWs_parseChunksAux (fuel : ℕ) (r : List Bool) :
    (flatEncWs (parseChunksAux fuel r)).length ≤ r.length := by
  induction fuel generalizing r with
  | zero => simp [parseChunksAux, flatEncWs]
  | succ fuel ih =>
      simp only [parseChunksAux]
      cases hU : undelimit r with
      | none => simp [flatEncWs]
      | some p =>
          rcases p with ⟨chunk, rest⟩
          have hlen := undelimit_len r chunk rest hU
          have hdec := length_decodeDelim_mul_two chunk
          have hrec := ih rest
          simp only [flatEncWs, List.length_append, List.length_cons, List.length_map,
            List.length_reverse]
          omega

private theorem length_bitEncode_parseChunksAux (fuel : ℕ) (r : List Bool) :
    (bitEncode (parseChunksAux fuel r)).length ≤ 6 * r.length := by
  induction fuel generalizing r with
  | zero =>
      have hnil : bitEncode ([] : List (List Bool)) = [] := rfl
      simp [parseChunksAux, hnil]
  | succ fuel ih =>
      simp only [parseChunksAux]
      cases hU : undelimit r with
      | none =>
          have hnil : bitEncode ([] : List (List Bool)) = [] := rfl
          simp [hnil]
      | some p =>
          rcases p with ⟨chunk, rest⟩
          rw [bitEncode_list_listBool_cons]
          have hlen := undelimit_len r chunk rest hU
          have hdec := length_decodeDelim_mul_two chunk
          have hrec := ih rest
          have hfst : (Converter.encFst (decodeDelim chunk)).length =
              6 * (decodeDelim chunk).length := by
            simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
              List.map_const', List.sum_replicate, smul_eq_mul]; omega
          simp only [List.length_append, List.length_cons, hfst]
          omega

private theorem isPolyTime_wrap {R : List Bool × List (List Bool) → Bool} (hR : IsPolyTime R) :
    IsPolyTime (fun p : List Bool × List Bool => R (p.1, parseChunks p.2)) := by
  obtain ⟨hRc⟩ := hR
  let M := hRc.tm
  let eIn := hRc.inputAlphabet.symm
  let eOut := hRc.outputAlphabet
  let timeP : Polynomial ℕ :=
    Polynomial.C 15 * Polynomial.X + hRc.time.comp (Polynomial.C 6 * Polynomial.X) +
      Polynomial.C 20
  refine ⟨{
    tm := wrapTM M eIn eOut
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timeP
    outputsFun := fun ⟨x, r⟩ => by
      let N := ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, r)).length
      have hN : N = 6 * x.length + 1 + 3 * r.length := by
        change (bitEncode (x, r)).length = _
        rw [bitEncode_pair_listBool, List.length_append, List.length_cons]
        have hfx : (Converter.encFst x).length = 6 * x.length := by
          simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]; omega
        have hsr : (Converter.encSnd r).length = 3 * r.length := by
          simp only [Converter.encSnd, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]; omega
        omega
      have hinit : initList (wrapTM M eIn eOut)
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, r)) =
          ⟨some (.inr .readX), (M.initialState, none, false),
            wStk M (fun _ => [])
              { inp := Converter.encFst x ++ false :: Converter.encSnd r }⟩ := by
        unfold initList wrapTM
        congr 1; funext j; cases j with
        | inl k => simp [wStk]
        | inr k =>
            cases k with
            | inp => exact bitEncode_pair_listBool x r
            | _ => simp [wStk]
      have hhalt : ∀ b : Bool, haltList (wrapTM M eIn eOut) [b] =
          ⟨none, (M.initialState, none, false), wStk M (fun _ => []) { out := [b] }⟩ := by
        intro b; unfold haltList wrapTM
        congr 1; funext j; cases j with
        | inl k => simp [wStk]
        | inr k => cases k <;> simp [wStk]
      suffices hmain : WRunLe M eIn eOut (timeP.eval N)
          (initList (wrapTM M eIn eOut)
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, r)))
          (haltList (wrapTM M eIn eOut) [R (x, parseChunks r)]) by
        exact {
          steps := Classical.choose hmain
          evals_in_steps := by
            have hrun := (Classical.choose_spec hmain).2
            change (flip bind (TM2.step (wrapProg M eIn eOut)))^[Classical.choose hmain]
              (some (initList (wrapTM M eIn eOut) _)) = Option.map (haltList (wrapTM M eIn eOut)) _
            erw [List.map_id, List.map_id, Option.map_some]
            exact hrun
          steps_le_m := (Classical.choose_spec hmain).1
        }
      rw [hinit, hhalt]
      obtain ⟨o1, h1⟩ := wReadX_run M eIn eOut x (Converter.encSnd r) {} M.initialState
        (none, false)
      obtain ⟨o2, h2⟩ := wReadR_run M eIn eOut r { xStk := x.reverse } M.initialState o1
      obtain ⟨o3, h3⟩ := wRevR_run M eIn eOut r.reverse { xStk := x.reverse } M.initialState o2
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      obtain ⟨s4, hs4, o4, cb', hcb', h4⟩ := wParseAll_run M eIn eOut r.length r le_rfl
        { xStk := x.reverse } rfl rfl M.initialState o3
      simp only [List.append_nil] at h4
      obtain ⟨o5, h5⟩ := wEmitWs_run M eIn eOut (parseChunks r) []
        { xStk := x.reverse, cBuf := cb' } M.initialState o4
      have hupd0 : Function.update (fun j : M.K => ([] : List (M.Γ j))) M.k₀ [] = fun _ => [] :=
        Function.update_eq_self M.k₀ (fun j : M.K => ([] : List (M.Γ j)))
      rw [hupd0] at h5
      simp only [List.append_nil] at h5
      have h6 : WRun M eIn eOut 1
          ⟨some (.inr .emitXInit), (M.initialState, o5),
            wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode (parseChunks r)).map eIn))
              { xStk := x.reverse, cBuf := cb' }⟩
          ⟨some (.inr .emitX), (M.initialState, o5),
            wStk M (Function.update (fun _ => []) M.k₀
              (eIn false :: (bitEncode (parseChunks r)).map eIn))
              { xStk := x.reverse, cBuf := cb' }⟩ := by
        refine Run.single ?_
        simp [wrapProg, TM2.stepAux, wStk, update_wStk_inl, Function.update_idem]
      have h7 := wEmitX_run M eIn eOut x.reverse
        (eIn false :: (bitEncode (parseChunks r)).map eIn)
        { cBuf := cb' } M.initialState o5
      simp only [List.reverse_reverse, List.length_reverse] at h7
      have henc : (Converter.encFst x).map eIn ++
          (eIn false :: (bitEncode (parseChunks r)).map eIn) =
          (bitEncode (x, parseChunks r)).map eIn := by
        rw [bitEncode_pair_listBool_list]; simp [List.map_append]
      rw [henc] at h7
      obtain ⟨⟨sSub, hsSub⟩, hsSub_le⟩ := hRc.outputsFun (x, parseChunks r)
      have hSubEmb := run_embW M eIn eOut { cBuf := cb' } hsSub
      have hinit_sub : embW M { cBuf := cb' }
          (initList M ((bitEncode (x, parseChunks r)).map eIn)) =
          ⟨some (.inl M.main), (M.initialState, none, false),
            wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode (x, parseChunks r)).map eIn))
              { cBuf := cb' }⟩ := by
        unfold embW initList
        congr 1; funext j; cases j with
        | inl k =>
            by_cases hk : k = M.k₀
            · subst hk; simp [wStk]
            · simp [wStk, hk]
        | inr k => cases k <;> rfl
      have hhalt_sub : embW M { cBuf := cb' }
          (haltList M ([R (x, parseChunks r)].map eOut.symm)) =
          ⟨some (.inr .readOut), (M.initialState, none, false),
            wStk M (Function.update (fun _ => []) M.k₁ [eOut.symm (R (x, parseChunks r))])
              { cBuf := cb' }⟩ := by
        unfold embW haltList
        congr 1; funext j; cases j with
        | inl k =>
            by_cases hk : k = M.k₁
            · subst hk; simp [wStk]
            · simp [wStk, hk]
        | inr k => cases k <;> rfl
      have hSubRun : WRun M eIn eOut sSub
          ⟨some (.inl M.main), (M.initialState, none, false),
            wStk M (Function.update (fun _ => []) M.k₀ ((bitEncode (x, parseChunks r)).map eIn))
              { cBuf := cb' }⟩
          ⟨some (.inr .readOut), (M.initialState, none, false),
            wStk M (Function.update (fun _ => []) M.k₁ [eOut.symm (R (x, parseChunks r))])
              { cBuf := cb' }⟩ := by
        rw [← hinit_sub, ← hhalt_sub]
        exact hSubEmb
      have h8 : WRun M eIn eOut 1
          ⟨some (.inr .readOut), (M.initialState, none, false),
            wStk M (Function.update (fun _ => []) M.k₁ [eOut.symm (R (x, parseChunks r))])
              { cBuf := cb' }⟩
          ⟨some (.inr .clean), (M.initialState, none, R (x, parseChunks r)),
            wStk M (fun _ => []) { out := [R (x, parseChunks r)], cBuf := cb' }⟩ := by
        refine Run.single ?_
        have hupd1 : Function.update
            (Function.update (fun j : M.K => ([] : List (M.Γ j))) M.k₁
              [eOut.symm (R (x, parseChunks r))])
            M.k₁ [] = fun _ => [] := by
          funext j; by_cases hj : j = M.k₁ <;> simp [hj]
        simp [wrapProg, TM2.stepAux, wStk, update_wStk_inl, wStep_upd, hupd1]
      have hcl := wClean_run M eIn eOut r.length (M.initialState, none, R (x, parseChunks r))
        { out := [R (x, parseChunks r)], cBuf := cb' }
        (by simp only [WHost.maxWork, List.length_nil]; omega)
      have hlen_in : (bitEncode (x, parseChunks r)).length ≤ 6 * N := by
        rw [bitEncode_pair_listBool_list, List.length_append, List.length_cons]
        have hfx : (Converter.encFst x).length = 6 * x.length := by
          simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]; omega
        have hws : (bitEncode (parseChunks r)).length ≤ 6 * r.length :=
          length_bitEncode_parseChunksAux r.length r
        omega
      have hsSub_N : sSub ≤ hRc.time.eval (6 * N) :=
        hsSub_le.trans (TM2Composition.eval_mono hRc.time hlen_in)
      have hflat_le : (flatEncWs (parseChunks r)).length ≤ r.length :=
        length_flatEncWs_parseChunksAux r.length r
      have htot := (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans
        (hSubRun.trans h8)).le le_rfl |>.trans hcl
      refine htot.mono ?_
      simp only [timeP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_comp]
      omega
  }⟩

end WrapTM

/-! ### Part 3: Multi-tape gadgets for alternating quantifier search in PSPACE -/

section MultiTapeGadgets

noncomputable section

/-- Tape helper: erasing the last element of a word at position `w.length`. -/
private theorem tapeOfList_erase_last (w : List Bool) (b : Bool) :
    Function.update (tapeOfList (w ++ [b])) (w.length : ℤ) none = tapeOfList w := by
  funext z
  by_cases hz : z = (w.length : ℤ)
  · subst hz
    simp only [Function.update_self]
    rw [tapeOfList_ofNat, List.getElem?_eq_none le_rfl]
  · simp only [Function.update_of_ne hz]
    rcases z with n | n
    · simp only [Int.ofNat_eq_natCast, tapeOfList_ofNat]
      by_cases hn : n < w.length
      · rw [List.getElem?_append_left hn]
      · have hne : n ≠ w.length := fun h => hz (by simp [h])
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · rfl

/-- 1-tape 1-state gadget: writes `[true]` onto an initially empty tape. -/
private def setTrueTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ => ⟨0, ![(some (some true), 0)], none, none⟩

private theorem transformsTapes_setTrue :
    MultiTapeTM.TransformsTapes setTrueTM
      (fun _ ws => ws 0 = [])
      (fun _ _ ws' e => ws' = ![[true]] ∧ e = [])
      1 (1 * (2 * 1 + 1)) := by
  refine transformsTapes_of_runFrom fun input ws h0 => ?_
  refine ⟨1, ![[true]], [], le_rfl, ⟨rfl, rfl⟩, ?_⟩
  rw [show setTrueTM.q₀ = () from rfl,
    show setTrueTM = MultiTapeTM.ofTr () _ from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr, Function.iterate_one,
    stepWith_of_state _ _ rfl]
  refine Cfg.ext rfl (by simp [Action.apply, wordsCfg]) ?_ ?_ (by simp [Action.apply, wordsCfg])
  · funext i
    obtain rfl : i = 0 := by omega
    simp only [Action.apply, wordsCfg, h0, Matrix.cons_val_zero]
    simpa using (tapeOfList_append_single ([] : List Bool) true).symm
  · funext i; fin_cases i; simp [Action.apply, wordsCfg]

/-- 2-tape 1-state gadget: combines `A` (tape 0) with `ANS` (tape 1) and clears `ANS`. -/
private def accUpdateTM (isExist : Bool) : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ r =>
    let a := (r 0).getD false
    let b := (r 1).getD false
    ⟨0, ![(some (some (if isExist then a || b else a && b)), 0), (some none, 0)], none, none⟩

private theorem transformsTapes_accUpdate (isExist : Bool) :
    MultiTapeTM.TransformsTapes (accUpdateTM isExist)
      (fun _ ws => ∃ a b, ws 0 = [a] ∧ ws 1 = [b])
      (fun _ ws ws' e => ∀ a b, ws 0 = [a] → ws 1 = [b] →
        ws' = ![[if isExist then a || b else a && b], []] ∧ e = [])
      1 (2 * (2 * 1 + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨a, b, h0, h1⟩ => ?_
  refine ⟨1, ![[if isExist then a || b else a && b], []], [], le_rfl, ?_, ?_⟩
  · intro a' b' h0' h1'
    rw [h0] at h0'; rw [h1] at h1'
    injection h0' with ha; injection h1' with hb; subst ha; subst hb
    exact ⟨rfl, rfl⟩
  rw [show (accUpdateTM isExist).q₀ = () from rfl,
    show accUpdateTM isExist = MultiTapeTM.ofTr () _ from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr, Function.iterate_one,
    stepWith_of_state _ _ rfl]
  refine Cfg.ext rfl (by simp [Action.apply, wordsCfg]) ?_ ?_ (by simp [Action.apply, wordsCfg])
  · funext i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [Action.apply, Cfg.workTapeSymbols, wordsCfg, h0, h1, tapeOfList_zero,
        Matrix.cons_val_zero]
      have hupd : Function.update (tapeOfList [a]) (0 : ℤ)
          (some (if isExist then a || b else a && b)) =
          tapeOfList [if isExist then a || b else a && b] := by
        funext z
        rcases z with (_ | n) | n
        · simp [tapeOfList_zero]
        · have hne : Int.ofNat (n + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
          rw [Function.update_of_ne hne]
          change tapeOfList [a] (↑(n + 1)) = tapeOfList _ (↑(n + 1))
          rw [tapeOfList_ofNat, tapeOfList_ofNat]
          rfl
        · rfl
      exact hupd
    · simp only [Action.apply, wordsCfg, h1, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact tapeOfList_update_none_zero [b] (by simp)
  · funext i; fin_cases i <;> simp [Action.apply, wordsCfg]

/-- 1-tape 2-state gadget: erases a word on tape 0 and returns to cell 0. -/
private inductive ClrState | goEnd | erLeft deriving DecidableEq

private instance : Fintype ClrState where
  elems := {.goEnd, .erLeft}
  complete q := by cases q <;> simp

private def clrTr : ClrState → Option Bool → (Fin 1 → Option Bool) → Action 1 Bool ClrState
  | .goEnd, _, r => match r 0 with
    | some _ => ⟨0, ![(none, 1)], none, some .goEnd⟩
    | none => ⟨0, ![(none, -1)], none, some .erLeft⟩
  | .erLeft, _, r => match r 0 with
    | some _ => ⟨0, ![(some none, -1)], none, some .erLeft⟩
    | none => ⟨0, ![(none, 1)], none, none⟩

private def clearTM : MultiTapeTM 1 Bool ClrState := MultiTapeTM.ofTr .goEnd clrTr

private def clrCfg {input : List Bool} (q : Option ClrState) (w : List Bool) (z : ℤ) :
    Cfg 1 Bool ClrState input :=
  ⟨q, ⟨1, by omega⟩, ![tapeOfList w], ![z], []⟩

private theorem clear_run {input : List Bool} (w : List Bool) :
    (Cslib.Turing.MultiTapeTM.stepWith clrTr)^[2 * w.length + 2]
      (clrCfg (input := input) (some .goEnd) w 0) = clrCfg none [] 0 := by
  have hwalk : ∀ i ≤ w.length,
      (Cslib.Turing.MultiTapeTM.stepWith clrTr)^[i] (clrCfg (input := input) (some .goEnd) w 0) =
        clrCfg (some .goEnd) w (i : ℕ) := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ih (by omega),
          stepWith_of_state _ _ rfl]
        have hr : (clrCfg (input := input) (some .goEnd) w (i : ℕ)).workTapeSymbols 0 =
            some w[i] := by simp [Cfg.workTapeSymbols, clrCfg]
        simp only [clrTr, hr]
        refine Cfg.ext rfl (by simp [Action.apply, clrCfg]) ?_ ?_ (by simp [Action.apply, clrCfg])
        · funext j; fin_cases j; simp [Action.apply, clrCfg]
        · funext j; fin_cases j; simp [Action.apply, clrCfg]
  have hturn : Cslib.Turing.MultiTapeTM.stepWith clrTr
      (clrCfg (input := input) (some .goEnd) w (w.length : ℕ)) =
      clrCfg (some .erLeft) w ((w.length : ℤ) - 1) := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (clrCfg (input := input) (some .goEnd) w (w.length : ℕ)).workTapeSymbols 0 =
        none := by
      simp [Cfg.workTapeSymbols, clrCfg]
    simp only [clrTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, clrCfg]) ?_ ?_ (by simp [Action.apply, clrCfg])
    · funext j; fin_cases j; simp [Action.apply, clrCfg]
    · funext j; fin_cases j; simp [Action.apply, clrCfg, sub_eq_add_neg]
  have her : ∀ u : List Bool,
      (Cslib.Turing.MultiTapeTM.stepWith clrTr)^[u.length]
        (clrCfg (input := input) (some .erLeft) u ((u.length : ℤ) - 1)) =
        clrCfg (some .erLeft) [] (-1) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u b ih =>
        have hstep : Cslib.Turing.MultiTapeTM.stepWith clrTr
            (clrCfg (input := input) (some .erLeft) (u ++ [b]) (((u ++ [b]).length : ℤ) - 1)) =
            clrCfg (some .erLeft) u ((u.length : ℤ) - 1) := by
          rw [stepWith_of_state _ _ rfl]
          have hpos : (((u ++ [b]).length : ℤ) - 1) = (u.length : ℤ) := by simp
          have hr : (clrCfg (input := input) (some .erLeft) (u ++ [b])
              (((u ++ [b]).length : ℤ) - 1)).workTapeSymbols 0 = some b := by
            simp [Cfg.workTapeSymbols, clrCfg]
          simp only [clrTr, hr]
          refine Cfg.ext rfl (by simp [Action.apply, clrCfg]) ?_ ?_ (by simp [Action.apply, clrCfg])
          · funext j
            obtain rfl : j = 0 := by omega
            simp only [Action.apply, clrCfg, hpos, Matrix.cons_val_zero]
            exact tapeOfList_erase_last u b
          · funext j
            obtain rfl : j = 0 := by omega
            simp [Action.apply, clrCfg, sub_eq_add_neg]
        have hlen : (u ++ [b]).length = u.length + 1 := by simp
        rw [show (Cslib.Turing.MultiTapeTM.stepWith clrTr)^[(u ++ [b]).length] =
              (Cslib.Turing.MultiTapeTM.stepWith clrTr)^[u.length + 1] by rw [hlen],
            Function.iterate_succ_apply, hstep, ih]
  have hend : Cslib.Turing.MultiTapeTM.stepWith clrTr
      (clrCfg (input := input) (some .erLeft) [] (-1)) = clrCfg none [] 0 := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (clrCfg (input := input) (some .erLeft) [] (-1)).workTapeSymbols 0 = none := rfl
    simp only [clrTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, clrCfg]) ?_ ?_ (by simp [Action.apply, clrCfg])
    · funext j; fin_cases j; simp [Action.apply, clrCfg]
    · funext j; fin_cases j; simp [Action.apply, clrCfg]
  rw [show 2 * w.length + 2 = 1 + w.length + 1 + w.length by omega,
    Function.iterate_add_apply, hwalk w.length le_rfl,
    Function.iterate_add_apply, Function.iterate_one, hturn,
    Function.iterate_add_apply, her w, Function.iterate_one, hend]

private theorem transformsTapes_clear (m : ℕ) :
    MultiTapeTM.TransformsTapes clearTM
      (fun _ ws => (ws 0).length ≤ m)
      (fun _ _ ws' e => ws' = ![[]] ∧ e = [])
      (2 * m + 2) (1 * (2 * (2 * m + 2) + 1)) := by
  refine transformsTapes_of_runFrom fun input ws hm => ?_
  refine ⟨2 * (ws 0).length + 2, ![[]], [], by omega, ⟨rfl, rfl⟩, ?_⟩
  rw [show clearTM.q₀ = .goEnd from rfl, show clearTM = MultiTapeTM.ofTr .goEnd clrTr from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  have h0 : wordsCfg (State := ClrState) input (some .goEnd) ws [] =
      clrCfg (some .goEnd) (ws 0) 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  have h1 : wordsCfg (State := ClrState) input none ![[]] [] = clrCfg none [] 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  rw [h0, h1]
  exact clear_run (ws 0)

/-- 4-tape 3-state gadget (`U, C, F, A`): initializes `C := false^m`, `F := [true]`, `A := [a0]`. -/
private inductive InitLState | st | copy | rew deriving DecidableEq

private instance : Fintype InitLState where
  elems := {.st, .copy, .rew}
  complete q := by cases q <;> simp

private def ilAct (d : SignType) (wc wf wa : Option (Option Bool)) (q : Option InitLState) :
    Action 4 Bool InitLState :=
  ⟨0, ![(none, d), (wc, d), (wf, 0), (wa, 0)], none, q⟩

private def ilTr (a0 : Bool) :
    InitLState → Option Bool → (Fin 4 → Option Bool) → Action 4 Bool InitLState
  | .st, _, _ => ilAct 0 none (some (some true)) (some (some a0)) (some .copy)
  | .copy, _, r => match r 0 with
    | some _ => ilAct 1 (some (some false)) none none (some .copy)
    | none => ilAct (-1) none none none (some .rew)
  | .rew, _, r => match r 0 with
    | some _ => ilAct (-1) none none none (some .rew)
    | none => ilAct 1 none none none none

private def initLvlTM (a0 : Bool) : MultiTapeTM 4 Bool InitLState :=
  MultiTapeTM.ofTr .st (ilTr a0)

private def ilCfg {input : List Bool} (U : List Bool) (q : Option InitLState) (g : ℤ)
    (C F A : List Bool) : Cfg 4 Bool InitLState input :=
  ⟨q, ⟨1, by omega⟩, ![tapeOfList U, tapeOfList C, tapeOfList F, tapeOfList A], ![g, g, 0, 0], []⟩

private theorem initLvl_run {input : List Bool} (a0 : Bool) (U : List Bool) :
    (Cslib.Turing.MultiTapeTM.stepWith (ilTr a0))^[2 * U.length + 3]
      (ilCfg (input := input) U (some .st) 0 [] [] []) =
      ilCfg U none 0 (List.replicate U.length false) [true] [a0] := by
  have hst : Cslib.Turing.MultiTapeTM.stepWith (ilTr a0)
      (ilCfg (input := input) U (some .st) 0 [] [] []) =
      ilCfg U (some .copy) 0 [] [true] [a0] := by
    rw [stepWith_of_state _ _ rfl]
    refine Cfg.ext rfl (by simp [Action.apply, ilTr, ilAct, ilCfg]) ?_ ?_
      (by simp [Action.apply, ilTr, ilAct, ilCfg])
    · funext i
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · simp [Action.apply, ilTr, ilAct, ilCfg]
      · simp [Action.apply, ilTr, ilAct, ilCfg]
      · simp only [Action.apply, ilTr, ilAct, ilCfg, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        simpa using (tapeOfList_append_single ([] : List Bool) true).symm
      · simp only [Action.apply, ilTr, ilAct, ilCfg, Matrix.cons_val_three, Matrix.tail_cons,
          Matrix.head_cons]
        simpa using (tapeOfList_append_single ([] : List Bool) a0).symm
    · funext i; fin_cases i <;> simp [Action.apply, ilTr, ilAct, ilCfg]
  have hcopy : ∀ i ≤ U.length,
      (Cslib.Turing.MultiTapeTM.stepWith (ilTr a0))^[i]
        (ilCfg (input := input) U (some .copy) (0 : ℕ) [] [true] [a0]) =
        ilCfg U (some .copy) (i : ℕ) (List.replicate i false) [true] [a0] := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ih (by omega),
          stepWith_of_state _ _ rfl]
        have hr : (ilCfg (input := input) U (some .copy) (i : ℕ) (List.replicate i false)
            [true] [a0]).workTapeSymbols 0 = some U[i] := by
          simp [Cfg.workTapeSymbols, ilCfg]
        simp only [ilTr, hr]
        refine Cfg.ext rfl (by simp [Action.apply, ilAct, ilCfg]) ?_ ?_
          (by simp [Action.apply, ilAct, ilCfg])
        · funext j; fin_cases j <;> simp [Action.apply, ilAct, ilCfg, tapeOfList_replicate_succ]
        · funext j; fin_cases j <;> simp [Action.apply, ilAct, ilCfg]
  have hturn : Cslib.Turing.MultiTapeTM.stepWith (ilTr a0)
      (ilCfg (input := input) U (some .copy) (U.length : ℕ) (List.replicate U.length false)
        [true] [a0]) =
      ilCfg U (some .rew) ((U.length : ℤ) - 1) (List.replicate U.length false) [true] [a0] := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (ilCfg (input := input) U (some .copy) (U.length : ℕ) (List.replicate U.length false)
        [true] [a0]).workTapeSymbols 0 = none := by simp [Cfg.workTapeSymbols, ilCfg]
    simp only [ilTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, ilAct, ilCfg]) ?_ ?_
      (by simp [Action.apply, ilAct, ilCfg])
    · funext j; fin_cases j <;> simp [Action.apply, ilAct, ilCfg]
    · funext j; fin_cases j <;> simp [Action.apply, ilAct, ilCfg, sub_eq_add_neg]
  have hrew : ∀ j ≤ U.length,
      (Cslib.Turing.MultiTapeTM.stepWith (ilTr a0))^[j]
        (ilCfg (input := input) U (some .rew) ((U.length : ℤ) - 1) (List.replicate U.length false)
          [true] [a0]) =
        ilCfg U (some .rew) (((U.length - j : ℕ) : ℤ) - 1) (List.replicate U.length false)
          [true] [a0] := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega),
          stepWith_of_state _ _ rfl]
        have hidx : (((U.length - j : ℕ) : ℤ) - 1) = ((U.length - (j + 1) : ℕ) : ℤ) := by omega
        have hr : (ilCfg (input := input) U (some .rew) (((U.length - j : ℕ) : ℤ) - 1)
            (List.replicate U.length false) [true] [a0]).workTapeSymbols 0 =
            some U[U.length - (j + 1)] := by
          simp [Cfg.workTapeSymbols, ilCfg, hidx]
        simp only [ilTr, hr]
        refine Cfg.ext rfl (by simp [Action.apply, ilAct, ilCfg]) ?_ ?_
          (by simp [Action.apply, ilAct, ilCfg])
        · funext k; fin_cases k <;> simp [Action.apply, ilAct, ilCfg]
        · funext k; fin_cases k <;> simp [Action.apply, ilAct, ilCfg] <;> omega
  have hend : Cslib.Turing.MultiTapeTM.stepWith (ilTr a0)
      (ilCfg (input := input) U (some .rew) (((0 : ℕ) : ℤ) - 1) (List.replicate U.length false)
        [true] [a0]) =
      ilCfg U none 0 (List.replicate U.length false) [true] [a0] := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (ilCfg (input := input) U (some .rew) (((0 : ℕ) : ℤ) - 1)
        (List.replicate U.length false) [true] [a0]).workTapeSymbols 0 = none := rfl
    simp only [ilTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, ilAct, ilCfg]) ?_ ?_
      (by simp [Action.apply, ilAct, ilCfg])
    · funext k; fin_cases k <;> simp [Action.apply, ilAct, ilCfg]
    · funext k; fin_cases k <;> simp [Action.apply, ilAct, ilCfg]
  rw [show 2 * U.length + 3 = 1 + U.length + 1 + U.length + 1 by omega,
    Function.iterate_add_apply, Function.iterate_one, hst,
    Function.iterate_add_apply,
    show ilCfg (input := input) U (some .copy) 0 [] [true] [a0] =
      ilCfg U (some .copy) (0 : ℕ) [] [true] [a0] by simp,
    hcopy U.length le_rfl,
    Function.iterate_add_apply, Function.iterate_one, hturn,
    Function.iterate_add_apply, hrew U.length le_rfl, Nat.sub_self,
    Function.iterate_one, hend]

private theorem transformsTapes_initLvl (a0 : Bool) (m : ℕ) :
    MultiTapeTM.TransformsTapes (initLvlTM a0)
      (fun _ ws => (ws 0).length = m ∧ ws 1 = [] ∧ ws 2 = [] ∧ ws 3 = [])
      (fun _ ws ws' e => ws' = ![ws 0, List.replicate m false, [true], [a0]] ∧ e = [])
      (2 * m + 3) (4 * (2 * (2 * m + 3) + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨hm, h1, h2, h3⟩ => ?_
  refine ⟨2 * (ws 0).length + 3, ![ws 0, List.replicate m false, [true], [a0]], [],
    by omega, ⟨rfl, rfl⟩, ?_⟩
  rw [show (initLvlTM a0).q₀ = .st from rfl,
    show initLvlTM a0 = MultiTapeTM.ofTr .st (ilTr a0) from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  have hs0 : wordsCfg (State := InitLState) input (some .st) ws [] =
      ilCfg (ws 0) (some .st) 0 [] [] [] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;>
      simp [wordsCfg, ilCfg, h1, h2, h3]
  have hs1 : wordsCfg (State := InitLState) input none
      ![ws 0, List.replicate m false, [true], [a0]] [] =
      ilCfg (ws 0) none 0 (List.replicate (ws 0).length false) [true] [a0] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> simp [wordsCfg, ilCfg, hm]
  rw [hs0, hs1]
  exact initLvl_run a0 (ws 0)

/-- 2-tape 1-state gadget (`A, ANS`): moves `[b]` from `A` to `ANS`, clearing `A`. -/
private def moveBitTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ r =>
    ⟨0, ![(some none, 0), (some (some ((r 0).getD false)), 0)], none, none⟩

private theorem transformsTapes_moveBit (b : Bool) :
    MultiTapeTM.TransformsTapes moveBitTM
      (fun _ ws => ws 0 = [b] ∧ ws 1 = [])
      (fun _ _ ws' e => ws' = ![[], [b]] ∧ e = [])
      1 (2 * (2 * 1 + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨h0, h1⟩ => ?_
  refine ⟨1, ![[], [b]], [], le_rfl, ⟨rfl, rfl⟩, ?_⟩
  rw [show moveBitTM.q₀ = () from rfl, show moveBitTM = MultiTapeTM.ofTr () _ from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr, Function.iterate_one,
    stepWith_of_state _ _ rfl]
  refine Cfg.ext rfl (by simp [Action.apply, wordsCfg]) ?_ ?_ (by simp [Action.apply, wordsCfg])
  · funext i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [Action.apply, wordsCfg, h0, Matrix.cons_val_zero]
      exact tapeOfList_update_none_zero [b] (by simp)
    · simp only [Action.apply, Cfg.workTapeSymbols, wordsCfg, h0, h1, tapeOfList_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      simpa using (tapeOfList_append_single ([] : List Bool) b).symm
  · funext i; fin_cases i <;> simp [Action.apply, wordsCfg]

/-- 2-tape 5-state gadget (`SRC, DST`): appends `delimit u` onto `DST`, keeping `SRC = u`. -/
private inductive AppState | seek | read | writeB (b : Bool) | rewS | rewD deriving DecidableEq

private instance : Fintype AppState where
  elems := {.seek, .read, .writeB false, .writeB true, .rewS, .rewD}
  complete q := by
    cases q with
    | writeB b => cases b <;> simp
    | _ => simp

private def appTr : AppState → Option Bool → (Fin 2 → Option Bool) → Action 2 Bool AppState
  | .seek, _, r => match r 1 with
    | some _ => ⟨0, ![(none, 0), (none, 1)], none, some .seek⟩
    | none => ⟨0, ![(none, 0), (none, 0)], none, some .read⟩
  | .read, _, r => match r 0 with
    | some b => ⟨0, ![(none, 1), (some (some true), 1)], none, some (.writeB b)⟩
    | none => ⟨0, ![(none, -1), (some (some false), -1)], none, some .rewS⟩
  | .writeB b, _, _ => ⟨0, ![(none, 0), (some (some b), 1)], none, some .read⟩
  | .rewS, _, r => match r 0 with
    | some _ => ⟨0, ![(none, -1), (none, 0)], none, some .rewS⟩
    | none => ⟨0, ![(none, 1), (none, 0)], none, some .rewD⟩
  | .rewD, _, r => match r 1 with
    | some _ => ⟨0, ![(none, 0), (none, -1)], none, some .rewD⟩
    | none => ⟨0, ![(none, 0), (none, 1)], none, none⟩

private def appendDelimTM : MultiTapeTM 2 Bool AppState := MultiTapeTM.ofTr .seek appTr

private def appCfg {input : List Bool} (q : Option AppState) (u dst : List Bool) (z0 z1 : ℤ) :
    Cfg 2 Bool AppState input :=
  ⟨q, ⟨1, by omega⟩, ![tapeOfList u, tapeOfList dst], ![z0, z1], []⟩

private theorem delimit_take_succ (u : List Bool) (i : ℕ) (hi : i < u.length) :
    ((u.take (i + 1)).flatMap fun b => [true, b]) =
      ((u.take i).flatMap fun b => [true, b]) ++ [true, u[i]] := by
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append]
  simp

private theorem delimit_eq_flatMap_ph (u : List Bool) :
    delimit u = (u.flatMap fun b => [true, b]) ++ [false] := by
  induction u with
  | nil => rfl
  | cons b t ih => simp [delimit, ih]

private theorem appendDelim_run {input : List Bool} (u prev : List Bool) :
    (Cslib.Turing.MultiTapeTM.stepWith appTr)^[2 * prev.length + 5 * u.length + 4]
      (appCfg (input := input) (some .seek) u prev 0 0) =
      appCfg none u (prev ++ delimit u) 0 0 := by
  have hseek : ∀ i ≤ prev.length,
      (Cslib.Turing.MultiTapeTM.stepWith appTr)^[i]
        (appCfg (input := input) (some .seek) u prev 0 (0 : ℕ)) =
        appCfg (some .seek) u prev 0 (i : ℕ) := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ih (by omega),
          stepWith_of_state _ _ rfl]
        have hr : (appCfg (input := input) (some .seek) u prev 0 (i : ℕ)).workTapeSymbols 1 =
            some prev[i] := by simp [Cfg.workTapeSymbols, appCfg]
        simp only [appTr, hr]
        refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
        · funext j; fin_cases j <;> simp [Action.apply, appCfg]
        · funext j; fin_cases j <;> simp [Action.apply, appCfg]
  have hseek_end : Cslib.Turing.MultiTapeTM.stepWith appTr
      (appCfg (input := input) (some .seek) u prev 0 (prev.length : ℕ)) =
      appCfg (some .read) u prev (0 : ℕ) (prev.length : ℕ) := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (appCfg (input := input) (some .seek) u prev 0 (prev.length : ℕ)).workTapeSymbols 1 =
        none := by simp [Cfg.workTapeSymbols, appCfg]
    simp only [appTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
    · funext j; fin_cases j <;> simp [Action.apply, appCfg]
    · funext j; fin_cases j <;> simp [Action.apply, appCfg]
  let pref (i : ℕ) : List Bool := prev ++ ((u.take i).flatMap fun b => [true, b])
  have hpref_len : ∀ i ≤ u.length, (pref i).length = prev.length + 2 * i := by
    intro i hi
    simp only [pref, List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_take]
    omega
  have hcopy : ∀ i ≤ u.length,
      (Cslib.Turing.MultiTapeTM.stepWith appTr)^[2 * i]
        (appCfg (input := input) (some .read) u prev (0 : ℕ) (prev.length : ℕ)) =
        appCfg (some .read) u (pref i) (i : ℕ) ((prev.length + 2 * i : ℕ) : ℤ) := by
    intro i; induction i with
    | zero => intro _; simp [pref]
    | succ i ih =>
        intro hi
        have hstep1 : Cslib.Turing.MultiTapeTM.stepWith appTr
            (appCfg (input := input) (some .read) u (pref i) (i : ℕ)
              ((prev.length + 2 * i : ℕ) : ℤ)) =
            appCfg (some (.writeB u[i])) u (pref i ++ [true]) ((i + 1 : ℕ) : ℤ)
              ((prev.length + 2 * i + 1 : ℕ) : ℤ) := by
          rw [stepWith_of_state _ _ rfl]
          have hr : (appCfg (input := input) (some .read) u (pref i) (i : ℕ)
              ((prev.length + 2 * i : ℕ) : ℤ)).workTapeSymbols 0 = some u[i] := by
            simp [Cfg.workTapeSymbols, appCfg]
          simp only [appTr, hr]
          refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
          · funext j
            obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
            · simp [Action.apply, appCfg]
            · simp only [Action.apply, appCfg, Matrix.cons_val_one, Matrix.cons_val_zero]
              rw [← hpref_len i (by omega)]
              exact (tapeOfList_append_single (pref i) true).symm
          · funext j; fin_cases j <;> simp [Action.apply, appCfg]
        have hstep2 : Cslib.Turing.MultiTapeTM.stepWith appTr
            (appCfg (input := input) (some (.writeB u[i])) u (pref i ++ [true]) ((i + 1 : ℕ) : ℤ)
              ((prev.length + 2 * i + 1 : ℕ) : ℤ)) =
            appCfg (some .read) u (pref (i + 1)) ((i + 1 : ℕ) : ℤ)
              ((prev.length + 2 * (i + 1) : ℕ) : ℤ) := by
          rw [stepWith_of_state _ _ rfl]
          simp only [appTr]
          refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
          · funext j
            obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
            · simp [Action.apply, appCfg]
            · simp only [Action.apply, appCfg, Matrix.cons_val_one, Matrix.cons_val_zero]
              have hlen1 : (pref i ++ [true]).length = prev.length + 2 * i + 1 := by
                rw [List.length_append, List.length_singleton, hpref_len i (by omega)]
              rw [← hlen1, ← tapeOfList_append_single (pref i ++ [true]) u[i]]
              congr 1
              simp only [pref, List.append_assoc, delimit_take_succ u i hi]
              rfl
          · funext j; fin_cases j <;> simp [Action.apply, appCfg]; omega
        rw [show (Cslib.Turing.MultiTapeTM.stepWith appTr)^[2 * (i + 1)] =
              (Cslib.Turing.MultiTapeTM.stepWith appTr)^[1 + 1 + 2 * i] by congr 1; omega,
          Function.iterate_add_apply, ih (by omega), Function.iterate_add_apply,
          Function.iterate_one, hstep1, hstep2]
  have hfin : Cslib.Turing.MultiTapeTM.stepWith appTr
      (appCfg (input := input) (some .read) u (pref u.length) (u.length : ℕ)
        ((prev.length + 2 * u.length : ℕ) : ℤ)) =
      appCfg (some .rewS) u (prev ++ delimit u) ((u.length : ℤ) - 1)
        (((prev.length + 2 * u.length : ℕ) : ℤ) - 1) := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (appCfg (input := input) (some .read) u (pref u.length) (u.length : ℕ)
        ((prev.length + 2 * u.length : ℕ) : ℤ)).workTapeSymbols 0 = none := by
      simp [Cfg.workTapeSymbols, appCfg]
    simp only [appTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
    · funext j
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [Action.apply, appCfg]
      · simp only [Action.apply, appCfg, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hpref_len u.length le_rfl, ← tapeOfList_append_single (pref u.length) false]
        congr 1
        simp [pref, delimit_eq_flatMap_ph, List.append_assoc]
    · funext j; fin_cases j <;> simp [Action.apply, appCfg, sub_eq_add_neg]
  let dst := prev ++ delimit u
  have hdst_len : dst.length = prev.length + 2 * u.length + 1 := by
    simp only [dst, List.length_append, length_delimit]; omega
  have hrewS : ∀ j ≤ u.length,
      (Cslib.Turing.MultiTapeTM.stepWith appTr)^[j]
        (appCfg (input := input) (some .rewS) u dst ((u.length : ℤ) - 1)
          (((prev.length + 2 * u.length : ℕ) : ℤ) - 1)) =
        appCfg (some .rewS) u dst (((u.length - j : ℕ) : ℤ) - 1)
          (((prev.length + 2 * u.length : ℕ) : ℤ) - 1) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega),
          stepWith_of_state _ _ rfl]
        have hidx : (((u.length - j : ℕ) : ℤ) - 1) = ((u.length - (j + 1) : ℕ) : ℤ) := by omega
        have hr : (appCfg (input := input) (some .rewS) u dst (((u.length - j : ℕ) : ℤ) - 1)
            (((prev.length + 2 * u.length : ℕ) : ℤ) - 1)).workTapeSymbols 0 =
            some u[u.length - (j + 1)] := by simp [Cfg.workTapeSymbols, appCfg, hidx]
        simp only [appTr, hr]
        refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
        · funext k; fin_cases k <;> simp [Action.apply, appCfg]
        · funext k; fin_cases k <;> simp [Action.apply, appCfg]; omega
  have hrewS_end : Cslib.Turing.MultiTapeTM.stepWith appTr
      (appCfg (input := input) (some .rewS) u dst (((0 : ℕ) : ℤ) - 1)
        (((prev.length + 2 * u.length : ℕ) : ℤ) - 1)) =
      appCfg (some .rewD) u dst 0 (((prev.length + 2 * u.length : ℕ) : ℤ) - 1) := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (appCfg (input := input) (some .rewS) u dst (((0 : ℕ) : ℤ) - 1)
        (((prev.length + 2 * u.length : ℕ) : ℤ) - 1)).workTapeSymbols 0 = none := rfl
    simp only [appTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
    · funext k; fin_cases k <;> simp [Action.apply, appCfg]
    · funext k; fin_cases k <;> simp [Action.apply, appCfg]
  have hrewD : ∀ j ≤ prev.length + 2 * u.length,
      (Cslib.Turing.MultiTapeTM.stepWith appTr)^[j]
        (appCfg (input := input) (some .rewD) u dst 0
          (((prev.length + 2 * u.length : ℕ) : ℤ) - 1)) =
        appCfg (some .rewD) u dst 0 (((prev.length + 2 * u.length - j : ℕ) : ℤ) - 1) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega),
          stepWith_of_state _ _ rfl]
        have hidx : (((prev.length + 2 * u.length - j : ℕ) : ℤ) - 1) =
            ((prev.length + 2 * u.length - (j + 1) : ℕ) : ℤ) := by omega
        have hlt : prev.length + 2 * u.length - (j + 1) < dst.length := by omega
        have hr : (appCfg (input := input) (some .rewD) u dst 0
            (((prev.length + 2 * u.length - j : ℕ) : ℤ) - 1)).workTapeSymbols 1 =
            some dst[prev.length + 2 * u.length - (j + 1)] := by
          simp [Cfg.workTapeSymbols, appCfg, hidx]
        simp only [appTr, hr]
        refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
        · funext k; fin_cases k <;> simp [Action.apply, appCfg]
        · funext k; fin_cases k <;> simp [Action.apply, appCfg]; omega
  have hrewD_end : Cslib.Turing.MultiTapeTM.stepWith appTr
      (appCfg (input := input) (some .rewD) u dst 0 (((0 : ℕ) : ℤ) - 1)) =
      appCfg none u dst 0 0 := by
    rw [stepWith_of_state _ _ rfl]
    have hr : (appCfg (input := input) (some .rewD) u dst 0 (((0 : ℕ) : ℤ) - 1)).workTapeSymbols 1 =
        none := rfl
    simp only [appTr, hr]
    refine Cfg.ext rfl (by simp [Action.apply, appCfg]) ?_ ?_ (by simp [Action.apply, appCfg])
    · funext k; fin_cases k <;> simp [Action.apply, appCfg]
    · funext k; fin_cases k <;> simp [Action.apply, appCfg]
  rw [show 2 * prev.length + 5 * u.length + 4 =
      1 + (prev.length + 2 * u.length) + 1 + u.length + 1 + 2 * u.length + 1 + prev.length
      by omega,
    Function.iterate_add_apply,
    show appCfg (input := input) (some .seek) u prev 0 0 =
      appCfg (some .seek) u prev 0 (0 : ℕ) by simp,
    hseek prev.length le_rfl,
    Function.iterate_add_apply, Function.iterate_one, hseek_end,
    Function.iterate_add_apply, hcopy u.length le_rfl,
    Function.iterate_add_apply, Function.iterate_one, hfin,
    Function.iterate_add_apply, hrewS u.length le_rfl, Nat.sub_self,
    Function.iterate_add_apply, Function.iterate_one, hrewS_end,
    Function.iterate_add_apply, hrewD (prev.length + 2 * u.length) le_rfl, Nat.sub_self,
    Function.iterate_one, hrewD_end]

private theorem transformsTapes_appendDelim (m a : ℕ) :
    MultiTapeTM.TransformsTapes appendDelimTM
      (fun _ ws => (ws 0).length = m ∧ (ws 1).length = a)
      (fun _ ws ws' e => ws' = ![ws 0, ws 1 ++ delimit (ws 0)] ∧ e = [])
      (2 * a + 5 * m + 4) (2 * (2 * (2 * a + 5 * m + 4) + 1)) := by
  refine transformsTapes_of_runFrom fun input ws ⟨hm, ha⟩ => ?_
  refine ⟨2 * (ws 1).length + 5 * (ws 0).length + 4, ![ws 0, ws 1 ++ delimit (ws 0)], [],
    by omega, ⟨rfl, rfl⟩, ?_⟩
  rw [show appendDelimTM.q₀ = .seek from rfl,
    show appendDelimTM = MultiTapeTM.ofTr .seek appTr from rfl,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  have hs0 : wordsCfg (State := AppState) input (some .seek) ws [] =
      appCfg (some .seek) (ws 0) (ws 1) 0 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  have hs1 : wordsCfg (State := AppState) input none ![ws 0, ws 1 ++ delimit (ws 0)] [] =
      appCfg none (ws 0) (ws 1 ++ delimit (ws 0)) 0 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  rw [hs0, hs1]
  exact appendDelim_run (ws 0) (ws 1)

/-! ### Part 4: Tape layout and recursive alternating-quantifier PSPACE machine -/

section PHLayout

variable (k NS L : ℕ)

private abbrev KPH : ℕ := 4 + NS + 3 * k + (1 + L)

private def phC : Fin (KPH k NS L) := ⟨0, by unfold KPH; omega⟩
private def phAns : Fin (KPH k NS L) := ⟨1, by unfold KPH; omega⟩
private def phOrg : Fin (KPH k NS L) := ⟨3, by unfold KPH; omega⟩
private def phU : Fin (KPH k NS L) := ⟨4 + NS + 3 * k + L, by unfold KPH; omega⟩

private def phCi (i : Fin k) : Fin (KPH k NS L) := ⟨4 + NS + 3 * i.val, by unfold KPH; omega⟩
private def phFi (i : Fin k) : Fin (KPH k NS L) := ⟨4 + NS + 3 * i.val + 1, by unfold KPH; omega⟩
private def phAi (i : Fin k) : Fin (KPH k NS L) := ⟨4 + NS + 3 * i.val + 2, by unfold KPH; omega⟩

private def phER : Fin (4 + NS) ↪ Fin (KPH k NS L) := Fin.castLEEmb (by unfold KPH; omega)

private theorem phER_0 : phER k NS L (Fin.castAdd NS 0) = phC k NS L := Fin.ext rfl
private theorem phER_1 : phER k NS L (Fin.castAdd NS 1) = phAns k NS L := Fin.ext rfl
private theorem phER_2 : phER k NS L (Fin.castAdd NS 2) = ⟨2, by unfold KPH; omega⟩ := Fin.ext rfl
private theorem phER_3 : phER k NS L (Fin.castAdd NS 3) = phOrg k NS L := Fin.ext rfl
private theorem phER_natAdd (b : Fin NS) :
    phER k NS L (Fin.natAdd 4 b) = ⟨4 + b.val, by unfold KPH; omega⟩ := Fin.ext rfl

private def phEOrg : Fin 1 ↪ Fin (KPH k NS L) :=
  mkEmb ![phOrg k NS L] (by intro i j; fin_cases i; fin_cases j; simp)

private def phEC : Fin 1 ↪ Fin (KPH k NS L) :=
  mkEmb ![phC k NS L] (by intro i j; fin_cases i; fin_cases j; simp)

private def phEAns : Fin 1 ↪ Fin (KPH k NS L) :=
  mkEmb ![phAns k NS L] (by intro i j; fin_cases i; fin_cases j; simp)

private def phEApp (i : Fin k) : Fin 2 ↪ Fin (KPH k NS L) :=
  mkEmb ![phCi k NS L i, phC k NS L] (by
    intro a b; fin_cases a <;> fin_cases b <;> simp [phCi, phC]; omega)

private def phEInit (i : Fin k) : Fin 4 ↪ Fin (KPH k NS L) :=
  mkEmb ![phU k NS L, phCi k NS L i, phFi k NS L i, phAi k NS L i] (by
    intro a b; fin_cases a <;> fin_cases b <;> simp [phU, phCi, phFi, phAi] <;> omega)

private def phEAcc (i : Fin k) : Fin 2 ↪ Fin (KPH k NS L) :=
  mkEmb ![phAi k NS L i, phAns k NS L] (by
    intro a b; fin_cases a <;> fin_cases b <;> simp [phAi, phAns])

private def phEIncr (i : Fin k) : Fin 2 ↪ Fin (KPH k NS L) :=
  mkEmb ![phCi k NS L i, phFi k NS L i] (by
    intro a b; fin_cases a <;> fin_cases b <;> simp [phCi, phFi])

private def phECi (i : Fin k) : Fin 1 ↪ Fin (KPH k NS L) :=
  mkEmb ![phCi k NS L i] (by intro a b; fin_cases a; fin_cases b; simp)

private theorem phHorner_lt : 4 + NS + 3 * k + L < KPH k NS L := by unfold KPH; omega

/-- Helper: tape state when `d` inner quantifiers remain (indices `< k - d` are active). -/
private def phStateOk {k NS L : ℕ} (cntW ansW : List Bool) (ws : Fin (KPH k NS L) → List Bool)
    (d : ℕ) (cs : List (List Bool)) (m : ℕ) : Prop :=
  ws (phC k NS L) = cntW ∧
  ws (phAns k NS L) = ansW ∧
  ws (phOrg k NS L) = [true] ∧
  (∀ l : Fin (KPH k NS L), l.val = 2 ∨ (4 ≤ l.val ∧ l.val < 4 + NS) → ws l = []) ∧
  (ws (phU k NS L)).length = m ∧
  cs.length = k - d ∧
  (∀ i : Fin k, i.val < k - d → ws (phCi k NS L i) = cs.getD i.val []) ∧
  (∀ i : Fin k, k - d ≤ i.val →
    ws (phCi k NS L i) = [] ∧ ws (phFi k NS L i) = [] ∧ ws (phAi k NS L i) = [])

/-- Bundled multi-tape machine with a finite state space. -/
private structure PackedTM (K : ℕ) where
  St : Type
  tm : MultiTapeTM K Bool St
  fin : Finite St

/-- Append `C_0, …, C_{j-1}` (delimited) onto `CNT`. -/
private def packPrefixTM {k NS L : ℕ} : (j : ℕ) → j ≤ k → PackedTM (KPH k NS L)
  | 0, _ =>
      ⟨Unit, MultiTapeTM.ofTr () fun _ _ _ => ⟨0, fun _ => (none, 0), none, none⟩, inferInstance⟩
  | j + 1, hj =>
      let p := packPrefixTM j (by omega)
      haveI := p.fin
      ⟨_, p.tm.seq (appendDelimTM.extendTapes (phEApp k NS L ⟨j, hj⟩)), inferInstance⟩

private def packTime (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => packTime m j + (2 * (j * (2 * m + 1)) + 5 * m + 4)

private def packSpace (K m : ℕ) : ℕ → ℕ
  | 0 => K * 3
  | j + 1 => packSpace K m j + (2 * (2 * (2 * (j * (2 * m + 1)) + 5 * m + 4) + 1) + (K - 2))

private theorem isPolyEval_packSpace (K : ℕ) {m : ℕ → ℕ} (hm : IsPolyEval m) (j : ℕ) :
    IsPolyEval (fun n => packSpace K (m n) j) := by
  induction j with
  | zero => exact IsPolyEval.const _
  | succ j ih =>
      unfold packSpace
      refine ih.add (IsPolyEval.add ?_ (IsPolyEval.const _))
      refine IsPolyEval.mul (IsPolyEval.const _) (IsPolyEval.add ?_ (IsPolyEval.const _))
      refine IsPolyEval.mul (IsPolyEval.const _) (IsPolyEval.add ?_ (IsPolyEval.const _))
      refine IsPolyEval.add ?_ (IsPolyEval.mul (IsPolyEval.const _) hm)
      refine IsPolyEval.mul (IsPolyEval.const _) (IsPolyEval.mul (IsPolyEval.const _) ?_)
      exact IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hm) (IsPolyEval.const _)

private theorem transformsTapes_packPrefix {k NS L : ℕ} (j : ℕ) (hj : j ≤ k) (m : ℕ)
    (cs : List (List Bool)) (hcs_len : cs.length = k) (hcs_m : ∀ c ∈ cs, c.length = m) :
    MultiTapeTM.TransformsTapes (packPrefixTM (k := k) (NS := NS) (L := L) j hj).tm
      (fun _ ws => ws (phC k NS L) = [] ∧
        ∀ i : Fin k, ws (phCi k NS L i) = cs.getD i.val [])
      (fun _ ws ws' e => e = [] ∧
        ws' = Function.update ws (phC k NS L) (((cs.take j).map delimit).flatten))
      (packTime m j) (packSpace (KPH k NS L) m j) := by
  induction j with
  | zero =>
      refine (transformsTapes_of_runFrom fun input ws ⟨hC, _⟩ => ?_).imp
        (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl le_rfl
      refine ⟨1, ws, [], le_rfl, ⟨rfl, by simp [hC]⟩, ?_⟩
      simp only [packPrefixTM, Cslib.Turing.MultiTapeTM.runFrom_ofTr, Function.iterate_one]
      rw [stepWith_of_state _ _ rfl]
      refine Cfg.ext rfl (by simp [Action.apply, wordsCfg]) ?_ ?_ (by simp [Action.apply, wordsCfg])
      · funext l; simp [Action.apply, wordsCfg]
      · funext l; simp [Action.apply, wordsCfg]
  | succ j ih =>
      have hprev := ih (by omega)
      have hlen_prev : (((cs.take j).map delimit).flatten).length = j * (2 * m + 1) := by
        have hsub : ∀ l : List (List Bool), (∀ c ∈ l, c.length = m) →
            ((l.map delimit).flatten).length = l.length * (2 * m + 1) := by
          intro l hl
          induction l with
          | nil => simp
          | cons c t iht =>
              simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
                List.length_cons, Nat.succ_mul]
              rw [hl c (by simp), iht fun x hx => hl x (by simp [hx])]
              ring
        rw [hsub (cs.take j) (fun c hc => hcs_m c (List.mem_of_mem_take hc)), List.length_take,
          Nat.min_eq_left (by omega)]
      have happ := transformsTapes_extendTapes (phEApp k NS L ⟨j, hj⟩)
        (transformsTapes_appendDelim m (j * (2 * m + 1)))
      have hseq := MultiTapeTM.transformsTapes_seq hprev happ
        (fun input ws ws' e ⟨_, hCi⟩ ⟨_, hws'⟩ => by
        have hne : phCi k NS L ⟨j, hj⟩ ≠ phC k NS L := by simp [phCi, phC, Fin.ext_iff]
        have hget : cs.getD j [] = cs[j]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        constructor
        · simp only [Function.comp_apply, phEApp, mkEmb_apply, Matrix.cons_val_zero, hws',
            Function.update_of_ne hne, hCi ⟨j, hj⟩, hget]
          exact hcs_m _ (List.getElem_mem _)
        · simp only [Function.comp_apply, phEApp, mkEmb_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero, hws', Function.update_self, hlen_prev])
      refine hseq.imp (fun _ _ h => h) ?_ (by dsimp only [packTime]; omega)
        (by dsimp only [packSpace]; omega)
      rintro input ws ws'' e ⟨hC, hCi⟩ ⟨ws', e0, e1, ⟨rfl, rfl⟩, ⟨v, ⟨hv, rfl⟩, rfl⟩, rfl⟩
      refine ⟨rfl, ?_⟩
      have hne : phCi k NS L ⟨j, hj⟩ ≠ phC k NS L := by simp [phCi, phC, Fin.ext_iff]
      have hget : cs.getD j [] = cs[j]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      refine placeWords_ext _ _ _ _ (fun a => ?_) (fun l hl => ?_)
      · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
        · simp only [phEApp, mkEmb_apply, Matrix.cons_val_zero, hv, Function.comp_apply,
            Function.update_of_ne hne]
        · simp only [phEApp, mkEmb_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hv,
            Function.comp_apply, Function.update_self, Function.update_of_ne hne, hCi ⟨j, hj⟩, hget]
          rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.flatten_append]
          simp
      · have h0 := hl 0; have h1 := hl 1
        simp only [phEApp, mkEmb_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        simp [Function.update_of_ne (Ne.symm h1)]

/-- Leaf machine: pack `C_0,…,C_{k-1}` onto `CNT`, run `roundTM`, clear `CNT`. -/
private def leafTM {Symbol : Type} [Fintype Symbol] [Inhabited Symbol]
    (k : ℕ) (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) (L : ℕ) :
    PackedTM (KPH k (ntapes Symbol) L) :=
  let p := packPrefixTM (k := k) (NS := ntapes Symbol) (L := L) k le_rfl
  haveI := p.fin
  ⟨_, p.tm.seq (((roundTM tm ι).extendTapes (phER k (ntapes Symbol) L)).seq
      (clearTM.extendTapes (phEC k (ntapes Symbol) L))), inferInstance⟩

private def leafTime (k : ℕ) (q : Polynomial ℕ) (n m : ℕ) : ℕ :=
  packTime m k + (roundTime q n (k * (2 * m + 1)) + (2 * (k * (2 * m + 1)) + 2))

private def leafSpace (k NS L : ℕ) (q : Polynomial ℕ) (n m : ℕ) : ℕ :=
  packSpace (KPH k NS L) m k +
    (((4 + NS) * (2 * roundTime q n (k * (2 * m + 1)) + 1) + (KPH k NS L - (4 + NS))) +
      (1 * (2 * (2 * (k * (2 * m + 1)) + 2) + 1) + (KPH k NS L - 1)))

private theorem transformsTapes_leaf {Symbol : Type} [Fintype Symbol] [Inhabited Symbol]
    {k L : ℕ} {tm : SingleTapeTM Symbol} {ι : Bool → Symbol}
    (hι : Function.Injective ι) (R' : List Bool × List Bool → Bool) (q : Polynomial ℕ)
    (hdec : ∀ p, tm.OutputsWithinTime ((bitEncode p).map ι) [ι (R' p)]
      (q.eval (bitEncode p).length))
    (n m : ℕ) (cs : List (List Bool)) (hcs_len : cs.length = k) (hcs_m : ∀ c ∈ cs, c.length = m) :
    MultiTapeTM.TransformsTapes (leafTM k tm ι L).tm
      (fun input ws => input.length = n ∧ phStateOk [] [] ws 0 cs m)
      (fun input ws ws' e => e = [] ∧
        ws' = Function.update ws (phAns k (ntapes Symbol) L) [R' (input, (cs.map delimit).flatten)])
      (leafTime k q n m) (leafSpace k (ntapes Symbol) L q n m) := by
  set NS := ntapes Symbol
  set K := KPH k NS L
  change MultiTapeTM.TransformsTapes (leafTM k tm ι L).tm
    (fun input ws => input.length = n ∧ phStateOk (NS := NS) [] [] ws 0 cs m)
    (fun input ws ws' e => e = [] ∧
      ws' = Function.update ws (phAns k NS L) [R' (input, (cs.map delimit).flatten)])
    (leafTime k q n m) (leafSpace k NS L q n m)
  have hpack := transformsTapes_packPrefix (k := k) (NS := NS) (L := L) k le_rfl m cs hcs_len hcs_m
  have hr_len : ((cs.map delimit).flatten).length = k * (2 * m + 1) := by
    have hsub : ∀ l : List (List Bool), (∀ c ∈ l, c.length = m) →
        ((l.map delimit).flatten).length = l.length * (2 * m + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons c t iht =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
            List.length_cons, Nat.succ_mul]
          rw [hl c (by simp), iht fun x hx => hl x (by simp [hx])]
          ring
    rw [hsub cs hcs_m, hcs_len]
  have hround := transformsTapes_extendTapes (phER k NS L)
    (transformsTapes_round (tm := tm) hι R' q hdec n (k * (2 * m + 1)))
  have hclr := transformsTapes_extendTapes (phEC k NS L) (transformsTapes_clear (k * (2 * m + 1)))
  let r := (cs.map delimit).flatten
  have hRC := MultiTapeTM.transformsTapes_seq
    (hround.imp
      (P' := fun input ws => input.length = n ∧ phStateOk (NS := NS) r [] ws 0 cs m)
      (Q' := fun input ws ws' e => e = [] ∧
        ws' = Function.update ws (phAns k NS L) [R' (input, r)])
      (fun input ws ⟨hn, hC, hA, hO, hSim, _, _, _, _⟩ => by
        refine ⟨hn, r, hr_len, ?_⟩
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
          · rw [Function.comp_apply, phER_0, hC]; simp [rWords, NS]
          · rw [Function.comp_apply, phER_1, hA]; simp [rWords, NS]
          · rw [Function.comp_apply, phER_2]
            simpa [rWords, NS] using hSim ⟨2, by unfold KPH; omega⟩ (Or.inl rfl)
          · rw [Function.comp_apply, phER_3, hO]; simp [rWords, NS]
        · have hb : b.val < NS := b.isLt
          rw [Function.comp_apply, phER_natAdd]
          simpa [rWords, NS] using
            hSim ⟨4 + b.val, by unfold KPH; omega⟩ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩))
      (fun input ws ws' e ⟨_, hC, hA, hO, hSim, _, _, _, _⟩ ⟨v, ⟨r', hr', hv, he⟩, hws'⟩ => by
        have hrr : r = r' := by
          have := congrFun hr' iC
          rw [rWords_iC] at this
          simpa [iC, phER_0, hC] using this
        subst hrr
        refine ⟨he, ?_⟩
        rw [hws', hv]
        refine placeWords_ext _ _ _ _ (fun i => ?_) (fun l hl => ?_)
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
            · have hne : phC k NS L ≠ phAns k NS L := by simp [phC, phAns, Fin.ext_iff]
              rw [phER_0, Function.update_of_ne hne, hC]; simp [rWords, NS]
            · rw [phER_1, Function.update_self]; simp [rWords, NS]
            · have hne : (⟨2, by unfold KPH; omega⟩ : Fin (KPH k NS L)) ≠ phAns k NS L := by
                simp [phAns, Fin.ext_iff]
              rw [phER_2, Function.update_of_ne hne]
              simpa [rWords, NS] using hSim ⟨2, by unfold KPH; omega⟩ (Or.inl rfl)
            · have hne : phOrg k NS L ≠ phAns k NS L := by simp [phOrg, phAns, Fin.ext_iff]
              rw [phER_3, Function.update_of_ne hne, hO]; simp [rWords, NS]
          · have hb : b.val < NS := b.isLt
            have hne : (⟨4 + b.val, by unfold KPH; omega⟩ : Fin (KPH k NS L)) ≠ phAns k NS L := by
              simp [phAns, Fin.ext_iff]; omega
            rw [phER_natAdd, Function.update_of_ne hne]
            simpa [rWords, NS] using
              hSim ⟨4 + b.val, by unfold KPH; omega⟩ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
        · have hne : l ≠ phAns k NS L := by
            intro heq; subst heq
            exact hl (Fin.castAdd NS 1) (phER_1 k NS L)
          simp [Function.update_of_ne hne]) le_rfl le_rfl)
    hclr
    (fun input ws ws' e ⟨_, hC, _, _, _, _, _, _, _⟩ ⟨_, hws'⟩ => by
      have hne : phC k NS L ≠ phAns k NS L := by simp [phC, phAns, Fin.ext_iff]
      simp [phEC, hws', Function.update_of_ne hne, hC, r, hr_len])
  have hAll := MultiTapeTM.transformsTapes_seq
    (hpack.imp
      (P' := fun input ws => input.length = n ∧ phStateOk (NS := NS) [] [] ws 0 cs m)
      (Q' := fun input ws ws' e => input.length = n ∧ e = [] ∧
        ws' = Function.update ws (phC k NS L) r)
      (fun _ _ ⟨_, hC, _, _, _, _, _, hCi, _⟩ => ⟨hC, fun i => hCi i (by omega)⟩)
      (fun _ _ _ _ ⟨hn, _⟩ ⟨he, hws'⟩ => by
        rw [List.take_of_length_le (by omega)] at hws'
        exact ⟨hn, he, hws'⟩) le_rfl le_rfl)
    hRC
    (fun input ws ws' e ⟨_, hC, hA, hO, hSim, hU, hcl, hCi, hRest⟩ ⟨hn, _, hws'⟩ => by
      refine ⟨hn, ?_, ?_, ?_, ?_, ?_, hcl, ?_, ?_⟩
      · simp [hws']
      · have hne : phAns k NS L ≠ phC k NS L := by simp [phAns, phC, Fin.ext_iff]
        simp [hws', Function.update_of_ne hne, hA]
      · have hne : phOrg k NS L ≠ phC k NS L := by simp [phOrg, phC, Fin.ext_iff]
        simp [hws', Function.update_of_ne hne, hO]
      · intro l hl
        have hne : l ≠ phC k NS L := by intro heq; subst heq; simp [phC] at hl
        simp [hws', Function.update_of_ne hne, hSim l hl]
      · have hne : phU k NS L ≠ phC k NS L := by simp [phU, phC, Fin.ext_iff]
        simp [hws', Function.update_of_ne hne, hU]
      · intro i hi
        have hne : phCi k NS L i ≠ phC k NS L := by simp [phCi, phC, Fin.ext_iff]
        simp [hws', Function.update_of_ne hne, hCi i hi]
      · intro i hi; omega)
  refine hAll.imp (fun _ _ h => h) ?_ (by dsimp only [leafTime]; omega)
    (by dsimp only [K, NS, leafSpace]; omega)
  rintro input ws ws'' e ⟨_, hC, _⟩
    ⟨w1, e0, e1, ⟨_, rfl, rfl⟩, ⟨w2, e2, e3, ⟨rfl, rfl⟩, ⟨v, ⟨hv, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  refine ⟨rfl, ?_⟩
  refine placeWords_ext _ _ _ _ (fun j => ?_) (fun l hl => ?_)
  · obtain rfl : j = 0 := by omega
    have hne : phC k NS L ≠ phAns k NS L := by simp [phC, phAns, Fin.ext_iff]
    simp [phEC, hv, Function.update_of_ne hne, hC]
  · have h0 := hl 0
    simp only [phEC, mkEmb_apply, Matrix.cons_val_zero] at h0
    by_cases hA : l = phAns k NS L
    · subst hA; simp [r]
    · simp [Function.update_of_ne hA, Function.update_of_ne (Ne.symm h0)]

/-- Recursive alternating-quantifier multi-tape machine for remaining depth `d ≤ k`. -/
private def phLevelTM {Symbol : Type} [Fintype Symbol] [Inhabited Symbol]
    (k : ℕ) (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) (L : ℕ) :
    (d : ℕ) → d ≤ k → Bool → PackedTM (KPH k (ntapes Symbol) L)
  | 0, _, _ => leafTM k tm ι L
  | d + 1, hd, pol =>
      let idx : Fin k := ⟨k - (d + 1), by omega⟩
      let pSub := phLevelTM k tm ι L d (by omega) (!pol)
      haveI := pSub.fin
      let tmInit := (initLvlTM (!pol)).extendTapes (phEInit k (ntapes Symbol) L idx)
      let tmBody := pSub.tm.seq
        (((accUpdateTM pol).extendTapes (phEAcc k (ntapes Symbol) L idx)).seq
          ((incrTM false).extendTapes (phEIncr k (ntapes Symbol) L idx)))
      let tmLoop := MultiTapeTM.repeatUntilBlank (phFi k (ntapes Symbol) L idx) tmBody
      let tmFin := (moveBitTM.extendTapes (phEAcc k (ntapes Symbol) L idx)).seq
        (clearTM.extendTapes (phECi k (ntapes Symbol) L idx))
      ⟨_, tmInit.seq (tmLoop.seq tmFin), inferInstance⟩

private def phLevelTime (k : ℕ) (q : Polynomial ℕ) (n m : ℕ) : ℕ → ℕ
  | 0 => leafTime k q n m
  | d + 1 =>
      (2 * m + 3) +
        ((2 ^ m - 1 + 1) * (phLevelTime k q n m d + (1 + (2 * m + 2)) + 1) +
          (1 + (2 * m + 2)))

private def phLevelSpace (k NS L : ℕ) (q : Polynomial ℕ) (n m : ℕ) : ℕ → ℕ
  | 0 => leafSpace k NS L q n m
  | d + 1 =>
      let K := KPH k NS L
      let sBody := phLevelSpace k NS L q n m d +
        ((2 * (2 * 1 + 1) + (K - 2)) + (2 * (2 * (2 * m + 2) + 1) + (K - 2)))
      (4 * (2 * (2 * m + 3) + 1) + (K - 4)) +
        ((2 * K * sBody + K) +
          ((2 * (2 * 1 + 1) + (K - 2)) + (1 * (2 * (2 * m + 2) + 1) + (K - 1))))

private theorem isPolyEval_phLevelSpace (k NS L : ℕ) (q : Polynomial ℕ)
    {m : ℕ → ℕ} (hm : IsPolyEval m) (d : ℕ) :
    IsPolyEval (fun n => phLevelSpace k NS L q n (m n) d) := by
  induction d with
  | zero =>
      unfold phLevelSpace leafSpace
      have hkm : IsPolyEval fun n => k * (2 * m n + 1) :=
        IsPolyEval.mul (IsPolyEval.const _)
          (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hm) (IsPolyEval.const _))
      have hrt : IsPolyEval fun n => roundTime q n (k * (2 * m n + 1)) := by
        unfold roundTime buildTime
        refine IsPolyEval.add (IsPolyEval.add ?_ ?_) (IsPolyEval.const _)
        · refine IsPolyEval.add (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) IsPolyEval.id)
            (IsPolyEval.mul (IsPolyEval.const _) hkm)) (IsPolyEval.const _)
        · refine IsPolyEval.mul (IsPolyEval.const _) (IsPolyEval.comp q ?_)
          exact IsPolyEval.add (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) IsPolyEval.id)
            (IsPolyEval.const _)) (IsPolyEval.mul (IsPolyEval.const _) hkm)
      refine (isPolyEval_packSpace (KPH k NS L) hm k).add (IsPolyEval.add ?_ ?_)
      · refine IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
          (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hrt) (IsPolyEval.const _)))
          (IsPolyEval.const _)
      · refine IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
          (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
            (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hkm) (IsPolyEval.const _)))
            (IsPolyEval.const _))) (IsPolyEval.const _)
  | succ d ih =>
      unfold phLevelSpace
      have h2m3 : IsPolyEval fun n => 2 * m n + 3 :=
        IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hm) (IsPolyEval.const _)
      have h2m2 : IsPolyEval fun n => 2 * m n + 2 :=
        IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hm) (IsPolyEval.const _)
      have hsBody : IsPolyEval fun n =>
          phLevelSpace k NS L q n (m n) d +
            ((2 * (2 * 1 + 1) + (KPH k NS L - 2)) +
              (2 * (2 * (2 * m n + 2) + 1) + (KPH k NS L - 2))) :=
        ih.add (IsPolyEval.add (IsPolyEval.const _)
          (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
            (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) h2m2) (IsPolyEval.const _)))
            (IsPolyEval.const _)))
      refine IsPolyEval.add
        (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
          (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) h2m3) (IsPolyEval.const _)))
          (IsPolyEval.const _))
        (IsPolyEval.add
          (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hsBody) (IsPolyEval.const _))
          (IsPolyEval.add (IsPolyEval.const _)
            (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
              (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) h2m2) (IsPolyEval.const _)))
              (IsPolyEval.const _))))

private theorem transformsTapes_phLevel {Symbol : Type} [Fintype Symbol] [Inhabited Symbol]
    {k L : ℕ} {tm : SingleTapeTM Symbol} {ι : Bool → Symbol}
    (hι : Function.Injective ι) (R' : List Bool × List Bool → Bool) (q : Polynomial ℕ)
    (hdec : ∀ p, tm.OutputsWithinTime ((bitEncode p).map ι) [ι (R' p)]
      (q.eval (bitEncode p).length))
    (n m : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k) (pol : Bool) (cs : List (List Bool)),
      cs.length = k - d → (∀ c ∈ cs, c.length = m) →
      MultiTapeTM.TransformsTapes (phLevelTM k tm ι L d hd pol).tm
        (fun input ws => input.length = n ∧ phStateOk [] [] ws d cs m)
        (fun input ws ws' e => e = [] ∧
          ws' = Function.update ws (phAns k (ntapes Symbol) L) [phEval R' input m d pol cs])
        (phLevelTime k q n m d) (phLevelSpace k (ntapes Symbol) L q n m d) := by
  set NS := ntapes Symbol
  set K := KPH k NS L
  change ∀ (d : ℕ) (hd : d ≤ k) (pol : Bool) (cs : List (List Bool)),
    cs.length = k - d → (∀ c ∈ cs, c.length = m) →
    MultiTapeTM.TransformsTapes (phLevelTM k tm ι L d hd pol).tm
      (fun input ws => input.length = n ∧ phStateOk (NS := NS) [] [] ws d cs m)
      (fun input ws ws' e => e = [] ∧
        ws' = Function.update ws (phAns k NS L) [phEval R' input m d pol cs])
      (phLevelTime k q n m d) (phLevelSpace k NS L q n m d)
  intro d
  induction d with
  | zero =>
      intro hd pol cs hcl hcm
      simpa [phLevelTM, phLevelTime, phLevelSpace, phEval] using
        transformsTapes_leaf (L := L) hι R' q hdec n m cs (by omega) hcm
  | succ d ih =>
      intro hd pol cs hcl hcm
      let idx : Fin k := ⟨k - (d + 1), by omega⟩
      have hidx_val : idx.val = k - (d + 1) := rfl
      have hInit := transformsTapes_extendTapes (phEInit k NS L idx)
        (transformsTapes_initLvl (!pol) m)
      -- State helper during level `idx` loop: only `C_idx`, `F_idx`, `A_idx` differ from `ws0`
      let lvlState (ws0 : Fin K → List Bool) (j : ℕ) (acc : Bool) (flag : List Bool) :
          Fin K → List Bool :=
        Function.update
          (Function.update
            (Function.update ws0 (phCi k NS L idx) (cnt m j))
            (phFi k NS L idx) flag)
          (phAi k NS L idx) [acc]
      have hlvl_ne : ∀ l : Fin K, l ≠ phCi k NS L idx → l ≠ phFi k NS L idx → l ≠ phAi k NS L idx →
          ∀ ws0 j acc fl, lvlState ws0 j acc fl l = ws0 l := by
        intro l h1 h2 h3 ws0 j acc fl
        simp [lvlState, Function.update_of_ne h3, Function.update_of_ne h2,
          Function.update_of_ne h1]
      have hlvl_C : ∀ ws0 j acc fl, lvlState ws0 j acc fl (phCi k NS L idx) = cnt m j := by
        intro ws0 j acc fl
        have h1 : phCi k NS L idx ≠ phAi k NS L idx := by simp [phCi, phAi, Fin.ext_iff]
        have h2 : phCi k NS L idx ≠ phFi k NS L idx := by simp [phCi, phFi, Fin.ext_iff]
        simp [lvlState, Function.update_of_ne h1, Function.update_of_ne h2]
      have hlvl_F : ∀ ws0 j acc fl, lvlState ws0 j acc fl (phFi k NS L idx) = fl := by
        intro ws0 j acc fl
        have h1 : phFi k NS L idx ≠ phAi k NS L idx := by simp [phFi, phAi, Fin.ext_iff]
        simp [lvlState, Function.update_of_ne h1]
      have hlvl_A : ∀ ws0 j acc fl, lvlState ws0 j acc fl (phAi k NS L idx) = [acc] := by
        intro ws0 j acc fl; simp [lvlState]
      have hlvl_ok : ∀ ws0 j acc, phStateOk (NS := NS) [] [] ws0 (d + 1) cs m →
          phStateOk (NS := NS) [] [] (lvlState ws0 j acc [true]) d (cs ++ [cnt m j]) m := by
        intro ws0 j acc ⟨hC, hA, hO, hSim, hU, _, hCi, hRest⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, by simp [hcl]; omega, ?_, ?_⟩
        · rw [hlvl_ne _ (by simp [phC, phCi, Fin.ext_iff]; omega)
            (by simp [phC, phFi, Fin.ext_iff])
            (by simp [phC, phAi, Fin.ext_iff])]; exact hC
        · rw [hlvl_ne _ (by simp [phAns, phCi, Fin.ext_iff]; omega)
            (by simp [phAns, phFi, Fin.ext_iff])
            (by simp [phAns, phAi, Fin.ext_iff])]; exact hA
        · rw [hlvl_ne _ (by simp [phOrg, phCi, Fin.ext_iff]; omega)
            (by simp [phOrg, phFi, Fin.ext_iff]; omega)
            (by simp [phOrg, phAi, Fin.ext_iff]; omega)]; exact hO
        · intro l hl
          rw [hlvl_ne l (by intro h; subst h; simp [phCi] at hl; omega)
            (by intro h; subst h; simp [phFi] at hl; omega)
            (by intro h; subst h; simp [phAi] at hl; omega)]
          exact hSim l hl
        · rw [hlvl_ne _ (by simp [phU, phCi, Fin.ext_iff]; omega)
            (by simp [phU, phFi, Fin.ext_iff]; omega)
            (by simp [phU, phAi, Fin.ext_iff]; omega)]; exact hU
        · intro i hi
          by_cases heq : i.val = k - (d + 1)
          · have hi_eq : i = idx := Fin.ext heq
            subst hi_eq
            rw [hlvl_C, List.getD_eq_getElem _ _ (by simp [hcl]; omega)]
            simp [hcl, hidx_val]
          · have hlt : i.val < k - (d + 1) := by omega
            rw [hlvl_ne _ (by simp [phCi, Fin.ext_iff]; omega)
              (by simp [phCi, phFi, Fin.ext_iff]; omega)
              (by simp [phCi, phAi, Fin.ext_iff]; omega),
              hCi i hlt, List.getD_append _ _ _ _ (by omega)]
        · intro i hi
          have hgt : k - (d + 1) < i.val := by omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hlvl_ne _ (by simp [phCi, Fin.ext_iff]; omega)
              (by simp [phCi, phFi, Fin.ext_iff]; omega)
              (by simp [phCi, phAi, Fin.ext_iff]; omega)]; exact (hRest i (by omega)).1
          · rw [hlvl_ne _ (by simp [phFi, phCi, Fin.ext_iff]; omega)
              (by simp [phFi, Fin.ext_iff]; omega)
              (by simp [phFi, phAi, Fin.ext_iff]; omega)]; exact (hRest i (by omega)).2.1
          · rw [hlvl_ne _ (by simp [phAi, phCi, Fin.ext_iff]; omega)
              (by simp [phAi, phFi, Fin.ext_iff]; omega)
              (by simp [phAi, Fin.ext_iff]; omega)]; exact (hRest i (by omega)).2.2
      -- One body iteration at counter `j < 2 ^ m`
      let tmBody := (phLevelTM k tm ι L d (by omega) (!pol)).tm.seq
        (((accUpdateTM pol).extendTapes (phEAcc k NS L idx)).seq
          ((incrTM false).extendTapes (phEIncr k NS L idx)))
      let bodyT := phLevelTime k q n m d + (1 + (2 * m + 2))
      let bodyS := phLevelSpace k NS L q n m d +
        ((2 * (2 * 1 + 1) + (K - 2)) + (2 * (2 * (2 * m + 2) + 1) + (K - 2)))
      have hbody : ∀ (ws0 : Fin K → List Bool) (j : ℕ) (hj : j < 2 ^ m),
          phStateOk (NS := NS) [] [] ws0 (d + 1) cs m →
          MultiTapeTM.TransformsTapes tmBody
            (fun input ws => input.length = n ∧
              ws = lvlState ws0 j (phPartial R' input m d pol cs j) [true])
            (fun input _ ws' e => e = [] ∧
              ws' = lvlState ws0 (j + 1) (phPartial R' input m d pol cs (j + 1))
                (if j + 1 = 2 ^ m then [] else [true]))
            bodyT bodyS := by
        intro ws0 j hj hok0
        have hSub := ih (by omega) (!pol) (cs ++ [cnt m j]) (by simp [hcl]; omega)
          (fun c hc => by
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hcm c hc
            · exact length_cnt m j)
        have hSub' : MultiTapeTM.TransformsTapes (phLevelTM k tm ι L d (by omega) (!pol)).tm
            (fun input ws => input.length = n ∧
              ws = lvlState ws0 j (phPartial R' input m d pol cs j) [true])
            (fun input _ ws' e => e = [] ∧
              ws' = Function.update (lvlState ws0 j (phPartial R' input m d pol cs j) [true])
                (phAns k NS L) [phEval R' input m d (!pol) (cs ++ [cnt m j])])
            (phLevelTime k q n m d) (phLevelSpace k NS L q n m d) :=
          hSub.imp
            (fun input ws ⟨hn, hws⟩ => ⟨hn, hws ▸ hlvl_ok ws0 j _ hok0⟩)
            (fun input ws ws' e ⟨_, hws⟩ ⟨he, hws'⟩ => ⟨he, by rw [hws', hws]⟩) le_rfl le_rfl
        have hAcc := transformsTapes_extendTapes (phEAcc k NS L idx)
          (transformsTapes_accUpdate pol)
        have hInc := transformsTapes_extendTapes (phEIncr k NS L idx)
          (transformsTapes_incr (cnt m j))
        have hne_AA : phAi k NS L idx ≠ phAns k NS L := by simp [phAi, phAns, Fin.ext_iff]
        have hAcc' : MultiTapeTM.TransformsTapes
            ((accUpdateTM pol).extendTapes (phEAcc k NS L idx))
            (fun input ws => ws = Function.update
              (lvlState ws0 j (phPartial R' input m d pol cs j) [true])
              (phAns k NS L) [phEval R' input m d (!pol) (cs ++ [cnt m j])])
            (fun input _ ws' e => e = [] ∧
              ws' = lvlState ws0 j (phPartial R' input m d pol cs (j + 1)) [true])
            1 (2 * (2 * 1 + 1) + (K - 2)) :=
          hAcc.imp
            (fun input ws hws => by
              rw [hws]
              exact ⟨phPartial R' input m d pol cs j,
                phEval R' input m d (!pol) (cs ++ [cnt m j]),
                by simp [phEAcc, Function.update_of_ne hne_AA, hlvl_A],
                by simp [phEAcc]⟩)
            (fun input ws ws' e hws ⟨v, hvAll, hws'⟩ => by
              have h0 : (ws ∘ phEAcc k NS L idx) 0 = [phPartial R' input m d pol cs j] := by
                rw [hws]; simp [phEAcc, Function.update_of_ne hne_AA, hlvl_A]
              have h1 : (ws ∘ phEAcc k NS L idx) 1 =
                  [phEval R' input m d (!pol) (cs ++ [cnt m j])] := by
                rw [hws]; simp [phEAcc]
              obtain ⟨hv, he⟩ := hvAll _ _ h0 h1
              have ha'_eq : (if pol then
                  phPartial R' input m d pol cs j || phEval R' input m d (!pol) (cs ++ [cnt m j])
                else
                  phPartial R' input m d pol cs j &&
                    phEval R' input m d (!pol) (cs ++ [cnt m j])) =
                  phPartial R' input m d pol cs (j + 1) := by
                rw [phPartial_succ]; cases pol <;> rfl
              refine ⟨he, ?_⟩
              rw [hws', hv, ha'_eq, hws]
              refine placeWords_ext _ _ _ _ (fun x => ?_) (fun l hl => ?_)
              · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
                · simp [phEAcc, hlvl_A]
                · simp only [phEAcc, mkEmb_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
                  rw [hlvl_ne _ (by simp [phAns, phCi, Fin.ext_iff]; omega)
                    (by simp [phAns, phFi, Fin.ext_iff])
                    (by simp [phAns, phAi, Fin.ext_iff])]
                  exact hok0.2.1
              · have h0' := hl 0; have h1' := hl 1
                simp only [phEAcc, mkEmb_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one] at h0' h1'
                rw [Function.update_of_ne (Ne.symm h1')]
                simp [lvlState, Function.update_of_ne (Ne.symm h0')]) le_rfl le_rfl
        have hInc' : MultiTapeTM.TransformsTapes
            ((incrTM false).extendTapes (phEIncr k NS L idx))
            (fun input ws => ws = lvlState ws0 j (phPartial R' input m d pol cs (j + 1)) [true])
            (fun input _ ws' e => e = [] ∧
              ws' = lvlState ws0 (j + 1) (phPartial R' input m d pol cs (j + 1))
                (if j + 1 = 2 ^ m then [] else [true]))
            (2 * m + 2) (2 * (2 * (2 * m + 2) + 1) + (K - 2)) :=
          hInc.imp
            (fun _ ws hws => by
              rw [hws]; refine ⟨by simp [phEIncr, hlvl_C], by simp [phEIncr, hlvl_F]⟩)
            (fun input ws ws' e hws ⟨v, ⟨hv, he⟩, hws'⟩ => by
              refine ⟨he, ?_⟩
              have hf : (if (incrList (cnt m j)).2 then ([] : List Bool) else [true]) =
                  if j + 1 = 2 ^ m then [] else [true] := by
                have ho := overflow_cnt m j hj
                by_cases h : j + 1 = 2 ^ m
                · rw [ite_eq_left (ho.mpr h), ite_eq_left h]
                · rw [ite_eq_right (fun h' => h (ho.mp h')), ite_eq_right h]
              rw [hws', hv, hws]
              refine placeWords_ext _ _ _ _ (fun x => ?_) (fun l hl => ?_)
              · fin_cases x
                · simp [phEIncr, hlvl_C, cnt_succ, incr]
                · simp [phEIncr, hlvl_F, hf]
              · have h0 := hl 0; have h1 := hl 1
                simp only [phEIncr, mkEmb_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one] at h0 h1
                by_cases hA : l = phAi k NS L idx
                · subst hA; simp [hlvl_A]
                · simp [lvlState, Function.update_of_ne hA,
                    Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h0)])
            (by rw [length_cnt]) (by rw [length_cnt])
        have hAccIncr := MultiTapeTM.transformsTapes_seq hAcc' hInc' (fun _ _ _ _ _ hQ => hQ.2)
        have hFull := MultiTapeTM.transformsTapes_seq hSub' hAccIncr (fun _ _ _ _ _ hQ => hQ.2)
        refine hFull.imp (fun _ _ h => h) ?_ le_rfl le_rfl
        rintro _ _ ws'' e _ ⟨w1, e0, e1, ⟨rfl, rfl⟩, ⟨w2, e2, e3, ⟨rfl, rfl⟩, ⟨rfl, hws''⟩, rfl⟩,
          rfl⟩
        exact ⟨rfl, hws''⟩
      -- Assemble init + repeatUntilBlank + finish for a fixed starting `ws0`
      intro input ws0 out ⟨hn, hok0⟩
      -- 1. Init step
      have hTInit : MultiTapeTM.TransformsTapes
          ((initLvlTM (!pol)).extendTapes (phEInit k NS L idx))
          (fun inp w => inp = input ∧ w = ws0)
          (fun inp _ w' e => inp = input ∧ e = [] ∧
            w' = lvlState ws0 0 (phPartial R' inp m d pol cs 0) [true])
          (2 * m + 3) (4 * (2 * (2 * m + 3) + 1) + (K - 4)) :=
        hInit.imp
          (fun inp w ⟨hi, hw⟩ => by
            subst hi; subst hw
            have hR := hok0.2.2.2.2.2.2.2 idx (by omega)
            exact ⟨by simpa [phEInit] using hok0.2.2.2.2.1,
              by simpa [phEInit] using hR.1,
              by simpa [phEInit] using hR.2.1,
              by simpa [phEInit] using hR.2.2⟩)
          (fun inp w w' e ⟨hi, hw⟩ ⟨v, ⟨hv, he⟩, hws'⟩ => by
            subst hi; subst hw
            refine ⟨rfl, he, ?_⟩
            rw [hws', hv, phPartial_zero]
            refine placeWords_ext _ _ _ _ (fun a => ?_) (fun l hl => ?_)
            · obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
              · simp only [phEInit, mkEmb_apply, Function.comp_apply, Matrix.cons_val_zero]
                rw [hlvl_ne _ (by simp [phU, phCi, Fin.ext_iff]; omega)
                  (by simp [phU, phFi, Fin.ext_iff]; omega)
                  (by simp [phU, phAi, Fin.ext_iff]; omega)]
              · simp [phEInit, hlvl_C, cnt]
              · simp [phEInit, hlvl_F]
              · simp [phEInit, hlvl_A]
            · have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
              simp only [phEInit, mkEmb_apply, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
                Matrix.cons_val_zero] at h1 h2 h3
              rw [hlvl_ne l (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)]) le_rfl le_rfl
      -- 2. Loop
      have hLoop : MultiTapeTM.TransformsTapes
          (MultiTapeTM.repeatUntilBlank (phFi k NS L idx) tmBody)
          (fun inp w => inp = input ∧ w = lvlState ws0 0 (phPartial R' inp m d pol cs 0) [true])
          (fun inp _ w' e => inp = input ∧ e = [] ∧
            w' = lvlState ws0 (2 ^ m) (phEval R' inp m (d + 1) pol cs) [])
          ((2 ^ m - 1 + 1) * (bodyT + 1)) (2 * K * bodyS + K) := by
        have h1 := Nat.one_le_two_pow (n := m)
        refine (MultiTapeTM.transformsTapes_repeatUntilBlank (phFi k NS L idx)
          (P := fun j inp w em => inp = input ∧ em = [] ∧
            w = lvlState ws0 j (phPartial R' inp m d pol cs j) [true])
          (R := fun inp w em => inp = input ∧ em = [] ∧
            w = lvlState ws0 (2 ^ m) (phEval R' inp m (d + 1) pol cs) [])
          (rounds := 2 ^ m - 1) (fun j hj em => ?_) (fun em => ?_)).imp
          (fun inp w ⟨hi, hw⟩ => ⟨hi, rfl, hw⟩) (fun _ _ _ _ _ h => h) le_rfl le_rfl
        · refine (hbody ws0 j (by omega) hok0).imp
            (fun inp w ⟨hi, _, hw⟩ => ⟨hi ▸ hn, hw⟩)
            (fun inp w w' e ⟨hi, hem, _⟩ ⟨he, hws'⟩ => by
              rw [ite_eq_right (by omega)] at hws'
              refine ⟨⟨hi, by simp [hem, he], hws'⟩, ?_⟩
              simp [hws', hlvl_F]) le_rfl le_rfl
        · refine (hbody ws0 (2 ^ m - 1) (by omega) hok0).imp
            (fun inp w ⟨hi, _, hw⟩ => ⟨hi ▸ hn, hw⟩)
            (fun inp w w' e ⟨hi, hem, _⟩ ⟨he, hws'⟩ => by
              rw [Nat.sub_add_cancel h1, ite_eq_left rfl, phPartial_full] at hws'
              refine ⟨⟨hi, by simp [hem, he], hws'⟩, ?_⟩
              simp [hws', hlvl_F]) le_rfl le_rfl
      -- 3. Finish (move `A_idx` to `ANS`, clear `C_idx`)
      let res := phEval R' input m (d + 1) pol cs
      have hMove := transformsTapes_extendTapes (phEAcc k NS L idx) (transformsTapes_moveBit res)
      have hClrC := transformsTapes_extendTapes (phECi k NS L idx) (transformsTapes_clear m)
      have hFin : MultiTapeTM.TransformsTapes
          ((moveBitTM.extendTapes (phEAcc k NS L idx)).seq
            (clearTM.extendTapes (phECi k NS L idx)))
          (fun inp w => inp = input ∧ w = lvlState ws0 (2 ^ m) res [])
          (fun _ _ w' e => e = [] ∧ w' = Function.update ws0 (phAns k NS L) [res])
          (1 + (2 * m + 2))
          ((2 * (2 * 1 + 1) + (K - 2)) + (1 * (2 * (2 * m + 2) + 1) + (K - 1))) := by
        have hM' : MultiTapeTM.TransformsTapes (moveBitTM.extendTapes (phEAcc k NS L idx))
            (fun inp w => inp = input ∧ w = lvlState ws0 (2 ^ m) res [])
            (fun _ _ w' e => e = [] ∧
              w' = Function.update (Function.update ws0 (phAns k NS L) [res])
                (phCi k NS L idx) (cnt m (2 ^ m)))
            1 (2 * (2 * 1 + 1) + (K - 2)) :=
          hMove.imp
            (fun inp w ⟨hi, hw⟩ => by
              subst hi; rw [hw]
              refine ⟨by simp [phEAcc, hlvl_A], ?_⟩
              simp only [Function.comp_apply, phEAcc, mkEmb_apply, Matrix.cons_val_one,
                Matrix.cons_val_zero]
              rw [hlvl_ne _ (by simp [phAns, phCi, Fin.ext_iff]; omega)
                (by simp [phAns, phFi, Fin.ext_iff])
                (by simp [phAns, phAi, Fin.ext_iff])]
              exact hok0.2.1)
            (fun inp w w' e ⟨_, hw⟩ ⟨v, ⟨hv, he⟩, hws'⟩ => by
              refine ⟨he, ?_⟩
              rw [hws', hv, hw]
              have hR := hok0.2.2.2.2.2.2.2 idx (by omega)
              refine placeWords_ext _ _ _ _ (fun a => ?_) (fun l hl => ?_)
              · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
                · have h1 : phAi k NS L idx ≠ phCi k NS L idx := by simp [phAi, phCi, Fin.ext_iff]
                  have h2 : phAi k NS L idx ≠ phAns k NS L := by simp [phAi, phAns, Fin.ext_iff]
                  simp [phEAcc, Function.update_of_ne h1, Function.update_of_ne h2, hR.2.2]
                · have h1 : phAns k NS L ≠ phCi k NS L idx := by
                    simp [phAns, phCi, Fin.ext_iff]; omega
                  simp [phEAcc, Function.update_of_ne h1]
              · have h0 := hl 0; have h1 := hl 1
                simp only [phEAcc, mkEmb_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one] at h0 h1
                by_cases hC : l = phCi k NS L idx
                · subst hC; simp [hlvl_C]
                · by_cases hF : l = phFi k NS L idx
                  · subst hF
                    simp [hlvl_F, Function.update_of_ne hC, Function.update_of_ne (Ne.symm h1),
                      hR.2.1]
                  · rw [hlvl_ne l hC hF (Ne.symm h0)]
                    simp [Function.update_of_ne hC, Function.update_of_ne (Ne.symm h1)])
            le_rfl le_rfl
        have hC' : MultiTapeTM.TransformsTapes (clearTM.extendTapes (phECi k NS L idx))
            (fun _ w => w = Function.update (Function.update ws0 (phAns k NS L) [res])
              (phCi k NS L idx) (cnt m (2 ^ m)))
            (fun _ _ w' e => e = [] ∧ w' = Function.update ws0 (phAns k NS L) [res])
            (2 * m + 2) (1 * (2 * (2 * m + 2) + 1) + (K - 1)) :=
          hClrC.imp
            (fun _ w hw => by rw [hw]; simp [phECi, length_cnt])
            (fun _ w w' e hw ⟨v, ⟨hv, he⟩, hws'⟩ => by
              refine ⟨he, ?_⟩
              rw [hws', hv, hw]
              have hR := hok0.2.2.2.2.2.2.2 idx (by omega)
              refine placeWords_ext _ _ _ _ (fun a => ?_) (fun l hl => ?_)
              · obtain rfl : a = 0 := by omega
                have hne : phCi k NS L idx ≠ phAns k NS L := by
                  simp [phCi, phAns, Fin.ext_iff]; omega
                simp [phECi, Function.update_of_ne hne, hR.1]
              · have h0 := hl 0
                simp only [phECi, mkEmb_apply, Matrix.cons_val_zero] at h0
                simp [Function.update_of_ne (Ne.symm h0)]) le_rfl le_rfl
        have hseq := MultiTapeTM.transformsTapes_seq hM' hC' (fun _ _ _ _ _ hQ => hQ.2)
        refine hseq.imp (fun _ _ h => h) ?_ le_rfl le_rfl
        rintro _ _ w'' e _ ⟨w1, e0, e1, ⟨rfl, rfl⟩, ⟨rfl, hws''⟩, rfl⟩
        exact ⟨rfl, hws''⟩
      have hLF := MultiTapeTM.transformsTapes_seq hLoop hFin
        (fun inp _ _ _ _ ⟨hi, _, hw⟩ => ⟨hi, by subst hi; exact hw⟩)
      have hAll := MultiTapeTM.transformsTapes_seq hTInit hLF
        (fun _ _ _ _ _ ⟨hi, _, hw⟩ => ⟨hi, hw⟩)
      obtain ⟨wsf, ef, ⟨w1, e0, e1, ⟨_, he0, rfl⟩, ⟨w2, e2, e3, ⟨_, he2, rfl⟩, ⟨he3, hwf⟩, he1⟩,
        hef⟩, pf, hhf, hlf, htf, hsf⟩ := hAll input ws0 out ⟨rfl, rfl⟩
      exact ⟨wsf, ef, ⟨by simp [hef, he0, he1, he2, he3], hwf⟩, pf, hhf, hlf, htf, hsf⟩

/-- Whole machine deciding a `SigmaK k` language in PSPACE. -/
private def phWholeTM {Symbol : Type} [Fintype Symbol] [Inhabited Symbol]
    (k : ℕ) (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) (cs : List ℕ) :
    PackedTM (KPH k (ntapes Symbol) cs.length) :=
  let NS := ntapes Symbol
  let L := cs.length
  let K := KPH k NS L
  let pL := phLevelTM k tm ι L k le_rfl true
  haveI := pL.fin
  ⟨_, (hornerTM K cs (4 + NS + 3 * k) (phHorner_lt k NS L)).seq
      ((setTrueTM.extendTapes (phEOrg k NS L)).seq
        (pL.tm.seq (verdictTM.extendTapes (phEAns k NS L)))), inferInstance⟩

private def phWholeTime (k : ℕ) (cs : List ℕ) (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  hornerTime cs 0 n + (1 + (phLevelTime k q n (hornerVal cs 0 n) k + 4))

private def phWholeSpace (k NS : ℕ) (cs : List ℕ) (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  let K := KPH k NS cs.length
  hornerSpace K cs 0 n +
    ((1 * (2 * 1 + 1) + (K - 1)) +
      (phLevelSpace k NS cs.length q n (hornerVal cs 0 n) k +
        (1 * (2 * 4 + 1) + (K - 1))))

private theorem isPolyEval_phWholeSpace (k NS : ℕ) (cs : List ℕ) (q : Polynomial ℕ) :
    IsPolyEval (phWholeSpace k NS cs q) := by
  have hv : IsPolyEval fun n => hornerVal cs 0 n := by simpa using isPolyEval_hornerVal cs 0
  have hs : IsPolyEval fun n => hornerSpace (KPH k NS cs.length) cs 0 n := by
    simpa using isPolyEval_hornerSpace (KPH k NS cs.length) cs 0
  have hl := isPolyEval_phLevelSpace k NS cs.length q hv k
  unfold phWholeSpace
  exact hs.add (IsPolyEval.add (IsPolyEval.const _) (hl.add (IsPolyEval.const _)))

private theorem sigmaK_subset_pspace (k : ℕ) : SigmaK k ⊆ PSPACE := by
  rintro L ⟨p, R, hR, hLR⟩
  let R' : List Bool × List Bool → Bool := fun q => R (q.1, parseChunks q.2)
  have hR' : IsPolyTime R' := isPolyTime_wrap hR
  obtain ⟨Symbol, _, _, ι, hι, tm, q, hdec⟩ := exists_singleTape_pair hR'
  let pM : Polynomial ℕ := Polynomial.C 2 * p + Polynomial.C 1
  set cs := hcoeffs (pM.natDegree + 1) pM
  have hm : ∀ n, hornerVal cs 0 n = 2 * p.eval n + 1 := fun n => by
    change hornerVal (hcoeffs (pM.natDegree + 1) pM) 0 n = _
    rw [hornerVal_hcoeffs (pM.natDegree + 1) pM (Or.inl (by omega)) n]
    simp [pM]
  obtain ⟨S, hS⟩ := isPolyEval_phWholeSpace k (ntapes Symbol) cs q
  obtain ⟨d, C, hC⟩ := exists_eval_le S
  set NS := ntapes Symbol
  set K := KPH k NS cs.length
  have key : ∀ w, (phWholeTM k tm ι cs).tm.ComputesInTimeAndSpace w
      [Turing.MultiTapeTM.indicator (langOf L) w]
      (phWholeTime k cs q w.length) (phWholeSpace k NS cs q w.length) := by
    intro w
    set n := w.length
    set m := hornerVal cs 0 n
    have hH := (transformsTapes_horner K cs (4 + NS + 3 * k) (phHorner_lt k NS cs.length) 0 n).imp
      (P' := fun input ws => input.length = n ∧ ws = fun _ => [])
      (Q' := fun input _ ws' e => input.length = n ∧ (ws' (phU k NS cs.length)).length = m ∧
        (∀ l : Fin K, l.val < 4 + NS + 3 * k → ws' l = []) ∧ e = [])
      (fun input ws ⟨hn, hws⟩ => ⟨hn, fun l _ => by simp [hws], fun l _ _ => by simp [hws]⟩)
      (fun input ws ws' e ⟨hn, hws⟩ ⟨h1, h2, h3⟩ =>
        ⟨hn, h1 _ (by simp [phU]), fun l hl => by rw [h2 l (by omega), hws], h3⟩) le_rfl le_rfl
    have hO := (transformsTapes_extendTapes (phEOrg k NS cs.length) transformsTapes_setTrue).imp
      (P' := fun input ws => input.length = n ∧ (ws (phU k NS cs.length)).length = m ∧
        (∀ l : Fin K, l.val < 4 + NS + 3 * k → ws l = []))
      (Q' := fun input _ ws' e => input.length = n ∧ phStateOk (NS := NS) [] [] ws' k [] m ∧
        e = [])
      (fun _ ws ⟨_, _, h0⟩ => by
        simpa [phEOrg] using h0 (phOrg k NS cs.length) (by simp [phOrg]; omega))
      (fun input ws ws' e ⟨hn, hU, h0⟩ ⟨v, ⟨hv, he⟩, hws'⟩ => by
        refine ⟨hn, ?_, he⟩
        rw [hws', hv]
        have hget : ∀ l : Fin K, l ≠ phOrg k NS cs.length →
            placeWords (phEOrg k NS cs.length) ![[true]] ws l = ws l := fun l hl =>
          placeWords_of_notMem _ _ _ (by
            rintro ⟨j, hj⟩; fin_cases j; exact hl hj.symm)
        refine ⟨?_, ?_, ?_, ?_, ?_, by simp, fun i hi => by omega, ?_⟩
        · rw [hget _ (by simp [phC, phOrg, Fin.ext_iff])]; exact h0 _ (by simp [phC])
        · rw [hget _ (by simp [phAns, phOrg, Fin.ext_iff])]; exact h0 _ (by simp [phAns]; omega)
        · exact placeWords_apply_emb (phEOrg k NS cs.length) ![[true]] ws 0
        · intro l hl
          rw [hget l (by intro h; subst h; simp [phOrg] at hl)]
          exact h0 l (by omega)
        · rw [hget _ (by simp [phU, phOrg, Fin.ext_iff]; omega)]; exact hU
        · intro i _
          refine ⟨?_, ?_, ?_⟩
          · rw [hget _ (by simp [phCi, phOrg, Fin.ext_iff]; omega)]
            exact h0 _ (by simp [phCi])
          · rw [hget _ (by simp [phFi, phOrg, Fin.ext_iff]; omega)]
            exact h0 _ (by simp [phFi]; omega)
          · rw [hget _ (by simp [phAi, phOrg, Fin.ext_iff]; omega)]
            exact h0 _ (by simp [phAi]; omega))
      le_rfl le_rfl
    have hL : MultiTapeTM.TransformsTapes (phLevelTM k tm ι cs.length k le_rfl true).tm
        (fun input ws => input.length = n ∧ phStateOk (NS := NS) [] [] ws k [] m)
        (fun input ws ws' e => e = [] ∧
          ws' = Function.update ws (phAns k NS cs.length) [phEval R' input m k true []])
        (phLevelTime k q n m k) (phLevelSpace k NS cs.length q n m k) :=
      transformsTapes_phLevel (L := cs.length) hι R' q hdec n m k le_rfl true [] (by simp) (by simp)
    have hV := (transformsTapes_extendTapes (phEAns k NS cs.length) (transformsTapes_verdict 0)).imp
      (P' := fun input ws => ws (phAns k NS cs.length) = [phEval R' input m k true []])
      (Q' := fun input _ _ e => e = [phEval R' input m k true []])
      (fun _ ws hA => by simp [phEAns, hA])
      (fun _ ws ws' e hA ⟨_, ⟨_, he⟩, _⟩ => by simp [he, phEAns, hA]) le_rfl le_rfl
    have hLV := MultiTapeTM.transformsTapes_seq hL hV (fun _ _ _ _ _ ⟨_, hws'⟩ => by simp [hws'])
    have hOLV := MultiTapeTM.transformsTapes_seq hO hLV (fun _ _ _ _ _ ⟨hn, hok, _⟩ => ⟨hn, hok⟩)
    have hAll := MultiTapeTM.transformsTapes_seq hH hOLV
      (fun _ _ _ _ _ ⟨hn, hU, h0, _⟩ => ⟨hn, hU, h0⟩)
    change MultiTapeTM.TransformsTapes (phWholeTM k tm ι cs).tm _ _ _ _ at hAll
    obtain ⟨ws', e, ⟨w1, e1, e2, ⟨_, _, _, rfl⟩, ⟨w2, e3, e4, ⟨_, _, rfl⟩,
      ⟨w3, e5, e6, ⟨rfl, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, pth, hh, hl, ht, hs⟩ :=
      hAll w (fun _ => []) [] ⟨rfl, rfl⟩
    rw [Turing.MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath]
    refine ⟨pth, by rw [hh]; exact (Turing.Cfg.init_eq_wordsCfg _ _).symm,
      by rw [hl]; rfl, ?_, ht, hs⟩
    rw [hl]
    change [] ++ [phEval R' w m k true []] = _
    simp only [List.nil_append, Turing.MultiTapeTM.indicator, langOf, Set.mem_ofPred_eq]
    have hiff : phEval R' w m k true [] = true ↔ L w = true := by
      rw [show m = 2 * p.eval w.length + 1 from hm w.length,
        phEval_iff_altQuant p R w k true []]
      simpa using (hLR w).symm
    by_cases hLw : L w = true
    · simp [hLw, hiff.mpr hLw]
    · have hfalse : phEval R' w m k true [] = false :=
        Bool.eq_false_iff.mpr (mt hiff.mp hLw)
      simp [hLw, hfalse]
  exact Set.mem_iUnion.mpr ⟨d, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr
    ⟨C, C, K, (phWholeTM k tm ι cs).St, (phWholeTM k tm ι cs).fin, (phWholeTM k tm ι cs).tm,
      fun w => (key w).1, fun w => (key w).2.2.mono (by rw [hS]; exact hC _),
      fun n => phWholeTime k cs q n, fun w => (key w).2.1⟩⟩

end PHLayout

end

end MultiTapeGadgets

/-! ### Main theorem -/

/-- **The polynomial hierarchy is contained in PSPACE.** Every decision problem in the polynomial
hierarchy PH belongs to PSPACE.

Source: L. J. Stockmeyer, "The
polynomial-time hierarchy", Theoretical Computer Science 3 (1977), 1-22; S. Arora and B.
Barak, Computational Complexity: A Modern Approach, 2009, Theorem 5.4. -/
public theorem ph_subset_pspace :
    PH ⊆ PSPACE := by
  intro L hL
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hL
  exact sigmaK_subset_pspace k hk

end MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACE
