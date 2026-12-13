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
import MathlibExt.Computability.TuringMachine.Cleanup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# One-way functions imply P ≠ NP

If a one-way function family `f` exists and `P = NP`, we define the prefix-extension language
`extLang evalf` checking whether a prefix `pref` can be extended to an `n`-bit preimage of `y`
(with `n` supplied in unary by a coin string `c` of length `n` and in binary by `bitEncode n`).
Since `extLang evalf ∈ NP = P`, a polynomial-time decider builds a preimage bit by bit in `n`
iterations, yielding a polynomial-time inverter with `q(n) = n` coins and inversion probability `1`
for every `n`, contradicting `Negligible`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP

open Turing Function Polynomial
open Cslib.Complexity.Classes Cslib.Complexity.DenseSAT
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program

/-! ### Prefix-extension specification and pure inversion correctness -/

private def extEnc (nEnc c pref y : List Bool) : List Bool :=
  delimit nEnc ++ delimit c ++ delimit pref ++ y

private def extVerifier (evalf : List Bool → List Bool) (z ext : List Bool) : Bool :=
  match undelimit z with
  | none => false
  | some (nEnc, r1) =>
      match undelimit r1 with
      | none => false
      | some (c, r2) =>
          match undelimit r2 with
          | none => false
          | some (pref, y) =>
              decide (pref.length + ext.length = c.length ∧
                evalf (delimit nEnc ++ Converter.encSnd (pref ++ ext)) = y)

private theorem extVerifier_extEnc (evalf : List Bool → List Bool)
    (nEnc c pref y ext : List Bool) :
    extVerifier evalf (extEnc nEnc c pref y) ext =
      decide (pref.length + ext.length = c.length ∧
        evalf (delimit nEnc ++ Converter.encSnd (pref ++ ext)) = y) := by
  simp only [extVerifier, extEnc, List.append_assoc, undelimit_delimit]

private theorem undelimit_length_eq :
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
      have := undelimit_length_eq rest a' t' hrec
      simp only [List.length_cons] at this ⊢
      omega

private theorem ext_length_le_of_extVerifier {evalf : List Bool → List Bool} {z ext : List Bool}
    (h : extVerifier evalf z ext = true) : ext.length ≤ z.length := by
  unfold extVerifier at h
  cases h1 : undelimit z with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨nEnc, r1⟩
      simp only [h1] at h
      cases h2 : undelimit r1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨c, r2⟩
          simp only [h2] at h
          cases h3 : undelimit r2 with
          | none => simp [h3] at h
          | some p3 =>
              rcases p3 with ⟨pref, y⟩
              simp only [h3, decide_eq_true_eq] at h
              have hl1 := undelimit_length_eq z nEnc r1 h1
              have hl2 := undelimit_length_eq r1 c r2 h2
              omega

private noncomputable def extLang (evalf : List Bool → List Bool) : DecisionProblem :=
  fun z =>
    open Classical in
    decide (∃ ext : List Bool, ext.length ≤ z.length ∧ extVerifier evalf z ext = true)

private theorem extLang_extEnc_iff (evalf : List Bool → List Bool)
    (nEnc c pref y : List Bool) :
    extLang evalf (extEnc nEnc c pref y) = true ↔
      ∃ ext : List Bool, pref.length + ext.length = c.length ∧
        evalf (delimit nEnc ++ Converter.encSnd (pref ++ ext)) = y := by
  classical
  simp only [extLang, decide_eq_true_eq, extVerifier_extEnc]
  constructor
  · rintro ⟨ext, _, h⟩; exact ⟨ext, h⟩
  · rintro ⟨ext, hlen, hev⟩
    refine ⟨ext, ?_, hlen, hev⟩
    simp only [extEnc, List.length_append, length_delimit]
    omega

private def invLoop (D : List Bool → Bool) (nEnc c y : List Bool) : ℕ → List Bool → List Bool
  | 0, pref => pref
  | k + 1, pref =>
      let b := D (extEnc nEnc c (pref ++ [true]) y)
      invLoop D nEnc c y k (pref ++ [b])

private theorem invLoop_correct {evalf : List Bool → List Bool} {D : List Bool → Bool}
    (hD : ∀ z, D z = extLang evalf z) (nEnc c y : List Bool) :
    ∀ (k : ℕ) (pref : List Bool),
      pref.length + k = c.length →
      (∃ ext : List Bool, pref.length + ext.length = c.length ∧
        evalf (delimit nEnc ++ Converter.encSnd (pref ++ ext)) = y) →
      (invLoop D nEnc c y k pref).length = c.length ∧
        evalf (delimit nEnc ++ Converter.encSnd (invLoop D nEnc c y k pref)) = y := by
  intro k
  induction k with
  | zero =>
      intro pref hlen ⟨ext, hext_len, hev⟩
      have he0 : ext = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst he0
      simp only [invLoop, List.append_nil] at hev ⊢
      exact ⟨by omega, hev⟩
  | succ k ih =>
      intro pref hlen ⟨ext, hext_len, hev⟩
      cases ext with
      | nil => simp at hext_len; omega
      | cons b ext' =>
          simp only [invLoop]
          have hDt : D (extEnc nEnc c (pref ++ [true]) y) =
              extLang evalf (extEnc nEnc c (pref ++ [true]) y) := hD _
          by_cases htrue : D (extEnc nEnc c (pref ++ [true]) y) = true
          · simp only [htrue]
            rw [hDt, extLang_extEnc_iff] at htrue
            exact ih (pref ++ [true]) (by simp; omega) htrue
          · have hfalse : D (extEnc nEnc c (pref ++ [true]) y) = false :=
              Bool.eq_false_iff.mpr htrue
            simp only [hfalse]
            have hb : b = false := by
              cases b with
              | false => rfl
              | true =>
                  exfalso
                  apply htrue
                  rw [hDt, extLang_extEnc_iff]
                  refine ⟨ext', by simp at hext_len ⊢; omega, ?_⟩
                  simpa [List.append_assoc] using hev
            subst hb
            refine ih (pref ++ [false]) (by simp; omega) ⟨ext', by simp at hext_len ⊢; omega, ?_⟩
            simpa [List.append_assoc] using hev

private def owfInv (D : List Bool → Bool) (inp : ℕ × List Bool × List Bool) : List Bool :=
  invLoop D (bitEncode inp.1) inp.2.2 inp.2.1 inp.2.2.length []

private theorem invertSucc_owfInv_eq_one (f : (n : ℕ) → (Fin n → Bool) → List Bool)
    {evalf : List Bool → List Bool} {D : List Bool → Bool}
    (hevf : ∀ n, ∀ x : Fin n → Bool, evalf (bitEncode (n, List.ofFn x)) = f n x)
    (hD : ∀ z, D z = extLang evalf z) (n : ℕ) :
    invertSucc f (owfInv D) n n = 1 := by
  have hall : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      f n (fun i => (owfInv D (n, f n p.1, List.ofFn p.2)).getD i.val false) = f n p.1 := by
    intro ⟨x, c⟩
    have hbit : ∀ w : List Bool,
        bitEncode (n, w) = delimit (bitEncode n) ++ Converter.encSnd w := by
      intro w
      change delimit (bitEncode n) ++ bitEncode w = _
      rw [Converter.bitEncode_list]
    have hpre : ∃ ext : List Bool, ([] : List Bool).length + ext.length = (List.ofFn c).length ∧
        evalf (delimit (bitEncode n) ++ Converter.encSnd ([] ++ ext)) = f n x := by
      refine ⟨List.ofFn x, by simp, ?_⟩
      simpa [hbit] using hevf n x
    have hres := invLoop_correct hD (bitEncode n) (List.ofFn c) (f n x) (List.ofFn c).length []
      (by simp) hpre
    have hlen : (owfInv D (n, f n x, List.ofFn c)).length = n := by
      simpa [owfInv] using hres.1
    have hofFn : List.ofFn (fun i : Fin n =>
        (owfInv D (n, f n x, List.ofFn c)).getD i.val false) =
        owfInv D (n, f n x, List.ofFn c) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    rw [← hevf n, hofFn, hbit]
    exact hres.2
  unfold invertSucc
  have hset : {p : (Fin n → Bool) × (Fin n → Bool) |
      f n (fun i => (owfInv D (n, f n p.1, List.ofFn p.2)).getD i.val false) = f n p.1} =
      Set.univ := by
    ext p; simpa only [Set.mem_ofPred_eq, Set.mem_univ, iff_true] using hall p
  rw [hset, Set.ncard_univ, Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  rw [← pow_add]
  have hne : ((2 : ℚ) ^ (n + n)) ≠ 0 := by positivity
  exact div_self hne

private theorem delimit_encSnd (a : List Bool) :
    delimit (Converter.encSnd a) = Converter.encFst a ++ [false] := by
  induction a with
  | nil => rfl
  | cons b t ih =>
      simp only [Converter.encSnd, Converter.encFst, List.flatMap_cons, List.cons_append,
        List.nil_append, delimit] at ih ⊢
      rw [ih]

private theorem bitEncode_pair_list (a b : List Bool) :
    bitEncode (a, b) = Converter.encFst a ++ false :: Converter.encSnd b := by
  change delimit (bitEncode a) ++ bitEncode b = _
  rw [Converter.bitEncode_list, Converter.bitEncode_list, delimit_encSnd]
  simp [List.append_assoc]

private theorem length_encFst (a : List Bool) : (Converter.encFst a).length = 6 * a.length := by
  simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private theorem length_encSnd (a : List Bool) : (Converter.encSnd a).length = 3 * a.length := by
  simp only [Converter.encSnd, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private theorem delimit_append_cons (a : List Bool) (x : Bool) (rest : List Bool) :
    delimit (a ++ [x]) ++ rest =
      (a.flatMap fun b => [true, b]) ++ true :: x :: false :: rest := by
  induction a with
  | nil => rfl
  | cons b t ih =>
      simp only [List.cons_append, delimit, List.flatMap_cons, List.cons_append, List.nil_append]
      rw [ih]

private theorem delimit_eq_flatMap (a rest : List Bool) :
    delimit a ++ rest = (a.flatMap fun b => [true, b]) ++ false :: rest := by
  induction a with
  | nil => rfl
  | cons b t ih =>
      simp only [delimit, List.cons_append, List.flatMap_cons, List.nil_append]
      rw [ih]

/-! ### Polynomial-time `FinTM2` verifier for `extVerifier` -/

section ExtVerifierTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive EStk
  | inp | out | zBuf | zStk | nStk | cStk | prefStk | prefBuf | extStk | extBuf
  deriving DecidableEq

private instance : Fintype EStk where
  elems := {.inp, .out, .zBuf, .zStk, .nStk, .cStk, .prefStk, .prefBuf, .extStk, .extBuf}
  complete x := by cases x <;> simp

private inductive ELab
  | readZ | revZ | readExt
  | undelN | undelNBit | undelC | undelCBit | undelP | undelPBit
  | checkPref | restPref | checkExt | restExt
  | emitExt | emitPref | emitNInit | emitN
  | cmpY | clean (res : Bool) | done (res : Bool)
  deriving DecidableEq

private def eLabList : List ELab :=
  [.readZ, .revZ, .readExt, .undelN, .undelNBit, .undelC, .undelCBit, .undelP, .undelPBit,
   .checkPref, .restPref, .checkExt, .restExt, .emitExt, .emitPref, .emitNInit, .emitN,
   .cmpY, .clean false, .clean true, .done false, .done true]

private instance : Fintype ELab :=
  Fintype.ofList eLabList fun l => by
    cases l with
    | clean r | done r => cases r <;> simp [eLabList]
    | _ => simp [eLabList]

private abbrev EK (M : FinTM2) := M.K ⊕ EStk
private abbrev EΛ (M : FinTM2) := M.Λ ⊕ ELab
private abbrev Eσ (M : FinTM2) := M.σ × Option Bool × Bool
private abbrev EΓ (M : FinTM2) : EK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool

private local instance (M : FinTM2) : Flag (Eσ M) where
  tag b := (M.initialState, if b then some true else none, false)
  untag s := s.2.1.isSome
  untag_tag b := by cases b <;> rfl

private structure EHost where
  inp : List Bool := []
  out : List Bool := []
  zBuf : List Bool := []
  zStk : List Bool := []
  nStk : List Bool := []
  cStk : List Bool := []
  prefStk : List Bool := []
  prefBuf : List Bool := []
  extStk : List Bool := []
  extBuf : List Bool := []

private def EHost.get (h : EHost) : EStk → List Bool
  | .inp => h.inp
  | .out => h.out
  | .zBuf => h.zBuf
  | .zStk => h.zStk
  | .nStk => h.nStk
  | .cStk => h.cStk
  | .prefStk => h.prefStk
  | .prefBuf => h.prefBuf
  | .extStk => h.extStk
  | .extBuf => h.extBuf

private def EHost.set (h : EHost) : EStk → List Bool → EHost
  | .inp, l => { h with inp := l }
  | .out, l => { h with out := l }
  | .zBuf, l => { h with zBuf := l }
  | .zStk, l => { h with zStk := l }
  | .nStk, l => { h with nStk := l }
  | .cStk, l => { h with cStk := l }
  | .prefStk, l => { h with prefStk := l }
  | .prefBuf, l => { h with prefBuf := l }
  | .extStk, l => { h with extStk := l }
  | .extBuf, l => { h with extBuf := l }

private def EHost.maxWork (h : EHost) : ℕ :=
  max h.inp.length <| max h.zBuf.length <| max h.zStk.length <| max h.nStk.length <|
    max h.cStk.length <| max h.prefStk.length <| max h.prefBuf.length <|
    max h.extStk.length h.extBuf.length

private def eStk (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : EHost) : ∀ k : EK M, List (EΓ M k)
  | .inl k => S k
  | .inr k => h.get k

private theorem update_eStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : EHost) (k : M.K)
    (l : List (M.Γ k)) :
    Function.update (eStk M S h) (.inl k) l = eStk M (Function.update S k l) h := by
  funext j; cases j with
  | inl j =>
      by_cases hjk : j = k
      · subst hjk; simp [eStk]
      · simp [eStk, hjk]
  | inr j => simp [eStk]

private theorem update_eStk_inr (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : EHost) (k : EStk)
    (l : List Bool) :
    Function.update (eStk M S h) (.inr k) l = eStk M S (h.set k l) := by
  funext j; cases j with
  | inl j => simp [eStk]
  | inr j => cases k <;> cases j <;> simp [eStk, EHost.get, EHost.set]

private noncomputable def eWorkStks (M : FinTM2) : List (EK M) :=
  (Finset.univ : Finset M.K).toList.map Sum.inl ++
    [.inr .inp, .inr .zBuf, .inr .zStk, .inr .nStk, .inr .cStk,
     .inr .prefStk, .inr .prefBuf, .inr .extStk, .inr .extBuf]

private theorem eWorkStks_nodup (M : FinTM2) : (eWorkStks M).Nodup := by
  unfold eWorkStks
  rw [List.nodup_append]
  refine ⟨(Finset.nodup_toList _).map Sum.inl_injective, by simp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hxy

private theorem mem_eWorkStks_iff (M : FinTM2) (k : EK M) :
    k ∈ eWorkStks M ↔ k ≠ .inr .out := by
  cases k with
  | inl j =>
      simp [eWorkStks]
  | inr j =>
      cases j <;> simp [eWorkStks]

private def liftE (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (EΓ M) (EΛ M) (Eσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftE M q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftE M q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftE M q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftE M q₁) (liftE M q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .load f q => .load (fun s => (f s.1, s.2)) (liftE M q)
  | .halt => .goto (fun _ => .inr .cmpY)

private noncomputable def extProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    EΛ M → TM2.Stmt (EΓ M) (EΛ M) (Eσ M)
  | .inl l => liftE M (M.m l)
  | .inr .readZ =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .zBuf) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readZ)
        (.goto fun _ => .inr .revZ)
  | .inr .revZ =>
      .pop (.inr .zBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .zStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .revZ))
        (.goto fun _ => .inr .readExt)
  | .inr .readExt =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .extStk) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readExt)
        (.goto fun _ => .inr .undelN)
  | .inr .undelN =>
      .pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.branch (fun s => s.2.1 == some true)
          (.goto fun _ => .inr .undelNBit)
          (.goto fun _ => .inr .undelC))
        (.goto fun _ => .inr (.clean false))
  | .inr .undelNBit =>
      .pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .nStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .undelN))
        (.goto fun _ => .inr (.clean false))
  | .inr .undelC =>
      .pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.branch (fun s => s.2.1 == some true)
          (.goto fun _ => .inr .undelCBit)
          (.goto fun _ => .inr .undelP))
        (.goto fun _ => .inr (.clean false))
  | .inr .undelCBit =>
      .pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .cStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .undelC))
        (.goto fun _ => .inr (.clean false))
  | .inr .undelP =>
      .pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.branch (fun s => s.2.1 == some true)
          (.goto fun _ => .inr .undelPBit)
          (.goto fun _ => .inr .checkPref))
        (.goto fun _ => .inr (.clean false))
  | .inr .undelPBit =>
      .pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .prefStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .undelP))
        (.goto fun _ => .inr (.clean false))
  | .inr .checkPref =>
      .pop (.inr .prefStk) (fun s o => (s.1, o, o.getD false)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .cStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.push (.inr .prefBuf) (fun s => s.2.2) (.goto fun _ => .inr .checkPref))
          (.goto fun _ => .inr (.clean false)))
        (.goto fun _ => .inr .restPref)
  | .inr .restPref =>
      .pop (.inr .prefBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .prefStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restPref))
        (.goto fun _ => .inr .checkExt)
  | .inr .checkExt =>
      .pop (.inr .extStk) (fun s o => (s.1, o, o.getD false)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .cStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.push (.inr .extBuf) (fun s => s.2.2) (.goto fun _ => .inr .checkExt))
          (.goto fun _ => .inr (.clean false)))
        (.pop (.inr .cStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr (.clean false))
          (.goto fun _ => .inr .restExt))
  | .inr .restExt =>
      .pop (.inr .extBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .extStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restExt))
        (.goto fun _ => .inr .emitExt)
  | .inr .emitExt =>
      .pop (.inr .extStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitExt))
        (.goto fun _ => .inr .emitPref)
  | .inr .emitPref =>
      .pop (.inr .prefStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitPref))
        (.goto fun _ => .inr .emitNInit)
  | .inr .emitNInit =>
      .push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitN)
  | .inr .emitN =>
      .pop (.inr .nStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitN))
        (.load (fun s => (s.1, none, false)) (.goto fun _ => .inl M.main))
  | .inr .cmpY =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map eOut, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.load (fun s => (s.1, s.2.1, s.2.1.getD false)) <|
          .pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
            (.branch (fun s => s.2.1.getD false == s.2.2)
              (.goto fun _ => .inr .cmpY)
              (.goto fun _ => .inr (.clean false)))
            (.goto fun _ => .inr (.clean false)))
        (.pop (.inr .zStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr (.clean false))
          (.goto fun _ => .inr (.clean true)))
  | .inr (.clean res) =>
      cleanS (eWorkStks M) (.inr (.clean res)) (.inr (.done res))
  | .inr (.done res) =>
      .push (.inr .out) (fun _ => res) (.load (fun s => (s.1, none, false)) .halt)

private noncomputable def extTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    FinTM2 where
  K := EK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := EΓ M
  Λ := EΛ M
  main := .inr .readZ
  σ := Eσ M
  initialState := (M.initialState, none, false)
  m := extProg M eIn eOut

private abbrev ERun (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :=
  Run (extProg M eIn eOut)

private abbrev ERunLe (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :=
  RunLe (extProg M eIn eOut)

private theorem eClean_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (res : Bool) (m : ℕ) (v : Eσ M) (S : ∀ k, List (M.Γ k)) (h : EHost)
    (hout : h.out = []) (hS : ∀ k, (S k).length ≤ m) (hh : h.maxWork ≤ m) :
    ERunLe M eIn eOut (m + 2)
      ⟨some (.inr (.clean res)), v, eStk M S h⟩
      ⟨none, (M.initialState, none, false), eStk M (fun _ => []) { out := [res] }⟩ := by
  have hcl := clean_run (M := extProg M eIn eOut) (ks := eWorkStks M)
    (self := .inr (.clean res)) (next := .inr (.done res)) rfl (eWorkStks_nodup M) m v
    (eStk M S h) (by
      intro k hk
      cases k with
      | inl j => exact hS j
      | inr j =>
          cases j <;> simp [eWorkStks] at hk
          all_goals
            simp only [eStk, EHost.get, EHost.maxWork] at hh ⊢
            omega)
  have hcl' : ERunLe M eIn eOut (m + 1)
      ⟨some (.inr (.clean res)), v, eStk M S h⟩
      ⟨some (.inr (.done res)), (M.initialState, none, false), eStk M (fun _ => []) {}⟩ := by
    convert hcl using 2
    · rfl
    · funext k
      split_ifs with hk
      · cases k with
        | inl j => simp [eStk]
        | inr j =>
            rw [mem_eWorkStks_iff] at hk
            cases j <;> simp_all [eStk, EHost.get]
      · rw [mem_eWorkStks_iff, not_not] at hk
        subst hk
        simp [eStk, EHost.get, hout]
  have hdone : ERun M eIn eOut 1
      ⟨some (.inr (.done res)), (M.initialState, none, false), eStk M (fun _ => []) {}⟩
      ⟨none, (M.initialState, none, false), eStk M (fun _ => []) { out := [res] }⟩ := by
    refine Run.single ?_
    simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  exact hcl'.trans (hdone.le le_rfl)

private theorem eReadZ_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (z rest : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (z.length + 1)
      ⟨some (.inr .readZ), (v, o),
        eStk M (fun _ => []) { h with inp := Converter.encFst z ++ false :: rest }⟩
      ⟨some (.inr .revZ), (v, some false, o.2),
        eStk M (fun _ => []) { h with inp := rest, zBuf := z.reverse ++ h.zBuf }⟩ := by
  induction z generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, Converter.encFst, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .readZ), (v, o),
            eStk M (fun _ => []) { h with inp := Converter.encFst (b :: t) ++ false :: rest }⟩ =
          some ⟨some (.inr .readZ), (v, some b, o.2),
            eStk M (fun _ => [])
              { h with inp := Converter.encFst t ++ false :: rest, zBuf := b :: h.zBuf }⟩ := by
        simp [TM2.step, extProg, Converter.encFst, TM2.stepAux, eStk, update_eStk_inr,
          EHost.get, EHost.set]
      have hih := ih { h with zBuf := b :: h.zBuf } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem eRevZ_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (zb : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (zb.length + 1)
      ⟨some (.inr .revZ), (v, o), eStk M (fun _ => []) { h with zBuf := zb }⟩
      ⟨some (.inr .readExt), (v, none, o.2),
        eStk M (fun _ => []) { h with zBuf := [], zStk := zb.reverse ++ h.zStk }⟩ := by
  induction zb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .revZ), (v, o), eStk M (fun _ => []) { h with zBuf := b :: t }⟩ =
          some ⟨some (.inr .revZ), (v, some b, o.2),
            eStk M (fun _ => []) { h with zBuf := t, zStk := b :: h.zStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have hih := ih { h with zStk := b :: h.zStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem eReadExt_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ext : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (ext.length + 1)
      ⟨some (.inr .readExt), (v, o), eStk M (fun _ => []) { h with inp := Converter.encSnd ext }⟩
      ⟨some (.inr .undelN), (v, none, o.2),
        eStk M (fun _ => []) { h with inp := [], extStk := ext.reverse ++ h.extStk }⟩ := by
  induction ext generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, Converter.encSnd, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .readExt), (v, o),
            eStk M (fun _ => []) { h with inp := Converter.encSnd (b :: t) }⟩ =
          some ⟨some (.inr .readExt), (v, some b, o.2),
            eStk M (fun _ => [])
              { h with inp := Converter.encSnd t, extStk := b :: h.extStk }⟩ := by
        simp [TM2.step, extProg, Converter.encSnd, TM2.stepAux, eStk, update_eStk_inr,
          EHost.get, EHost.set]
      have hih := ih { h with extStk := b :: h.extStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem eUndelN_some (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (a rest : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (2 * a.length + 1)
      ⟨some (.inr .undelN), (v, o), eStk M (fun _ => []) { h with zStk := delimit a ++ rest }⟩
      ⟨some (.inr .undelC), (v, some false, o.2),
        eStk M (fun _ => []) { h with zStk := rest, nStk := a.reverse ++ h.nStk }⟩ := by
  induction a generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, delimit, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelN), (v, o),
            eStk M (fun _ => []) { h with zStk := true :: b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelNBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: (delimit t ++ rest) }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelNBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelN), (v, some b, o.2),
            eStk M (fun _ => []) { h with zStk := delimit t ++ rest, nStk := b :: h.nStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have hih := ih { h with nStk := b :: h.nStk } (some b, o.2)
      simpa [delimit, List.length_cons, List.reverse_cons, List.append_assoc, Nat.mul_succ,
        Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hih)

private theorem eUndelN_none (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (l : List Bool) (hl : undelimit l = none) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ∃ s ≤ l.length + 1, ∃ o' n', n'.length ≤ h.nStk.length + l.length ∧
      ERun M eIn eOut s
        ⟨some (.inr .undelN), (v, o), eStk M (fun _ => []) { h with zStk := l }⟩
        ⟨some (.inr (.clean false)), (v, o'),
          eStk M (fun _ => []) { h with zStk := [], nStk := n' }⟩ := by
  match l with
  | [] =>
      refine ⟨1, by simp, (none, o.2), h.nStk, by simp, Run.single ?_⟩
      simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | false :: _ => simp [undelimit] at hl
  | [true] =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelN), (v, o), eStk M (fun _ => []) { h with zStk := [true] }⟩ =
          some ⟨some (.inr .undelNBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelNBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ =
          some ⟨some (.inr (.clean false)), (v, none, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      refine ⟨2, by simp, (none, o.2), h.nStk, by simp,
        Run.head h1 (Run.single (Option.some.inj (by simpa [TM2.step] using h2)))⟩
  | true :: b :: rest =>
      simp only [undelimit, Option.map_eq_none_iff] at hl
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelN), (v, o), eStk M (fun _ => []) { h with zStk := true :: b :: rest }⟩ =
          some ⟨some (.inr .undelNBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: rest }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelNBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: rest }⟩ =
          some ⟨some (.inr .undelN), (v, some b, o.2),
            eStk M (fun _ => []) { h with zStk := rest, nStk := b :: h.nStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      obtain ⟨s, hs, o', n', hn', hrec⟩ := eUndelN_none M eIn eOut rest hl
        { h with nStk := b :: h.nStk } v (some b, o.2)
      refine ⟨s + 2, by simp only [List.length_cons]; omega, o', n',
        by simp only [List.length_cons] at hn' ⊢; omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hrec)
termination_by l.length

private theorem eUndelC_some (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (a rest : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (2 * a.length + 1)
      ⟨some (.inr .undelC), (v, o), eStk M (fun _ => []) { h with zStk := delimit a ++ rest }⟩
      ⟨some (.inr .undelP), (v, some false, o.2),
        eStk M (fun _ => []) { h with zStk := rest, cStk := a.reverse ++ h.cStk }⟩ := by
  induction a generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, delimit, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelC), (v, o),
            eStk M (fun _ => []) { h with zStk := true :: b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelCBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: (delimit t ++ rest) }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelCBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelC), (v, some b, o.2),
            eStk M (fun _ => []) { h with zStk := delimit t ++ rest, cStk := b :: h.cStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have hih := ih { h with cStk := b :: h.cStk } (some b, o.2)
      simpa [delimit, List.length_cons, List.reverse_cons, List.append_assoc, Nat.mul_succ,
        Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hih)

private theorem eUndelC_none (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (l : List Bool) (hl : undelimit l = none) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ∃ s ≤ l.length + 1, ∃ o' c', c'.length ≤ h.cStk.length + l.length ∧
      ERun M eIn eOut s
        ⟨some (.inr .undelC), (v, o), eStk M (fun _ => []) { h with zStk := l }⟩
        ⟨some (.inr (.clean false)), (v, o'),
          eStk M (fun _ => []) { h with zStk := [], cStk := c' }⟩ := by
  match l with
  | [] =>
      refine ⟨1, by simp, (none, o.2), h.cStk, by simp, Run.single ?_⟩
      simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | false :: _ => simp [undelimit] at hl
  | [true] =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelC), (v, o), eStk M (fun _ => []) { h with zStk := [true] }⟩ =
          some ⟨some (.inr .undelCBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelCBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ =
          some ⟨some (.inr (.clean false)), (v, none, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      refine ⟨2, by simp, (none, o.2), h.cStk, by simp,
        Run.head h1 (Run.single (Option.some.inj (by simpa [TM2.step] using h2)))⟩
  | true :: b :: rest =>
      simp only [undelimit, Option.map_eq_none_iff] at hl
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelC), (v, o), eStk M (fun _ => []) { h with zStk := true :: b :: rest }⟩ =
          some ⟨some (.inr .undelCBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: rest }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelCBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: rest }⟩ =
          some ⟨some (.inr .undelC), (v, some b, o.2),
            eStk M (fun _ => []) { h with zStk := rest, cStk := b :: h.cStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      obtain ⟨s, hs, o', c', hc', hrec⟩ := eUndelC_none M eIn eOut rest hl
        { h with cStk := b :: h.cStk } v (some b, o.2)
      refine ⟨s + 2, by simp only [List.length_cons]; omega, o', c',
        by simp only [List.length_cons] at hc' ⊢; omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hrec)
termination_by l.length

private theorem eUndelP_some (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (a rest : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (2 * a.length + 1)
      ⟨some (.inr .undelP), (v, o), eStk M (fun _ => []) { h with zStk := delimit a ++ rest }⟩
      ⟨some (.inr .checkPref), (v, some false, o.2),
        eStk M (fun _ => []) { h with zStk := rest, prefStk := a.reverse ++ h.prefStk }⟩ := by
  induction a generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, delimit, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelP), (v, o),
            eStk M (fun _ => []) { h with zStk := true :: b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelPBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: (delimit t ++ rest) }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelPBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelP), (v, some b, o.2),
            eStk M (fun _ => [])
              { h with zStk := delimit t ++ rest, prefStk := b :: h.prefStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have hih := ih { h with prefStk := b :: h.prefStk } (some b, o.2)
      simpa [delimit, List.length_cons, List.reverse_cons, List.append_assoc, Nat.mul_succ,
        Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hih)

private theorem eUndelP_none (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (l : List Bool) (hl : undelimit l = none) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ∃ s ≤ l.length + 1, ∃ o' p', p'.length ≤ h.prefStk.length + l.length ∧
      ERun M eIn eOut s
        ⟨some (.inr .undelP), (v, o), eStk M (fun _ => []) { h with zStk := l }⟩
        ⟨some (.inr (.clean false)), (v, o'),
          eStk M (fun _ => []) { h with zStk := [], prefStk := p' }⟩ := by
  match l with
  | [] =>
      refine ⟨1, by simp, (none, o.2), h.prefStk, by simp, Run.single ?_⟩
      simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | false :: _ => simp [undelimit] at hl
  | [true] =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelP), (v, o), eStk M (fun _ => []) { h with zStk := [true] }⟩ =
          some ⟨some (.inr .undelPBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelPBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ =
          some ⟨some (.inr (.clean false)), (v, none, o.2),
            eStk M (fun _ => []) { h with zStk := [] }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      refine ⟨2, by simp, (none, o.2), h.prefStk, by simp,
        Run.head h1 (Run.single (Option.some.inj (by simpa [TM2.step] using h2)))⟩
  | true :: b :: rest =>
      simp only [undelimit, Option.map_eq_none_iff] at hl
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelP), (v, o), eStk M (fun _ => []) { h with zStk := true :: b :: rest }⟩ =
          some ⟨some (.inr .undelPBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: rest }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have h2 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .undelPBit), (v, some true, o.2),
            eStk M (fun _ => []) { h with zStk := b :: rest }⟩ =
          some ⟨some (.inr .undelP), (v, some b, o.2),
            eStk M (fun _ => []) { h with zStk := rest, prefStk := b :: h.prefStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      obtain ⟨s, hs, o', p', hp', hrec⟩ := eUndelP_none M eIn eOut rest hl
        { h with prefStk := b :: h.prefStk } v (some b, o.2)
      refine ⟨s + 2, by simp only [List.length_cons]; omega, o', p',
        by simp only [List.length_cons] at hp' ⊢; omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hrec)
termination_by l.length

private theorem undelimit_eq_some_iff (l a t : List Bool) :
    undelimit l = some (a, t) → l = delimit a ++ t := by
  induction a generalizing l with
  | nil =>
      intro h
      cases l with
      | nil => simp [undelimit] at h
      | cons b rest =>
          cases b with
          | false =>
              simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩; rfl
          | true =>
              cases rest with
              | nil => simp [undelimit] at h
              | cons b2 rest2 => simp [undelimit] at h
  | cons b a ih =>
      intro h
      cases l with
      | nil => simp [undelimit] at h
      | cons b1 rest =>
          cases b1 with
          | false => simp [undelimit] at h
          | true =>
              cases rest with
              | nil => simp [undelimit] at h
              | cons b2 rest2 =>
                  simp only [undelimit, Option.map_eq_some_iff] at h
                  rcases h with ⟨⟨a', t'⟩, hrec, hpair⟩
                  injection hpair with ha ht
                  injection ha with hb ha'
                  subst hb; subst ha'; subst ht
                  rw [ih rest2 hrec]; rfl

private theorem eCheckPref_le (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ps cs : List Bool) (hle : ps.length ≤ cs.length) (h : EHost) (v : M.σ)
    (o : Option Bool × Bool) :
    ∃ o', ERun M eIn eOut (ps.length + 1)
      ⟨some (.inr .checkPref), (v, o), eStk M (fun _ => []) { h with prefStk := ps, cStk := cs }⟩
      ⟨some (.inr .restPref), (v, o'),
        eStk M (fun _ => [])
          { h with
            prefStk := [], prefBuf := ps.reverse ++ h.prefBuf, cStk := cs.drop ps.length }⟩ := by
  induction ps generalizing cs h o with
  | nil =>
      refine ⟨(none, false), Run.single ?_⟩
      simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      cases cs with
      | nil => simp at hle
      | cons c ct =>
          have h1 : TM2.step (extProg M eIn eOut)
              ⟨some (.inr .checkPref), (v, o),
                eStk M (fun _ => []) { h with prefStk := b :: t, cStk := c :: ct }⟩ =
              some ⟨some (.inr .checkPref), (v, some c, b),
                eStk M (fun _ => [])
                  { h with prefStk := t, prefBuf := b :: h.prefBuf, cStk := ct }⟩ := by
            simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
          obtain ⟨o', hih⟩ := ih ct (by simp at hle; omega) { h with prefBuf := b :: h.prefBuf }
            (some c, b)
          refine ⟨o', ?_⟩
          simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
            Nat.add_comm 1] using Run.head h1 hih

private theorem eCheckPref_gt (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ps cs : List Bool) (hgt : cs.length < ps.length) (h : EHost) (v : M.σ)
    (o : Option Bool × Bool) :
    ∃ o' ps' pb', ps'.length ≤ ps.length ∧ pb'.length ≤ h.prefBuf.length + cs.length ∧
      ERun M eIn eOut (cs.length + 1)
        ⟨some (.inr .checkPref), (v, o), eStk M (fun _ => []) { h with prefStk := ps, cStk := cs }⟩
        ⟨some (.inr (.clean false)), (v, o'),
          eStk M (fun _ => []) { h with prefStk := ps', prefBuf := pb', cStk := [] }⟩ := by
  induction cs generalizing ps h o with
  | nil =>
      cases ps with
      | nil => simp at hgt
      | cons b t =>
          refine ⟨(none, b), t, h.prefBuf, by simp, by simp, Run.single ?_⟩
          simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons c ct ih =>
      cases ps with
      | nil => simp at hgt
      | cons b t =>
          have h1 : TM2.step (extProg M eIn eOut)
              ⟨some (.inr .checkPref), (v, o),
                eStk M (fun _ => []) { h with prefStk := b :: t, cStk := c :: ct }⟩ =
              some ⟨some (.inr .checkPref), (v, some c, b),
                eStk M (fun _ => [])
                  { h with prefStk := t, prefBuf := b :: h.prefBuf, cStk := ct }⟩ := by
            simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
          obtain ⟨o', ps', pb', hps', hpb', hih⟩ := ih t (by simp at hgt; omega)
            { h with prefBuf := b :: h.prefBuf } (some c, b)
          refine ⟨o', ps', pb', by simp only [List.length_cons]; omega,
            by simp only [List.length_cons] at hpb' ⊢; omega, ?_⟩
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem eRestPref_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (pb : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (pb.length + 1)
      ⟨some (.inr .restPref), (v, o), eStk M (fun _ => []) { h with prefBuf := pb }⟩
      ⟨some (.inr .checkExt), (v, none, o.2),
        eStk M (fun _ => []) { h with prefBuf := [], prefStk := pb.reverse ++ h.prefStk }⟩ := by
  induction pb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .restPref), (v, o), eStk M (fun _ => []) { h with prefBuf := b :: t }⟩ =
          some ⟨some (.inr .restPref), (v, some b, o.2),
            eStk M (fun _ => []) { h with prefBuf := t, prefStk := b :: h.prefStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have hih := ih { h with prefStk := b :: h.prefStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem eCheckExt_eq (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (es cs : List Bool) (heq : es.length = cs.length) (h : EHost) (v : M.σ)
    (o : Option Bool × Bool) :
    ∃ o', ERun M eIn eOut (es.length + 1)
      ⟨some (.inr .checkExt), (v, o), eStk M (fun _ => []) { h with extStk := es, cStk := cs }⟩
      ⟨some (.inr .restExt), (v, o'),
        eStk M (fun _ => [])
          { h with extStk := [], extBuf := es.reverse ++ h.extBuf, cStk := [] }⟩ := by
  induction es generalizing cs h o with
  | nil =>
      cases cs with
      | nil =>
          refine ⟨(none, false), Run.single ?_⟩
          simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      | cons _ _ => simp at heq
  | cons b t ih =>
      cases cs with
      | nil => simp at heq
      | cons c ct =>
          have h1 : TM2.step (extProg M eIn eOut)
              ⟨some (.inr .checkExt), (v, o),
                eStk M (fun _ => []) { h with extStk := b :: t, cStk := c :: ct }⟩ =
              some ⟨some (.inr .checkExt), (v, some c, b),
                eStk M (fun _ => [])
                  { h with extStk := t, extBuf := b :: h.extBuf, cStk := ct }⟩ := by
            simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
          obtain ⟨o', hih⟩ := ih ct (by simp at heq; omega) { h with extBuf := b :: h.extBuf }
            (some c, b)
          refine ⟨o', ?_⟩
          simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
            Nat.add_comm 1] using Run.head h1 hih

private theorem eCheckExt_ne (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (es cs : List Bool) (hne : es.length ≠ cs.length) (h : EHost) (v : M.σ)
    (o : Option Bool × Bool) :
    ∃ s ≤ min es.length cs.length + 1, ∃ o' es' eb' cs',
      es'.length ≤ es.length ∧ eb'.length ≤ h.extBuf.length + cs.length ∧ cs'.length ≤ cs.length ∧
      ERun M eIn eOut s
        ⟨some (.inr .checkExt), (v, o), eStk M (fun _ => []) { h with extStk := es, cStk := cs }⟩
        ⟨some (.inr (.clean false)), (v, o'),
          eStk M (fun _ => []) { h with extStk := es', extBuf := eb', cStk := cs' }⟩ := by
  induction es generalizing cs h o with
  | nil =>
      cases cs with
      | nil => exact absurd rfl hne
      | cons c ct =>
          refine ⟨1, by simp, (some c, false), [], h.extBuf, ct, by simp, by simp, by simp,
            Run.single ?_⟩
          simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      cases cs with
      | nil =>
          refine ⟨1, by simp, (none, b), t, h.extBuf, [], by simp, by simp, by simp, Run.single ?_⟩
          simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      | cons c ct =>
          have h1 : TM2.step (extProg M eIn eOut)
              ⟨some (.inr .checkExt), (v, o),
                eStk M (fun _ => []) { h with extStk := b :: t, cStk := c :: ct }⟩ =
              some ⟨some (.inr .checkExt), (v, some c, b),
                eStk M (fun _ => [])
                  { h with extStk := t, extBuf := b :: h.extBuf, cStk := ct }⟩ := by
            simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
          obtain ⟨s, hs, o', es', eb', cs', hes', heb', hcs', hih⟩ := ih ct
            (by simp at hne; omega) { h with extBuf := b :: h.extBuf } (some c, b)
          refine ⟨s + 1, by simp only [List.length_cons]; omega, o', es', eb', cs',
            by simp only [List.length_cons]; omega,
            by simp only [List.length_cons] at heb' ⊢; omega,
            by simp only [List.length_cons]; omega, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem eRestExt_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (eb : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (eb.length + 1)
      ⟨some (.inr .restExt), (v, o), eStk M (fun _ => []) { h with extBuf := eb }⟩
      ⟨some (.inr .emitExt), (v, none, o.2),
        eStk M (fun _ => []) { h with extBuf := [], extStk := eb.reverse ++ h.extStk }⟩ := by
  induction eb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .restExt), (v, o), eStk M (fun _ => []) { h with extBuf := b :: t }⟩ =
          some ⟨some (.inr .restExt), (v, some b, o.2),
            eStk M (fun _ => []) { h with extBuf := t, extStk := b :: h.extStk }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inr, EHost.get, EHost.set]
      have hih := ih { h with extStk := b :: h.extStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem eEmitExt_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (es : List Bool) (acc : List (M.Γ M.k₀)) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (es.length + 1)
      ⟨some (.inr .emitExt), (v, o),
        eStk M (Function.update (fun _ => []) M.k₀ acc) { h with extStk := es }⟩
      ⟨some (.inr .emitPref), (v, none, o.2),
        eStk M (Function.update (fun _ => []) M.k₀ ((Converter.encSnd es.reverse).map eIn ++ acc))
          { h with extStk := [] }⟩ := by
  induction es generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [extProg, Converter.encSnd, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr,
        EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .emitExt), (v, o),
            eStk M (Function.update (fun _ => []) M.k₀ acc) { h with extStk := b :: t }⟩ =
          some ⟨some (.inr .emitExt), (v, some b, o.2),
            eStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn b :: eIn false :: acc))
              { h with extStk := t }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr,
          EHost.get, EHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: eIn false :: acc) (some b, o.2)
      have henc : (Converter.encSnd t.reverse).map eIn ++ (eIn true :: eIn b :: eIn false :: acc) =
          (Converter.encSnd (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encSnd, List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem eEmitPref_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ps : List Bool) (acc : List (M.Γ M.k₀)) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (ps.length + 1)
      ⟨some (.inr .emitPref), (v, o),
        eStk M (Function.update (fun _ => []) M.k₀ acc) { h with prefStk := ps }⟩
      ⟨some (.inr .emitNInit), (v, none, o.2),
        eStk M (Function.update (fun _ => []) M.k₀ ((Converter.encSnd ps.reverse).map eIn ++ acc))
          { h with prefStk := [] }⟩ := by
  induction ps generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [extProg, Converter.encSnd, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr,
        EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .emitPref), (v, o),
            eStk M (Function.update (fun _ => []) M.k₀ acc) { h with prefStk := b :: t }⟩ =
          some ⟨some (.inr .emitPref), (v, some b, o.2),
            eStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn b :: eIn false :: acc))
              { h with prefStk := t }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr,
          EHost.get, EHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: eIn false :: acc) (some b, o.2)
      have henc : (Converter.encSnd t.reverse).map eIn ++ (eIn true :: eIn b :: eIn false :: acc) =
          (Converter.encSnd (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encSnd, List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem eEmitN_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ns : List Bool) (acc : List (M.Γ M.k₀)) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ERun M eIn eOut (ns.length + 1)
      ⟨some (.inr .emitN), (v, o),
        eStk M (Function.update (fun _ => []) M.k₀ acc) { h with nStk := ns }⟩
      ⟨some (.inl M.main), (v, none, false),
        eStk M (Function.update (fun _ => []) M.k₀
          ((ns.reverse.flatMap fun b => [true, b]).map eIn ++ acc))
          { h with nStk := [] }⟩ := by
  induction ns generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr, EHost.get, EHost.set]
  | cons b t ih =>
      have h1 : TM2.step (extProg M eIn eOut)
          ⟨some (.inr .emitN), (v, o),
            eStk M (Function.update (fun _ => []) M.k₀ acc) { h with nStk := b :: t }⟩ =
          some ⟨some (.inr .emitN), (v, some b, o.2),
            eStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn b :: acc))
              { h with nStk := t }⟩ := by
        simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr,
          EHost.get, EHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: acc) (some b, o.2)
      have henc : (t.reverse.flatMap fun x => [true, x]).map eIn ++ (eIn true :: eIn b :: acc) =
          ((b :: t).reverse.flatMap fun x => [true, x]).map eIn ++ acc := by
        simp [List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private def labE (M : FinTM2) : Option M.Λ → Option (EΛ M)
  | some l => some (.inl l)
  | none => some (.inr .cmpY)

private def embE (M : FinTM2) (h : EHost) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (EΓ M) (EΛ M) (Eσ M) :=
  ⟨labE M c.l, (c.var, none, false), eStk M c.stk h⟩

private theorem stepAux_liftE (M : FinTM2) (h : EHost)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftE M q) (v, none, false) (eStk M S h) =
      embE M h (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftE, TM2.stepAux, update_eStk_inl]; exact ih v _
  | peek k f q ih =>
      simp only [liftE, TM2.stepAux, eStk]; exact ih _ S
  | pop k f q ih =>
      simp only [liftE, TM2.stepAux, eStk, update_eStk_inl]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
      simp only [liftE, TM2.stepAux]
      cases p v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [liftE, TM2.stepAux, embE, labE]
  | load f q ih => simp only [liftE, TM2.stepAux]; exact ih _ S
  | halt => simp [liftE, TM2.stepAux, embE, labE]

private theorem run_embE (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (h : EHost) {n : ℕ} {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (hrun : (flip bind (TM2.step M.m))^[n] (some c) = some c') :
    ERun M eIn eOut n (embE M h c) (embE M h c') := by
  refine TM2Composition.iter_sim (embE M h) (fun a b hab => ?_) n c c' hrun
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hab
  · simp only [TM2.step] at hab
    rw [← Option.some.inj hab]
    simp [TM2.step, embE, labE, extProg, stepAux_liftE]

private theorem eCmpY_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ ≃ Bool)
    (a y : List Bool) (h : EHost) (v : M.σ) (o : Option Bool × Bool) :
    ∃ s ≤ a.length + 1, ∃ (o' : Option Bool × Bool) (a' y' : List Bool),
      a'.length ≤ a.length ∧ y'.length ≤ y.length ∧
      ERun M eIn eOut s
        ⟨some (.inr .cmpY), (v, o),
          eStk M (Function.update (fun _ => []) M.k₁ (a.map eOut.symm)) { h with zStk := y }⟩
        ⟨some (.inr (.clean (decide (a = y)))), (v, o'),
          eStk M (Function.update (fun _ => []) M.k₁ (a'.map eOut.symm))
            { h with zStk := y' }⟩ := by
  induction a generalizing y o with
  | nil =>
      cases y with
      | nil =>
          refine ⟨1, by simp, (none, o.2), [], [], by simp, by simp, Run.single ?_⟩
          simp [extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr, EHost.get, EHost.set]
      | cons b yt =>
          refine ⟨1, by simp, (some b, o.2), [], yt, by simp, by simp, Run.single ?_⟩
          simp [extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr, EHost.get, EHost.set]
  | cons b at' ih =>
      cases y with
      | nil =>
          refine ⟨1, by simp, (none, b), at', [], by simp, by simp, Run.single ?_⟩
          simp [extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr, EHost.get, EHost.set,
            Function.update_idem]
      | cons c yt =>
          by_cases hbc : b = c
          · subst hbc
            have h1 : TM2.step (extProg M eIn eOut)
                ⟨some (.inr .cmpY), (v, o),
                  eStk M (Function.update (fun _ => []) M.k₁ ((b :: at').map eOut.symm))
                    { h with zStk := b :: yt }⟩ =
                some ⟨some (.inr .cmpY), (v, some b, b),
                  eStk M (Function.update (fun _ => []) M.k₁ (at'.map eOut.symm))
                    { h with zStk := yt }⟩ := by
              simp [TM2.step, extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr,
                EHost.get, EHost.set, Function.update_idem]
            obtain ⟨s, hs, o', a', y', ha', hy', hih⟩ := ih yt (some b, b)
            have hdec : decide (b :: at' = b :: yt) = decide (at' = yt) := by simp
            rw [hdec]
            refine ⟨s + 1, by simp only [List.length_cons]; omega, o', a', y',
              by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_⟩
            simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih
          · have hneq : (c == b) = false := beq_false_of_ne (Ne.symm hbc)
            have hdec : decide (b :: at' = c :: yt) = false := by simp [hbc]
            rw [hdec]
            refine ⟨1, by simp, (some c, b), at', yt, by simp, by simp, Run.single ?_⟩
            simp [extProg, TM2.stepAux, eStk, update_eStk_inl, update_eStk_inr, EHost.get,
              EHost.set, Function.update_idem, hneq]

private theorem isPolyTime_extVerifier {evalf : List Bool → List Bool} (hEvalf : IsPolyTime evalf) :
    IsPolyTime (fun p : List Bool × List Bool => extVerifier evalf p.1 p.2) := by
  obtain ⟨hE⟩ := hEvalf
  let hRaw₀ := TM2Composition.compComputable
    (TM2Composition.compComputable EncodeBits.computable hE) DecodeBits.computable
  let hRaw : TM2ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) evalf :=
    hRaw₀
  let M := hRaw.tm
  let eIn := hRaw.inputAlphabet.symm
  let eOut := hRaw.outputAlphabet
  let pb := TM2Composition.pushBound M
  let Tcomp := hRaw.time.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 1)
  let timeP : Polynomial ℕ :=
    Polynomial.C 20 * Polynomial.X + Polynomial.C (2 * pb + 2) * Tcomp + Polynomial.C 30
  refine ⟨{
    tm := extTM M eIn eOut
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timeP
    outputsFun := fun ⟨z, ext⟩ => by
      let N := ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (z, ext)).length
      have hN : N = 6 * z.length + 1 + 3 * ext.length := by
        change (bitEncode (z, ext)).length = _
        rw [bitEncode_pair_list, List.length_append, List.length_cons, length_encFst, length_encSnd]
        omega
      have hinit : initList (extTM M eIn eOut)
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (z, ext)) =
          ⟨some (.inr .readZ), (M.initialState, none, false),
            eStk M (fun _ => [])
              { inp := Converter.encFst z ++ false :: Converter.encSnd ext }⟩ := by
        unfold initList extTM
        congr 1; funext j; cases j with
        | inl k => simp [eStk]
        | inr k =>
            cases k with
            | inp => exact bitEncode_pair_list z ext
            | _ => simp [eStk, EHost.get]
      have hhalt : ∀ r : Bool, haltList (extTM M eIn eOut) [r] =
          ⟨none, (M.initialState, none, false), eStk M (fun _ => []) { out := [r] }⟩ := by
        intro r; unfold haltList extTM
        congr 1; funext j; cases j with
        | inl k => simp [eStk]
        | inr k => cases k <;> simp [eStk, EHost.get]
      suffices hmain : ERunLe M eIn eOut (timeP.eval N)
          (initList (extTM M eIn eOut)
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (z, ext)))
          (haltList (extTM M eIn eOut) [extVerifier evalf z ext]) by
        exact {
          steps := Classical.choose hmain
          evals_in_steps := by
            have hrun := (Classical.choose_spec hmain).2
            change (flip bind (TM2.step (extProg M eIn eOut)))^[Classical.choose hmain]
              (some (initList (extTM M eIn eOut) _)) = Option.map (haltList (extTM M eIn eOut)) _
            erw [List.map_id, List.map_id, Option.map_some]
            exact hrun
          steps_le_m := (Classical.choose_spec hmain).1
        }
      rw [hinit, hhalt]
      have h1 := eReadZ_run M eIn eOut z (Converter.encSnd ext) {} M.initialState (none, false)
      have h2 := eRevZ_run M eIn eOut z.reverse { inp := Converter.encSnd ext } M.initialState
        (some false, false)
      have h3 := eReadExt_run M eIn eOut ext { zStk := z } M.initialState (none, false)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      have hpre := (h1.trans h2).trans h3
      have hpre_le : ERunLe M eIn eOut (2 * z.length + ext.length + 3)
          ⟨some (.inr .readZ), (M.initialState, none, false),
            eStk M (fun _ => [])
              { inp := Converter.encFst z ++ false :: Converter.encSnd ext }⟩
          ⟨some (.inr .undelN), (M.initialState, none, false),
            eStk M (fun _ => []) { zStk := z, extStk := ext.reverse }⟩ :=
        hpre.le (by omega)
      have hbase_bd : ∀ a : ℕ, a ≤ 20 * N + 30 → a ≤ timeP.eval N := by
        intro a ha
        simp only [timeP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
      cases hUN : undelimit z with
      | none =>
          simp only [extVerifier, hUN]
          obtain ⟨s, hs, o', n', hn', hrun⟩ := eUndelN_none M eIn eOut z hUN
            { extStk := ext.reverse } M.initialState (none, false)
          have hcl := eClean_run M eIn eOut false N (M.initialState, o') (fun _ => [])
            { nStk := n', extStk := ext.reverse } rfl (fun _ => by simp)
            (by simp only [EHost.maxWork, List.length_nil, List.length_reverse] at hn' ⊢; omega)
          exact ((hpre_le.trans (hrun.le hs)).trans hcl).mono (hbase_bd _ (by omega))
      | some p1 =>
          rcases p1 with ⟨nEnc, r1⟩
          have hz_eq := undelimit_eq_some_iff z nEnc r1 hUN
          have hz_len := undelimit_length_eq z nEnc r1 hUN
          have hNrun := eUndelN_some M eIn eOut nEnc r1 { extStk := ext.reverse } M.initialState
            (none, false)
          rw [← hz_eq] at hNrun
          simp only [List.append_nil] at hNrun
          have hpre1 := hpre_le.trans (hNrun.le le_rfl)
          cases hUC : undelimit r1 with
          | none =>
              simp only [extVerifier, hUN, hUC]
              obtain ⟨s, hs, o', c', hc', hrun⟩ := eUndelC_none M eIn eOut r1 hUC
                { nStk := nEnc.reverse, extStk := ext.reverse } M.initialState (some false, false)
              have hcl := eClean_run M eIn eOut false N (M.initialState, o') (fun _ => [])
                { nStk := nEnc.reverse, cStk := c', extStk := ext.reverse } rfl
                (fun _ => by simp)
                (by simp only [EHost.maxWork, List.length_nil, List.length_reverse] at hc' ⊢; omega)
              exact ((hpre1.trans (hrun.le hs)).trans hcl).mono (hbase_bd _ (by omega))
          | some p2 =>
              rcases p2 with ⟨c, r2⟩
              have hr1_eq := undelimit_eq_some_iff r1 c r2 hUC
              have hr1_len := undelimit_length_eq r1 c r2 hUC
              have hCrun := eUndelC_some M eIn eOut c r2
                { nStk := nEnc.reverse, extStk := ext.reverse } M.initialState (some false, false)
              rw [← hr1_eq] at hCrun
              simp only [List.append_nil] at hCrun
              have hpre2 := hpre1.trans (hCrun.le le_rfl)
              cases hUP : undelimit r2 with
              | none =>
                  simp only [extVerifier, hUN, hUC, hUP]
                  obtain ⟨s, hs, o', p', hp', hrun⟩ := eUndelP_none M eIn eOut r2 hUP
                    { nStk := nEnc.reverse, cStk := c.reverse, extStk := ext.reverse }
                    M.initialState (some false, false)
                  have hcl := eClean_run M eIn eOut false N (M.initialState, o') (fun _ => [])
                    { nStk := nEnc.reverse, cStk := c.reverse, prefStk := p',
                      extStk := ext.reverse } rfl (fun _ => by simp)
                    (by
                      simp only [EHost.maxWork, List.length_nil, List.length_reverse] at hp' ⊢
                      omega)
                  exact ((hpre2.trans (hrun.le hs)).trans hcl).mono (hbase_bd _ (by omega))
              | some p3 =>
                  rcases p3 with ⟨pref, y⟩
                  have hr2_eq := undelimit_eq_some_iff r2 pref y hUP
                  have hr2_len := undelimit_length_eq r2 pref y hUP
                  have hPrun := eUndelP_some M eIn eOut pref y
                    { nStk := nEnc.reverse, cStk := c.reverse, extStk := ext.reverse }
                    M.initialState (some false, false)
                  rw [← hr2_eq] at hPrun
                  simp only [List.append_nil] at hPrun
                  have hpre3 := hpre2.trans (hPrun.le le_rfl)
                  simp only [extVerifier, hUN, hUC, hUP]
                  by_cases hpc : pref.length ≤ c.length
                  · obtain ⟨o1, hCP⟩ := eCheckPref_le M eIn eOut pref.reverse c.reverse
                      (by simp [hpc])
                      { zStk := y, nStk := nEnc.reverse, extStk := ext.reverse } M.initialState
                      (some false, false)
                    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hCP
                    have hRP := eRestPref_run M eIn eOut pref
                      { zStk := y, nStk := nEnc.reverse, cStk := c.reverse.drop pref.length,
                        extStk := ext.reverse } M.initialState o1
                    simp only [List.append_nil] at hRP
                    have hpre4 := (hpre3.trans (hCP.le le_rfl)).trans (hRP.le le_rfl)
                    by_cases hlen : pref.length + ext.length = c.length
                    · have hec : ext.reverse.length = (c.reverse.drop pref.length).length := by
                        simp; omega
                      obtain ⟨o2, hCE⟩ := eCheckExt_eq M eIn eOut ext.reverse
                        (c.reverse.drop pref.length) hec
                        { zStk := y, nStk := nEnc.reverse, prefStk := pref.reverse } M.initialState
                        (none, o1.2)
                      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hCE
                      have hRE := eRestExt_run M eIn eOut ext
                        { zStk := y, nStk := nEnc.reverse, prefStk := pref.reverse } M.initialState
                        o2
                      simp only [List.append_nil] at hRE
                      have hEE := eEmitExt_run M eIn eOut ext.reverse []
                        { zStk := y, nStk := nEnc.reverse, prefStk := pref.reverse } M.initialState
                        (none, o2.2)
                      have hupd0 : Function.update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ [] =
                          fun _ => [] := by
                        funext j; by_cases hj : j = M.k₀ <;> simp [hj]
                      rw [hupd0] at hEE
                      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hEE
                      have hEP := eEmitPref_run M eIn eOut pref.reverse
                        ((Converter.encSnd ext).map eIn)
                        { zStk := y, nStk := nEnc.reverse } M.initialState (none, o2.2)
                      simp only [List.reverse_reverse, List.length_reverse] at hEP
                      have hENI : ERun M eIn eOut 1
                          ⟨some (.inr .emitNInit), (M.initialState, none, o2.2),
                            eStk M (Function.update (fun _ => []) M.k₀
                              ((Converter.encSnd pref).map eIn ++ (Converter.encSnd ext).map eIn))
                              { zStk := y, nStk := nEnc.reverse }⟩
                          ⟨some (.inr .emitN), (M.initialState, none, o2.2),
                            eStk M (Function.update (fun _ => []) M.k₀
                              (eIn false :: ((Converter.encSnd pref).map eIn ++
                                (Converter.encSnd ext).map eIn)))
                              { zStk := y, nStk := nEnc.reverse }⟩ := by
                        refine Run.single ?_
                        simp [extProg, TM2.stepAux, eStk, update_eStk_inl, Function.update_idem]
                      have hEN := eEmitN_run M eIn eOut nEnc.reverse
                        (eIn false :: ((Converter.encSnd pref).map eIn ++
                          (Converter.encSnd ext).map eIn))
                        { zStk := y } M.initialState (none, o2.2)
                      simp only [List.reverse_reverse, List.length_reverse] at hEN
                      let arg := delimit nEnc ++ Converter.encSnd (pref ++ ext)
                      have harg_eq : (nEnc.flatMap fun b => [true, b]).map eIn ++
                          (eIn false :: ((Converter.encSnd pref).map eIn ++
                            (Converter.encSnd ext).map eIn)) = arg.map eIn := by
                        dsimp only [arg]
                        rw [delimit_eq_flatMap]
                        simp [Converter.encSnd, List.flatMap_append, List.map_append]
                      rw [harg_eq] at hEN
                      have harg_len : arg.length ≤ 4 * N + 1 := by
                        dsimp only [arg]
                        rw [List.length_append, length_delimit, length_encSnd, List.length_append]
                        omega
                      have hpre5 := (((((hpre4.trans (hCE.le le_rfl)).trans (hRE.le le_rfl)).trans
                        (hEE.le le_rfl)).trans (hEP.le le_rfl)).trans (hENI.le le_rfl)).trans
                        (hEN.le le_rfl)
                      have hsub := hRaw.outputsFun arg
                      obtain ⟨⟨sSub, hsSub⟩, hsSub_le⟩ := hsub
                      have hsubRun := run_embE M eIn eOut { zStk := y } hsSub
                      have hsub_init : embE M { zStk := y } (initList M (arg.map eIn)) =
                          ⟨some (.inl M.main), (M.initialState, none, false),
                            eStk M (Function.update (fun _ => []) M.k₀ (arg.map eIn))
                              { zStk := y }⟩ := by
                        unfold embE initList
                        congr 1; funext j; cases j with
                        | inl k =>
                            by_cases hk : k = M.k₀
                            · subst hk; simp [eStk]
                            · simp [eStk, hk]
                        | inr k => rfl
                      have hsub_halt : embE M { zStk := y }
                          (haltList M ((evalf arg).map eOut.symm)) =
                          ⟨some (.inr .cmpY), (M.initialState, none, false),
                            eStk M (Function.update (fun _ => []) M.k₁ ((evalf arg).map eOut.symm))
                              { zStk := y }⟩ := by
                        unfold embE haltList
                        congr 1; funext j; cases j with
                        | inl k =>
                            by_cases hk : k = M.k₁
                            · subst hk; simp [eStk]
                            · simp [eStk, hk]
                        | inr k => rfl
                      have hsubRun' : ERun M eIn eOut sSub
                          ⟨some (.inl M.main), (M.initialState, none, false),
                            eStk M (Function.update (fun _ => []) M.k₀ (arg.map eIn))
                              { zStk := y }⟩
                          ⟨some (.inr .cmpY), (M.initialState, none, false),
                            eStk M (Function.update (fun _ => []) M.k₁ ((evalf arg).map eOut.symm))
                              { zStk := y }⟩ := by
                        rw [← hsub_init, ← hsub_halt]
                        exact hsubRun
                      have hout_len : (evalf arg).length ≤ arg.length + pb * sSub := by
                        have hl := TM2Composition.length_iter M M.k₁ sSub
                          (initList M (arg.map eIn)) (haltList M ((evalf arg).map eOut.symm)) hsSub
                        have hinit_le := TM2Composition.initList_stk_length_le M (arg.map eIn) M.k₁
                        rw [TM2Composition.haltList_stk_self, List.length_map] at hl
                        rw [List.length_map] at hinit_le
                        exact hl.trans (Nat.add_le_add_right hinit_le _)
                      have hsSub_N : sSub ≤ Tcomp.eval N := by
                        have hm := TM2Composition.eval_mono hRaw.time harg_len
                        dsimp only [Tcomp]
                        rw [Polynomial.eval_comp]
                        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                          Polynomial.eval_X]
                        exact hsSub_le.trans hm
                      obtain ⟨sCmp, hsCmp, o3, a', y', ha', hy', hCmp⟩ := eCmpY_run M eIn eOut
                        (evalf arg) y {} M.initialState (none, false)
                      have hcl := eClean_run M eIn eOut (decide (evalf arg = y))
                        (max N (arg.length + pb * sSub)) (M.initialState, o3)
                        (Function.update (fun _ => []) M.k₁ (a'.map eOut.symm)) { zStk := y' } rfl
                        (fun k => by
                          by_cases hk : k = M.k₁
                          · subst hk; simp only [Function.update_self, List.length_map]; omega
                          · simp [hk])
                        (by simp only [EHost.maxWork, List.length_nil]; omega)
                      have hdec_eq : decide (pref.length + ext.length = c.length ∧
                          evalf (delimit nEnc ++ Converter.encSnd (pref ++ ext)) = y) =
                          decide (evalf arg = y) := by simp [arg, hlen]
                      rw [hdec_eq]
                      have htot := ((hpre5.trans (hsubRun'.le hsSub_N)).trans
                        (hCmp.le hsCmp)).trans hcl
                      refine htot.mono ?_
                      have hpb_N : pb * sSub ≤ pb * Tcomp.eval N := Nat.mul_le_mul_left pb hsSub_N
                      have h2pb : (2 * pb + 2) * Tcomp.eval N =
                          2 * (pb * Tcomp.eval N) + 2 * Tcomp.eval N := by ring
                      simp only [timeP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                        Polynomial.eval_X, h2pb]
                      omega
                    · have hne : ext.reverse.length ≠ (c.reverse.drop pref.length).length := by
                        simp; omega
                      obtain ⟨s, hs, o2, es', eb', cs', hes', heb', hcs', hCE⟩ := eCheckExt_ne M eIn
                        eOut ext.reverse (c.reverse.drop pref.length) hne
                        { zStk := y, nStk := nEnc.reverse, prefStk := pref.reverse } M.initialState
                        (none, o1.2)
                      have hcl := eClean_run M eIn eOut false N (M.initialState, o2) (fun _ => [])
                        { zStk := y, nStk := nEnc.reverse, cStk := cs', prefStk := pref.reverse,
                          extStk := es', extBuf := eb' } rfl (fun _ => by simp)
                        (by
                          simp only [EHost.maxWork, List.length_nil, List.length_reverse,
                            List.length_drop] at hes' heb' hcs' ⊢
                          omega)
                      have hdec_f : decide (pref.length + ext.length = c.length ∧
                          evalf (delimit nEnc ++ Converter.encSnd (pref ++ ext)) = y) = false := by
                        simp [hlen]
                      rw [hdec_f]
                      exact ((hpre4.trans (hCE.le hs)).trans hcl).mono
                        (hbase_bd _ (by simp only [List.length_reverse] at hs ⊢; omega))
                  · have hgt : c.reverse.length < pref.reverse.length := by simp; omega
                    obtain ⟨o1, ps', pb', hps', hpb', hCP⟩ := eCheckPref_gt M eIn eOut pref.reverse
                      c.reverse hgt { zStk := y, nStk := nEnc.reverse, extStk := ext.reverse }
                      M.initialState (some false, false)
                    have hcl := eClean_run M eIn eOut false N (M.initialState, o1) (fun _ => [])
                      { zStk := y, nStk := nEnc.reverse, prefStk := ps', prefBuf := pb',
                        extStk := ext.reverse } rfl (fun _ => by simp)
                      (by
                        simp only [EHost.maxWork, List.length_nil,
                          List.length_reverse] at hps' hpb' ⊢
                        omega)
                    have hdec_f : decide (pref.length + ext.length = c.length ∧
                        evalf (delimit nEnc ++ Converter.encSnd (pref ++ ext)) = y) = false := by
                      have : ¬ (pref.length + ext.length = c.length) := by omega
                      simp [this]
                    rw [hdec_f]
                    exact ((hpre3.trans (hCP.le le_rfl)).trans hcl).mono
                      (hbase_bd _ (by simp only [List.length_reverse]; omega))
  }⟩

end ExtVerifierTM

private theorem extLang_mem_NP {evalf : List Bool → List Bool} (hEvalf : IsPolyTime evalf) :
    extLang evalf ∈ NP := by
  classical
  refine ⟨Polynomial.X, fun p => extVerifier evalf p.1 p.2, isPolyTime_extVerifier hEvalf,
    fun z => ?_⟩
  simp only [extLang, decide_eq_true_eq, Polynomial.eval_X]

/-! ### Polynomial-time `FinTM2` inverter for `owfInv` -/

section InverterTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive IStk
  | inp | out | nStk | nBuf | yStk | yBuf | cStk | cBuf | cntStk | prefStk | prefBuf
  deriving DecidableEq

private instance : Fintype IStk where
  elems := {.inp, .out, .nStk, .nBuf, .yStk, .yBuf, .cStk, .cBuf, .cntStk, .prefStk, .prefBuf}
  complete x := by cases x <;> simp

private inductive ILab
  | readN | readNBit | readY | readC | loop
  | emitY | restY | emitPInit | emitP | restP | emitCInit | emitC | restC
  | emitNInit | emitN | restN | readD | emitOut | clean | done
  deriving DecidableEq

private def iLabList : List ILab :=
  [.readN, .readNBit, .readY, .readC, .loop, .emitY, .restY, .emitPInit, .emitP, .restP,
   .emitCInit, .emitC, .restC, .emitNInit, .emitN, .restN, .readD, .emitOut, .clean, .done]

private instance : Fintype ILab :=
  Fintype.ofList iLabList fun l => by cases l <;> simp [iLabList]

private abbrev IK (M : FinTM2) := M.K ⊕ IStk
private abbrev IΛ (M : FinTM2) := M.Λ ⊕ ILab
private abbrev Iσ (M : FinTM2) := M.σ × Option Bool × Bool
private abbrev IΓ (M : FinTM2) : IK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool

private local instance (M : FinTM2) : Flag (Iσ M) where
  tag b := (M.initialState, if b then some true else none, false)
  untag s := s.2.1.isSome
  untag_tag b := by cases b <;> rfl

private structure IHost where
  inp : List Bool := []
  out : List Bool := []
  nStk : List Bool := []
  nBuf : List Bool := []
  yStk : List Bool := []
  yBuf : List Bool := []
  cStk : List Bool := []
  cBuf : List Bool := []
  cntStk : List Bool := []
  prefStk : List Bool := []
  prefBuf : List Bool := []

private def IHost.get (h : IHost) : IStk → List Bool
  | .inp => h.inp
  | .out => h.out
  | .nStk => h.nStk
  | .nBuf => h.nBuf
  | .yStk => h.yStk
  | .yBuf => h.yBuf
  | .cStk => h.cStk
  | .cBuf => h.cBuf
  | .cntStk => h.cntStk
  | .prefStk => h.prefStk
  | .prefBuf => h.prefBuf

private def IHost.set (h : IHost) : IStk → List Bool → IHost
  | .inp, l => { h with inp := l }
  | .out, l => { h with out := l }
  | .nStk, l => { h with nStk := l }
  | .nBuf, l => { h with nBuf := l }
  | .yStk, l => { h with yStk := l }
  | .yBuf, l => { h with yBuf := l }
  | .cStk, l => { h with cStk := l }
  | .cBuf, l => { h with cBuf := l }
  | .cntStk, l => { h with cntStk := l }
  | .prefStk, l => { h with prefStk := l }
  | .prefBuf, l => { h with prefBuf := l }

private def IHost.maxWork (h : IHost) : ℕ :=
  max h.inp.length <| max h.nStk.length <| max h.nBuf.length <| max h.yStk.length <|
    max h.yBuf.length <| max h.cStk.length <| max h.cBuf.length <| max h.cntStk.length <|
    max h.prefStk.length h.prefBuf.length

private def iStk (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : IHost) : ∀ k : IK M, List (IΓ M k)
  | .inl k => S k
  | .inr k => h.get k

private theorem update_iStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : IHost) (k : M.K)
    (l : List (M.Γ k)) :
    Function.update (iStk M S h) (.inl k) l = iStk M (Function.update S k l) h := by
  funext j; cases j with
  | inl j =>
      by_cases hjk : j = k
      · subst hjk; simp [iStk]
      · simp [iStk, hjk]
  | inr j => simp [iStk]

private theorem update_iStk_inr (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : IHost) (k : IStk)
    (l : List Bool) :
    Function.update (iStk M S h) (.inr k) l = iStk M S (h.set k l) := by
  funext j; cases j with
  | inl j => simp [iStk]
  | inr j => cases k <;> cases j <;> simp [iStk, IHost.get, IHost.set]

private noncomputable def iWorkStks (M : FinTM2) : List (IK M) :=
  (Finset.univ : Finset M.K).toList.map Sum.inl ++
    [.inr .inp, .inr .nStk, .inr .nBuf, .inr .yStk, .inr .yBuf,
     .inr .cStk, .inr .cBuf, .inr .cntStk, .inr .prefStk, .inr .prefBuf]

private theorem iWorkStks_nodup (M : FinTM2) : (iWorkStks M).Nodup := by
  unfold iWorkStks
  rw [List.nodup_append]
  refine ⟨(Finset.nodup_toList _).map Sum.inl_injective, by simp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hxy

private theorem mem_iWorkStks_iff (M : FinTM2) (k : IK M) :
    k ∈ iWorkStks M ↔ k ≠ .inr .out := by
  cases k with
  | inl j => simp [iWorkStks]
  | inr j => cases j <;> simp [iWorkStks]

private def liftI (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (IΓ M) (IΛ M) (Iσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftI M q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftI M q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftI M q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftI M q₁) (liftI M q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .load f q => .load (fun s => (f s.1, s.2)) (liftI M q)
  | .halt => .goto (fun _ => .inr .readD)

private noncomputable def invProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    IΛ M → TM2.Stmt (IΓ M) (IΛ M) (Iσ M)
  | .inl l => liftI M (M.m l)
  | .inr .readN =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.goto fun _ => .inr .readNBit)
        (.goto fun _ => .inr .readY)
  | .inr .readNBit =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
        .push (.inr .nStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .readN)
  | .inr .readY =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .yStk) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readY)
        (.goto fun _ => .inr .readC)
  | .inr .readC =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .cStk) (fun s => s.2.1.getD false) <|
          .push (.inr .cntStk) (fun _ => true) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readC)
        (.goto fun _ => .inr .loop)
  | .inr .loop =>
      .pop (.inr .cntStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr .emitY)
        (.goto fun _ => .inr .emitOut)
  | .inr .emitY =>
      .pop (.inr .yStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inr .yBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .emitY))
        (.goto fun _ => .inr .restY)
  | .inr .restY =>
      .pop (.inr .yBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .yStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restY))
        (.goto fun _ => .inr .emitPInit)
  | .inr .emitPInit =>
      .push (.inl M.k₀) (fun _ => eIn false) <|
        .push (.inl M.k₀) (fun _ => eIn true) <|
        .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitP)
  | .inr .emitP =>
      .pop (.inr .prefStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inr .prefBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .emitP))
        (.goto fun _ => .inr .restP)
  | .inr .restP =>
      .pop (.inr .prefBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .prefStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restP))
        (.goto fun _ => .inr .emitCInit)
  | .inr .emitCInit =>
      .push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitC)
  | .inr .emitC =>
      .pop (.inr .cStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inr .cBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .emitC))
        (.goto fun _ => .inr .restC)
  | .inr .restC =>
      .pop (.inr .cBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .cStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restC))
        (.goto fun _ => .inr .emitNInit)
  | .inr .emitNInit =>
      .push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitN)
  | .inr .emitN =>
      .pop (.inr .nStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inr .nBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .emitN))
        (.goto fun _ => .inr .restN)
  | .inr .restN =>
      .pop (.inr .nBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .nStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .restN))
        (.load (fun s => (s.1, none, false)) (.goto fun _ => .inl M.main))
  | .inr .readD =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map eOut, s.2.2)) <|
        .push (.inr .prefStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .loop)
  | .inr .emitOut =>
      .pop (.inr .prefStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .out) (fun s => s.2.1.getD false) (.goto fun _ => .inr .emitOut))
        (.goto fun _ => .inr .clean)
  | .inr .clean =>
      cleanS (iWorkStks M) (.inr .clean) (.inr .done)
  | .inr .done =>
      .load (fun s => (s.1, none, false)) .halt

private noncomputable def invTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    FinTM2 where
  K := IK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := IΓ M
  Λ := IΛ M
  main := .inr .readN
  σ := Iσ M
  initialState := (M.initialState, none, false)
  m := invProg M eIn eOut

private abbrev IRun (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :=
  Run (invProg M eIn eOut)

private abbrev IRunLe (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :=
  RunLe (invProg M eIn eOut)

private theorem iClean_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (m : ℕ) (v : Iσ M) (h : IHost) (hh : h.maxWork ≤ m) :
    IRunLe M eIn eOut (m + 2)
      ⟨some (.inr .clean), v, iStk M (fun _ => []) h⟩
      ⟨none, (M.initialState, none, false), iStk M (fun _ => []) { out := h.out }⟩ := by
  have hcl := clean_run (M := invProg M eIn eOut) (ks := iWorkStks M)
    (self := .inr .clean) (next := .inr .done) rfl (iWorkStks_nodup M) m v
    (iStk M (fun _ => []) h) (by
      intro k hk
      cases k with
      | inl j => simp [iStk]
      | inr j =>
          cases j <;> simp [iWorkStks] at hk
          all_goals
            simp only [iStk, IHost.get, IHost.maxWork] at hh ⊢
            omega)
  have hcl' : IRunLe M eIn eOut (m + 1)
      ⟨some (.inr .clean), v, iStk M (fun _ => []) h⟩
      ⟨some (.inr .done), (M.initialState, none, false),
        iStk M (fun _ => []) { out := h.out }⟩ := by
    convert hcl using 2
    · rfl
    · funext k
      split_ifs with hk
      · cases k with
        | inl j => simp [iStk]
        | inr j =>
            rw [mem_iWorkStks_iff] at hk
            cases j <;> simp_all [iStk, IHost.get]
      · rw [mem_iWorkStks_iff, not_not] at hk
        subst hk
        simp [iStk, IHost.get]
  have hdone : IRun M eIn eOut 1
      ⟨some (.inr .done), (M.initialState, none, false), iStk M (fun _ => []) { out := h.out }⟩
      ⟨none, (M.initialState, none, false), iStk M (fun _ => []) { out := h.out }⟩ := by
    refine Run.single ?_
    simp [invProg, TM2.stepAux]
  exact hcl'.trans (hdone.le le_rfl)

private theorem iReadN_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (nEnc rest : List Bool) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (2 * nEnc.length + 1)
      ⟨some (.inr .readN), (v, o), iStk M (fun _ => []) { h with inp := delimit nEnc ++ rest }⟩
      ⟨some (.inr .readY), (v, some false, o.2),
        iStk M (fun _ => []) { h with inp := rest, nStk := nEnc.reverse ++ h.nStk }⟩ := by
  induction nEnc generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, delimit, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .readN), (v, o),
            iStk M (fun _ => []) { h with inp := true :: b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .readNBit), (v, some true, o.2),
            iStk M (fun _ => []) { h with inp := b :: (delimit t ++ rest) }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have h2 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .readNBit), (v, some true, o.2),
            iStk M (fun _ => []) { h with inp := b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .readN), (v, some b, o.2),
            iStk M (fun _ => []) { h with inp := delimit t ++ rest, nStk := b :: h.nStk }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have hih := ih { h with nStk := b :: h.nStk } (some b, o.2)
      simpa [delimit, List.length_cons, List.reverse_cons, List.append_assoc, Nat.mul_succ,
        Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hih)

private theorem iReadY_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (y rest : List Bool) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (y.length + 1)
      ⟨some (.inr .readY), (v, o),
        iStk M (fun _ => []) { h with inp := Converter.encFst y ++ false :: rest }⟩
      ⟨some (.inr .readC), (v, some false, o.2),
        iStk M (fun _ => []) { h with inp := rest, yStk := y.reverse ++ h.yStk }⟩ := by
  induction y generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, Converter.encFst, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .readY), (v, o),
            iStk M (fun _ => []) { h with inp := Converter.encFst (b :: t) ++ false :: rest }⟩ =
          some ⟨some (.inr .readY), (v, some b, o.2),
            iStk M (fun _ => [])
              { h with inp := Converter.encFst t ++ false :: rest, yStk := b :: h.yStk }⟩ := by
        simp [TM2.step, invProg, Converter.encFst, TM2.stepAux, iStk, update_iStk_inr,
          IHost.get, IHost.set]
      have hih := ih { h with yStk := b :: h.yStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iReadC_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (c : List Bool) (k : ℕ) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (c.length + 1)
      ⟨some (.inr .readC), (v, o),
        iStk M (fun _ => []) { h with inp := Converter.encSnd c, cntStk := List.replicate k true }⟩
      ⟨some (.inr .loop), (v, none, o.2),
        iStk M (fun _ => [])
          { h with
            inp := []
            cStk := c.reverse ++ h.cStk
            cntStk := List.replicate (c.length + k) true }⟩ := by
  induction c generalizing k h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, Converter.encSnd, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .readC), (v, o),
            iStk M (fun _ => [])
              { h with inp := Converter.encSnd (b :: t), cntStk := List.replicate k true }⟩ =
          some ⟨some (.inr .readC), (v, some b, o.2),
            iStk M (fun _ => [])
              { h with
                inp := Converter.encSnd t
                cStk := b :: h.cStk
                cntStk := List.replicate (k + 1) true }⟩ := by
        simp [TM2.step, invProg, Converter.encSnd, TM2.stepAux, iStk, update_iStk_inr,
          IHost.get, IHost.set, List.replicate_succ]
      have hih := ih (k + 1) { h with cStk := b :: h.cStk } (some b, o.2)
      have hadd : t.length + (k + 1) = (b :: t).length + k := by simp; omega
      rw [hadd] at hih
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iEmitY_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ys : List Bool) (acc : List (M.Γ M.k₀)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (ys.length + 1)
      ⟨some (.inr .emitY), (v, o),
        iStk M (Function.update (fun _ => []) M.k₀ acc) { h with yStk := ys }⟩
      ⟨some (.inr .restY), (v, none, o.2),
        iStk M (Function.update (fun _ => []) M.k₀ (ys.reverse.map eIn ++ acc))
          { h with yStk := [], yBuf := ys.reverse ++ h.yBuf }⟩ := by
  induction ys generalizing acc h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .emitY), (v, o),
            iStk M (Function.update (fun _ => []) M.k₀ acc) { h with yStk := b :: t }⟩ =
          some ⟨some (.inr .emitY), (v, some b, o.2),
            iStk M (Function.update (fun _ => []) M.k₀ (eIn b :: acc))
              { h with yStk := t, yBuf := b :: h.yBuf }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr,
          IHost.get, IHost.set, Function.update_idem]
      have hih := ih (eIn b :: acc) { h with yBuf := b :: h.yBuf } (some b, o.2)
      have henc : t.reverse.map eIn ++ (eIn b :: acc) = (b :: t).reverse.map eIn ++ acc := by
        simp [List.reverse_cons, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iRestY_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (yb : List Bool) (S : ∀ k, List (M.Γ k)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (yb.length + 1)
      ⟨some (.inr .restY), (v, o), iStk M S { h with yBuf := yb }⟩
      ⟨some (.inr .emitPInit), (v, none, o.2),
        iStk M S { h with yBuf := [], yStk := yb.reverse ++ h.yStk }⟩ := by
  induction yb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .restY), (v, o), iStk M S { h with yBuf := b :: t }⟩ =
          some ⟨some (.inr .restY), (v, some b, o.2),
            iStk M S { h with yBuf := t, yStk := b :: h.yStk }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have hih := ih { h with yStk := b :: h.yStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iEmitP_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ps : List Bool) (acc : List (M.Γ M.k₀)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (ps.length + 1)
      ⟨some (.inr .emitP), (v, o),
        iStk M (Function.update (fun _ => []) M.k₀ acc) { h with prefStk := ps }⟩
      ⟨some (.inr .restP), (v, none, o.2),
        iStk M (Function.update (fun _ => []) M.k₀
          ((ps.reverse.flatMap fun b => [true, b]).map eIn ++ acc))
          { h with prefStk := [], prefBuf := ps.reverse ++ h.prefBuf }⟩ := by
  induction ps generalizing acc h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .emitP), (v, o),
            iStk M (Function.update (fun _ => []) M.k₀ acc) { h with prefStk := b :: t }⟩ =
          some ⟨some (.inr .emitP), (v, some b, o.2),
            iStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn b :: acc))
              { h with prefStk := t, prefBuf := b :: h.prefBuf }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr,
          IHost.get, IHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: acc) { h with prefBuf := b :: h.prefBuf } (some b, o.2)
      have henc : (t.reverse.flatMap fun x => [true, x]).map eIn ++ (eIn true :: eIn b :: acc) =
          ((b :: t).reverse.flatMap fun x => [true, x]).map eIn ++ acc := by
        simp [List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iRestP_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (pb : List Bool) (S : ∀ k, List (M.Γ k)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (pb.length + 1)
      ⟨some (.inr .restP), (v, o), iStk M S { h with prefBuf := pb }⟩
      ⟨some (.inr .emitCInit), (v, none, o.2),
        iStk M S { h with prefBuf := [], prefStk := pb.reverse ++ h.prefStk }⟩ := by
  induction pb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .restP), (v, o), iStk M S { h with prefBuf := b :: t }⟩ =
          some ⟨some (.inr .restP), (v, some b, o.2),
            iStk M S { h with prefBuf := t, prefStk := b :: h.prefStk }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have hih := ih { h with prefStk := b :: h.prefStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iEmitC_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List Bool) (acc : List (M.Γ M.k₀)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (cs.length + 1)
      ⟨some (.inr .emitC), (v, o),
        iStk M (Function.update (fun _ => []) M.k₀ acc) { h with cStk := cs }⟩
      ⟨some (.inr .restC), (v, none, o.2),
        iStk M (Function.update (fun _ => []) M.k₀
          ((cs.reverse.flatMap fun b => [true, b]).map eIn ++ acc))
          { h with cStk := [], cBuf := cs.reverse ++ h.cBuf }⟩ := by
  induction cs generalizing acc h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .emitC), (v, o),
            iStk M (Function.update (fun _ => []) M.k₀ acc) { h with cStk := b :: t }⟩ =
          some ⟨some (.inr .emitC), (v, some b, o.2),
            iStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn b :: acc))
              { h with cStk := t, cBuf := b :: h.cBuf }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr,
          IHost.get, IHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: acc) { h with cBuf := b :: h.cBuf } (some b, o.2)
      have henc : (t.reverse.flatMap fun x => [true, x]).map eIn ++ (eIn true :: eIn b :: acc) =
          ((b :: t).reverse.flatMap fun x => [true, x]).map eIn ++ acc := by
        simp [List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iRestC_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cb : List Bool) (S : ∀ k, List (M.Γ k)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (cb.length + 1)
      ⟨some (.inr .restC), (v, o), iStk M S { h with cBuf := cb }⟩
      ⟨some (.inr .emitNInit), (v, none, o.2),
        iStk M S { h with cBuf := [], cStk := cb.reverse ++ h.cStk }⟩ := by
  induction cb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .restC), (v, o), iStk M S { h with cBuf := b :: t }⟩ =
          some ⟨some (.inr .restC), (v, some b, o.2),
            iStk M S { h with cBuf := t, cStk := b :: h.cStk }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have hih := ih { h with cStk := b :: h.cStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iEmitN_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ns : List Bool) (acc : List (M.Γ M.k₀)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (ns.length + 1)
      ⟨some (.inr .emitN), (v, o),
        iStk M (Function.update (fun _ => []) M.k₀ acc) { h with nStk := ns }⟩
      ⟨some (.inr .restN), (v, none, o.2),
        iStk M (Function.update (fun _ => []) M.k₀
          ((ns.reverse.flatMap fun b => [true, b]).map eIn ++ acc))
          { h with nStk := [], nBuf := ns.reverse ++ h.nBuf }⟩ := by
  induction ns generalizing acc h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .emitN), (v, o),
            iStk M (Function.update (fun _ => []) M.k₀ acc) { h with nStk := b :: t }⟩ =
          some ⟨some (.inr .emitN), (v, some b, o.2),
            iStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn b :: acc))
              { h with nStk := t, nBuf := b :: h.nBuf }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr,
          IHost.get, IHost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: acc) { h with nBuf := b :: h.nBuf } (some b, o.2)
      have henc : (t.reverse.flatMap fun x => [true, x]).map eIn ++ (eIn true :: eIn b :: acc) =
          ((b :: t).reverse.flatMap fun x => [true, x]).map eIn ++ acc := by
        simp [List.reverse_cons, List.flatMap_append, List.map_append]
      rw [henc] at hih
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iRestN_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (nb : List Bool) (S : ∀ k, List (M.Γ k)) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (nb.length + 1)
      ⟨some (.inr .restN), (v, o), iStk M S { h with nBuf := nb }⟩
      ⟨some (.inl M.main), (v, none, false),
        iStk M S { h with nBuf := [], nStk := nb.reverse ++ h.nStk }⟩ := by
  induction nb generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .restN), (v, o), iStk M S { h with nBuf := b :: t }⟩ =
          some ⟨some (.inr .restN), (v, some b, o.2),
            iStk M S { h with nBuf := t, nStk := b :: h.nStk }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have hih := ih { h with nStk := b :: h.nStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem iEmitOut_run (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (ps : List Bool) (h : IHost) (v : M.σ) (o : Option Bool × Bool) :
    IRun M eIn eOut (ps.length + 1)
      ⟨some (.inr .emitOut), (v, o), iStk M (fun _ => []) { h with prefStk := ps }⟩
      ⟨some (.inr .clean), (v, none, o.2),
        iStk M (fun _ => []) { h with prefStk := [], out := ps.reverse ++ h.out }⟩ := by
  induction ps generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
  | cons b t ih =>
      have h1 : TM2.step (invProg M eIn eOut)
          ⟨some (.inr .emitOut), (v, o), iStk M (fun _ => []) { h with prefStk := b :: t }⟩ =
          some ⟨some (.inr .emitOut), (v, some b, o.2),
            iStk M (fun _ => []) { h with prefStk := t, out := b :: h.out }⟩ := by
        simp [TM2.step, invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have hih := ih { h with out := b :: h.out } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private def labI (M : FinTM2) : Option M.Λ → Option (IΛ M)
  | some l => some (.inl l)
  | none => some (.inr .readD)

private def embI (M : FinTM2) (h : IHost) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (IΓ M) (IΛ M) (Iσ M) :=
  ⟨labI M c.l, (c.var, none, false), iStk M c.stk h⟩

private theorem stepAux_liftI (M : FinTM2) (h : IHost)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftI M q) (v, none, false) (iStk M S h) =
      embI M h (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftI, TM2.stepAux, update_iStk_inl]; exact ih v _
  | peek k f q ih =>
      simp only [liftI, TM2.stepAux, iStk]; exact ih _ S
  | pop k f q ih =>
      simp only [liftI, TM2.stepAux, iStk, update_iStk_inl]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
      simp only [liftI, TM2.stepAux]
      cases p v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [liftI, TM2.stepAux, embI, labI]
  | load f q ih => simp only [liftI, TM2.stepAux]; exact ih _ S
  | halt => simp [liftI, TM2.stepAux, embI, labI]

private theorem run_embI (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (h : IHost) {n : ℕ} {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (hrun : (flip bind (TM2.step M.m))^[n] (some c) = some c') :
    IRun M eIn eOut n (embI M h c) (embI M h c') := by
  refine TM2Composition.iter_sim (embI M h) (fun a b hab => ?_) n c c' hrun
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hab
  · simp only [TM2.step] at hab
    rw [← Option.some.inj hab]
    simp [TM2.step, embI, labI, invProg, stepAux_liftI]

private theorem iLoop_run {D : List Bool → Bool}
    (hD : TM2ComputableInPolyTime (fun l : List Bool => l)
      (BitstringEncoding.toEncoding (α := Bool)).encode D)
    (nEnc y c : List Bool) (N : ℕ)
    (hN : nEnc.length + y.length + c.length ≤ N) :
    ∀ (k : ℕ) (pref : List Bool), pref.length + k ≤ c.length →
      ∀ (o : Option Bool × Bool),
      let M := hD.tm
      let eIn := hD.inputAlphabet.symm
      let eOut := hD.outputAlphabet
      let TD := hD.time.eval (4 * N + 5)
      let perIter := 4 * N + 15 + TD
      IRunLe M eIn eOut (k * perIter + c.length + N + 5)
        ⟨some (.inr .loop), (M.initialState, o),
          iStk M (fun _ => [])
            { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
              cntStk := List.replicate k true, prefStk := pref.reverse }⟩
        ⟨none, (M.initialState, none, false),
          iStk M (fun _ => []) { out := invLoop D nEnc c y k pref }⟩ := by
  intro k
  induction k with
  | zero =>
      intro pref hpk o M eIn eOut TD perIter
      have h1 : IRun M eIn eOut 1
          ⟨some (.inr .loop), (M.initialState, o),
            iStk M (fun _ => [])
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := [], prefStk := pref.reverse }⟩
          ⟨some (.inr .emitOut), (M.initialState, none, o.2),
            iStk M (fun _ => [])
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := [], prefStk := pref.reverse }⟩ := by
        refine Run.single ?_
        simp [invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set]
      have h2 := iEmitOut_run M eIn eOut pref.reverse
        { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse } M.initialState (none, o.2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
      have hcl := iClean_run M eIn eOut N (M.initialState, none, o.2)
        { out := pref, nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse }
        (by simp only [IHost.maxWork, List.length_nil, List.length_reverse]; omega)
      have htot := ((h1.trans h2).le le_rfl).trans hcl
      simpa only [invLoop, List.replicate_zero] using htot.mono (by omega)
  | succ k ih =>
      intro pref hpk o M eIn eOut TD perIter
      have h1 : IRun M eIn eOut 1
          ⟨some (.inr .loop), (M.initialState, o),
            iStk M (fun _ => [])
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate (k + 1) true, prefStk := pref.reverse }⟩
          ⟨some (.inr .emitY), (M.initialState, some true, o.2),
            iStk M (fun _ => [])
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate k true, prefStk := pref.reverse }⟩ := by
        refine Run.single ?_
        simp [invProg, TM2.stepAux, iStk, update_iStk_inr, IHost.get, IHost.set,
          List.replicate_succ]
      have hEY := iEmitY_run M eIn eOut y.reverse []
        { nStk := nEnc.reverse, cStk := c.reverse, cntStk := List.replicate k true,
          prefStk := pref.reverse } M.initialState (some true, o.2)
      have hupd0 : Function.update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ [] = fun _ => [] := by
        funext j; by_cases hj : j = M.k₀ <;> simp [hj]
      rw [hupd0] at hEY
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hEY
      have hRY := iRestY_run M eIn eOut y (Function.update (fun _ => []) M.k₀ (y.map eIn))
        { nStk := nEnc.reverse, cStk := c.reverse, cntStk := List.replicate k true,
          prefStk := pref.reverse } M.initialState (none, o.2)
      simp only [List.append_nil] at hRY
      have hEPI : IRun M eIn eOut 1
          ⟨some (.inr .emitPInit), (M.initialState, none, o.2),
            iStk M (Function.update (fun _ => []) M.k₀ (y.map eIn))
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate k true, prefStk := pref.reverse }⟩
          ⟨some (.inr .emitP), (M.initialState, none, o.2),
            iStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn true :: eIn false :: y.map eIn))
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate k true, prefStk := pref.reverse }⟩ := by
        refine Run.single ?_
        simp [invProg, TM2.stepAux, iStk, update_iStk_inl, Function.update_idem]
      have hEP := iEmitP_run M eIn eOut pref.reverse
        (eIn true :: eIn true :: eIn false :: y.map eIn)
        { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
          cntStk := List.replicate k true } M.initialState (none, o.2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hEP
      have hRP := iRestP_run M eIn eOut pref
        (Function.update (fun _ => []) M.k₀
          ((pref.flatMap fun b => [true, b]).map eIn ++
            (eIn true :: eIn true :: eIn false :: y.map eIn)))
        { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
          cntStk := List.replicate k true } M.initialState (none, o.2)
      simp only [List.append_nil] at hRP
      have haccP : (pref.flatMap fun b => [true, b]).map eIn ++
          (eIn true :: eIn true :: eIn false :: y.map eIn) =
          (delimit (pref ++ [true]) ++ y).map eIn := by
        rw [delimit_append_cons]; simp [List.map_append]
      rw [haccP] at hEP hRP
      have hECI : IRun M eIn eOut 1
          ⟨some (.inr .emitCInit), (M.initialState, none, o.2),
            iStk M (Function.update (fun _ => []) M.k₀ ((delimit (pref ++ [true]) ++ y).map eIn))
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate k true, prefStk := pref.reverse }⟩
          ⟨some (.inr .emitC), (M.initialState, none, o.2),
            iStk M (Function.update (fun _ => []) M.k₀
              (eIn false :: (delimit (pref ++ [true]) ++ y).map eIn))
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate k true, prefStk := pref.reverse }⟩ := by
        refine Run.single ?_
        simp [invProg, TM2.stepAux, iStk, update_iStk_inl, Function.update_idem]
      have hEC := iEmitC_run M eIn eOut c.reverse
        (eIn false :: (delimit (pref ++ [true]) ++ y).map eIn)
        { nStk := nEnc.reverse, yStk := y.reverse, cntStk := List.replicate k true,
          prefStk := pref.reverse } M.initialState (none, o.2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hEC
      have hRC := iRestC_run M eIn eOut c
        (Function.update (fun _ => []) M.k₀
          ((c.flatMap fun b => [true, b]).map eIn ++
            (eIn false :: (delimit (pref ++ [true]) ++ y).map eIn)))
        { nStk := nEnc.reverse, yStk := y.reverse, cntStk := List.replicate k true,
          prefStk := pref.reverse } M.initialState (none, o.2)
      simp only [List.append_nil] at hRC
      have haccC : (c.flatMap fun b => [true, b]).map eIn ++
          (eIn false :: (delimit (pref ++ [true]) ++ y).map eIn) =
          (delimit c ++ delimit (pref ++ [true]) ++ y).map eIn := by
        rw [delimit_eq_flatMap c]; simp [List.map_append]
      rw [haccC] at hEC hRC
      have hENI : IRun M eIn eOut 1
          ⟨some (.inr .emitNInit), (M.initialState, none, o.2),
            iStk M (Function.update (fun _ => []) M.k₀
              ((delimit c ++ delimit (pref ++ [true]) ++ y).map eIn))
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate k true, prefStk := pref.reverse }⟩
          ⟨some (.inr .emitN), (M.initialState, none, o.2),
            iStk M (Function.update (fun _ => []) M.k₀
              (eIn false :: (delimit c ++ delimit (pref ++ [true]) ++ y).map eIn))
              { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
                cntStk := List.replicate k true, prefStk := pref.reverse }⟩ := by
        refine Run.single ?_
        simp [invProg, TM2.stepAux, iStk, update_iStk_inl, Function.update_idem]
      have hEN := iEmitN_run M eIn eOut nEnc.reverse
        (eIn false :: (delimit c ++ delimit (pref ++ [true]) ++ y).map eIn)
        { yStk := y.reverse, cStk := c.reverse, cntStk := List.replicate k true,
          prefStk := pref.reverse } M.initialState (none, o.2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hEN
      let q := extEnc nEnc c (pref ++ [true]) y
      have haccN : (nEnc.flatMap fun b => [true, b]).map eIn ++
          (eIn false :: (delimit c ++ delimit (pref ++ [true]) ++ y).map eIn) =
          q.map eIn := by
        dsimp only [q, extEnc]
        rw [delimit_eq_flatMap nEnc]
        simp [List.map_append]
      rw [haccN] at hEN
      have hRN := iRestN_run M eIn eOut nEnc (Function.update (fun _ => []) M.k₀ (q.map eIn))
        { yStk := y.reverse, cStk := c.reverse, cntStk := List.replicate k true,
          prefStk := pref.reverse } M.initialState (none, o.2)
      simp only [List.append_nil] at hRN
      have hq_len : q.length ≤ 4 * N + 5 := by
        dsimp only [q, extEnc]
        simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
        omega
      let hCur : IHost :=
        { nStk := nEnc.reverse, yStk := y.reverse, cStk := c.reverse,
          cntStk := List.replicate k true, prefStk := pref.reverse }
      have hsub := hD.outputsFun q
      obtain ⟨⟨sSub, hsSub⟩, hsSub_le⟩ := hsub
      have hsubRun := run_embI M eIn eOut hCur hsSub
      have hsub_init : embI M hCur (initList M (q.map eIn)) =
          ⟨some (.inl M.main), (M.initialState, none, false),
            iStk M (Function.update (fun _ => []) M.k₀ (q.map eIn)) hCur⟩ := by
        unfold embI initList
        congr 1; funext j; cases j with
        | inl j =>
            by_cases hj : j = M.k₀
            · subst hj; simp [iStk]
            · simp [iStk, hj]
        | inr j => rfl
      have hsub_halt : embI M hCur (haltList M ([D q].map eOut.symm)) =
          ⟨some (.inr .readD), (M.initialState, none, false),
            iStk M (Function.update (fun _ => []) M.k₁ [eOut.symm (D q)]) hCur⟩ := by
        unfold embI haltList
        congr 1; funext j; cases j with
        | inl j =>
            by_cases hj : j = M.k₁
            · subst hj; simp [iStk]
            · simp [iStk, hj]
        | inr j => rfl
      have hsubRun' : IRun M eIn eOut sSub
          ⟨some (.inl M.main), (M.initialState, none, false),
            iStk M (Function.update (fun _ => []) M.k₀ (q.map eIn)) hCur⟩
          ⟨some (.inr .readD), (M.initialState, none, false),
            iStk M (Function.update (fun _ => []) M.k₁ [eOut.symm (D q)]) hCur⟩ := by
        rw [← hsub_init, ← hsub_halt]
        exact hsubRun
      have hsSub_TD : sSub ≤ TD := hsSub_le.trans (TM2Composition.eval_mono hD.time hq_len)
      have hRD : IRun M eIn eOut 1
          ⟨some (.inr .readD), (M.initialState, none, false),
            iStk M (Function.update (fun _ => []) M.k₁ [eOut.symm (D q)]) hCur⟩
          ⟨some (.inr .loop), (M.initialState, some (D q), false),
            iStk M (fun _ => []) { hCur with prefStk := (pref ++ [D q]).reverse }⟩ := by
        refine Run.single ?_
        have hupd : Function.update (Function.update (fun _ : M.K => []) M.k₁ [eOut.symm (D q)])
            M.k₁ [] = fun _ => [] := by
          funext j; by_cases hj : j = M.k₁ <;> simp [hj]
        simp [invProg, TM2.stepAux, iStk, update_iStk_inl, update_iStk_inr, IHost.get, IHost.set,
          hupd, hCur]
      have hih := ih (pref ++ [D q]) (by simp; omega) (some (D q), false)
      have hpre := ((((((((((h1.trans hEY).trans hRY).trans hEPI).trans hEP).trans hRP).trans
        hECI).trans hEC).trans hRC).trans hENI).trans hEN).trans hRN
      have htot := (((hpre.le le_rfl).trans (hsubRun'.le hsSub_TD)).trans (hRD.le le_rfl)).trans hih
      refine htot.mono ?_
      have hsm : (k + 1) * perIter = k * perIter + perIter := Nat.succ_mul k perIter
      rw [hsm]
      dsimp only [perIter, TD]
      omega

private theorem isPolyTime_owfInv {D : List Bool → Bool} (hD : IsPolyTime D) :
    IsPolyTime (owfInv D) := by
  obtain ⟨hDc⟩ := hD
  let hDRaw : TM2ComputableInPolyTime (fun l : List Bool => l)
      (BitstringEncoding.toEncoding (α := Bool)).encode D :=
    TM2Composition.compComputable EncodeBits.computable hDc
  let M := hDRaw.tm
  let eIn := hDRaw.inputAlphabet.symm
  let eOut := hDRaw.outputAlphabet
  let TDpoly := hDRaw.time.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 5)
  let timeP : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 15 + TDpoly) +
      Polynomial.C 10 * Polynomial.X + Polynomial.C 20
  let hInvRaw : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := ℕ × List Bool × List Bool)).encode
      (fun l : List Bool => l) (owfInv D) := {
    tm := invTM M eIn eOut
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timeP
    outputsFun := fun ⟨n, y, c⟩ => by
      let nEnc := bitEncode n
      let N := ((BitstringEncoding.toEncoding (α := ℕ × List Bool × List Bool)).encode
        (n, y, c)).length
      have hEnc : (BitstringEncoding.toEncoding (α := ℕ × List Bool × List Bool)).encode
          (n, y, c) = delimit nEnc ++ (Converter.encFst y ++ false :: Converter.encSnd c) := by
        change delimit (bitEncode n) ++ bitEncode (y, c) = _
        rw [bitEncode_pair_list]
      have hN : N = 2 * nEnc.length + 1 + (6 * y.length + 1 + 3 * c.length) := by
        dsimp only [N]
        rw [hEnc, List.length_append, length_delimit, List.length_append, List.length_cons,
          length_encFst, length_encSnd]
        omega
      have hsumN : nEnc.length + y.length + c.length ≤ N := by omega
      have hinit : initList (invTM M eIn eOut)
          ((BitstringEncoding.toEncoding (α := ℕ × List Bool × List Bool)).encode (n, y, c)) =
          ⟨some (.inr .readN), (M.initialState, none, false),
            iStk M (fun _ => [])
              { inp := delimit nEnc ++ (Converter.encFst y ++ false :: Converter.encSnd c) }⟩ := by
        unfold initList invTM
        congr 1; funext j; cases j with
        | inl k => simp [iStk]
        | inr k => cases k <;> simp [iStk, IHost.get, hEnc]
      have hhalt : ∀ r : List Bool, haltList (invTM M eIn eOut) r =
          ⟨none, (M.initialState, none, false), iStk M (fun _ => []) { out := r }⟩ := by
        intro r; unfold haltList invTM
        congr 1; funext j; cases j with
        | inl k => simp [iStk]
        | inr k => cases k <;> simp [iStk, IHost.get]
      suffices hmain : IRunLe M eIn eOut (timeP.eval N)
          (initList (invTM M eIn eOut)
            ((BitstringEncoding.toEncoding (α := ℕ × List Bool × List Bool)).encode (n, y, c)))
          (haltList (invTM M eIn eOut) (owfInv D (n, y, c))) by
        exact {
          steps := Classical.choose hmain
          evals_in_steps := by
            have hrun := (Classical.choose_spec hmain).2
            change (flip bind (TM2.step (invProg M eIn eOut)))^[Classical.choose hmain]
              (some (initList (invTM M eIn eOut) _)) = Option.map (haltList (invTM M eIn eOut)) _
            erw [List.map_id, List.map_id, Option.map_some]
            exact hrun
          steps_le_m := (Classical.choose_spec hmain).1
        }
      rw [hinit, hhalt]
      have h1 := iReadN_run M eIn eOut nEnc (Converter.encFst y ++ false :: Converter.encSnd c) {}
        M.initialState (none, false)
      have h2 := iReadY_run M eIn eOut y (Converter.encSnd c) { nStk := nEnc.reverse }
        M.initialState (some false, false)
      have h3 := iReadC_run M eIn eOut c 0 { nStk := nEnc.reverse, yStk := y.reverse }
        M.initialState (some false, false)
      simp only [List.append_nil, List.replicate_zero, Nat.add_zero] at h1 h2 h3
      have h4 := iLoop_run hDRaw nEnc y c N hsumN c.length [] (by simp) (none, false)
      have htot := (((h1.trans h2).trans h3).le le_rfl).trans h4
      refine htot.mono ?_
      have hcN : c.length ≤ N := by omega
      have hmul : c.length * (4 * N + 15 + hDRaw.time.eval (4 * N + 5)) ≤
          N * (4 * N + 15 + hDRaw.time.eval (4 * N + 5)) :=
        Nat.mul_le_mul_right _ hcN
      simp only [timeP, TDpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_comp]
      omega
  }
  let hInv := TM2Composition.compComputable hInvRaw EncodeBits.computable
  exact ⟨hInv⟩

end InverterTM

/-! ### Main theorem -/

/-- **One-way functions imply P ≠ NP.** If some family $f$, assigning to each natural number $n$
and each $n$-bit string $x$ a bitstring $f_n(x)$, is a one-way function family, then
$\mathrm{P} \neq \mathrm{NP}$.

Source: O. Goldreich, Foundations of
Cryptography, Vol. 1, Cambridge University Press, 2001, Section 2.2 (one-way
functions imply P ≠ NP); R. Impagliazzo, "A personal view of average-case
complexity", Proceedings of the Tenth Annual Structure in Complexities Theory
Conference (1995), 134-147 (five worlds). -/
public theorem owf_implies_p_ne_np :
    ∀ f : (n : ℕ) → (Fin n → Bool) → List Bool, IsOneWayFunction f → P ≠ NP := by
  intro f ⟨_, ⟨evalf, hEvalf, hevf⟩, hHard⟩ hEq
  have hExtP : extLang evalf ∈ P := hEq ▸ extLang_mem_NP hEvalf
  obtain ⟨hD⟩ := hExtP
  have hInv : IsPolyTime (owfInv (extLang evalf)) := isPolyTime_owfInv ⟨hD⟩
  have hNeg := hHard Polynomial.X (owfInv (extLang evalf)) hInv
  obtain ⟨N, hN⟩ := hNeg 1
  let n := max N 2
  have hnN : N ≤ n := le_max_left N 2
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_max_right N 2
  have hle := hN n hnN
  simp only [Polynomial.eval_X, pow_one] at hle
  rw [invertSucc_owfInv_eq_one f hevf (fun _ => rfl) n] at hle
  have hpos : (0 : ℚ) < (n : ℚ) := by linarith
  have hmul : (1 : ℚ) * (n : ℚ) ≤ 1 := by
    have := (le_div_iff₀ hpos).mp hle
    exact this
  linarith

end MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
