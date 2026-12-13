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
public import CSLibExt.Logics.Propositional.CNF.Semantics
import CSLibExt.Computability.Complexity.PathInP
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Cleanup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import CSLibExt.Computability.Complexity.Host
import Mathlib.Data.Fintype.Sigma
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun
import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# 2-SAT is in P

2-SAT is in `P` via a single polynomial-time many-one reduction to the complement of `PATH`:
for a 2-CNF formula `φ` with `L` literal occurrences, we build the skew-symmetric implication
graph `G` on `2 * L` vertices (two polarity vertices per occurrence, with equality edges between
occurrences of the same variable and implication edges from each 1- or 2-clause), and form a
single digraph `H` containing `L` disjoint pairs of copies of `G` wired from source `s = 0` to
target `t = 1` so that `s →* t` in `H` iff some occurrence `k < L` has both `2*k →* 2*k+1` and
`2*k+1 →* 2*k` in `G`. By Krom's theorem, `twoSatDec x = !(pathDec (twoSatToPath x))`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP

open Cslib.Complexity.Classes Cslib.Complexity.Path Cslib.Logic.LegacyPL
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

open Classical in
/-- **2-SAT as a decision problem.** The 2-SAT decision problem accepts a bitstring $x$ exactly
when $x$ decodes, under the canonical bitstring encoding, to a pair $(n, \varphi)$ of a natural
number $n$ and a CNF formula $\varphi$ such that every clause of $\varphi$ has at most two
literals, every variable occurring in $\varphi$ is less than $n$, and there is a list
$(a_0, \dots, a_{n-1})$ of booleans such that $\varphi$ is satisfied by the assignment that
sends each variable $v < n$ to $a_v$ and every other variable to false. -/
noncomputable def twoSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × Cslib.Logic.LegacyPL.CNF) x with
  | some i => decide (
      (∀ clause ∈ i.2, clause.length ≤ 2 ∧ ∀ l ∈ clause, l.1 < i.1) ∧
      ∃ assign : List Bool, assign.length = i.1 ∧
        Cslib.Logic.LegacyPL.CNF.Satisfies (fun v => assign.getD v false) i.2)
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP

end

namespace MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP.Machine

open Turing TM2Program Function

variable {K : Type} [DecidableEq K] {Γ : K → Type}

structure Code (Γ : K → Type) (α : Type) where
  Lab : Type
  [fin : Fintype Lab]
  start : Lab
  prog {L : Type} : (Lab → L) → (α → L) → Lab → TM2.Stmt Γ L Bool

attribute [instance] Code.fin

namespace Code

variable {α β : Type}

abbrev Stores (Γ : K → Type) := ∀ k, List (Γ k)

def Runs (p : Code Γ α) (B : Nat) (S : Stores Γ) (post : α → Stores Γ → Prop) : Prop :=
  ∀ (L : Type) (prog : L → TM2.Stmt Γ L Bool) (pc : p.Lab → L) (ret : α → L),
    (∀ l, prog (pc l) = p.prog pc ret l) → ∀ v : Bool,
    ∃ a T w, RunLe prog B ⟨some (pc p.start), v, S⟩ ⟨some (ret a), w, T⟩ ∧ post a T

theorem Runs.weaken {p : Code Γ α} {B B' : Nat} {S : Stores Γ} {P Q : α → Stores Γ → Prop}
    (h : p.Runs B S P) (hB : B ≤ B') (hPQ : ∀ a T, P a T → Q a T) :
    p.Runs B' S Q := by
  intro L m pc ret hm v
  obtain ⟨a, T, w, run, hp⟩ := h L m pc ret hm v
  exact ⟨a, T, w, run.mono hB, hPQ _ _ hp⟩

def atom (f : {L : Type} → (α → L) → TM2.Stmt Γ L Bool) : Code Γ α where
  Lab := Unit
  start := ()
  prog _ ret _ := f ret

def pure (a : α) : Code Γ α := atom fun ret => .goto fun _ => ret a

theorem pure_run {a : α} (S : Stores Γ) : (pure a).Runs 1 S (fun a' T => a' = a ∧ T = S) := by
  intro L m pc ret hm v
  exact ⟨a, S, v, (Run.single (by rw [hm]; rfl)).le le_rfl, rfl, rfl⟩

abbrev Partial (Γ : K → Type) (α : Type) := Code Γ (Option α)

namespace Partial

def Works (p : Partial Γ α) (B : Nat) (S : Stores Γ) (out : Option (α × Stores Γ)) :=
  p.Runs B S fun a T => (a.map (·, T)) = out

theorem Works.mono {p : Partial Γ α} {B C : Nat} {S : Stores Γ} {o}
    (h : Works p B S o) (hle : B ≤ C) : Works p C S o :=
  h.weaken hle (fun _ _ h => h)

def pure (a : α) : Partial Γ α := Code.pure (some a)

theorem pure_run (a : α) (S : Stores Γ) : Works (pure a) 1 S (some (a, S)) :=
  (Code.pure_run (a := some a) S).weaken le_rfl (fun _ _ h => by rw [h.1, h.2]; rfl)

def fail : Partial Γ α := Code.pure none

theorem fail_run (S : Stores Γ) : Works (fail (α := α)) 1 S none :=
  (Code.pure_run (a := (none : Option α)) S).weaken le_rfl (fun _ _ h => by rw [h.1]; rfl)

def bind [Fintype α] (p : Partial Γ α) (q : α → Partial Γ β) : Partial Γ β where
  Lab := p.Lab ⊕ Σ a, (q a).Lab
  start := .inl p.start
  prog pc ret
    | .inl l => p.prog (fun i => pc (.inl i))
        (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) l
    | .inr ⟨a, l⟩ => (q a).prog (fun i => pc (.inr ⟨a, i⟩)) ret l

theorem bind_some [Fintype α] {p : Partial Γ α} {q : α → Partial Γ β}
    {B C : Nat} {S T : Stores Γ} {a : α} {out}
    (h₁ : Works p B S (some (a, T))) (h₂ : Works (q a) C T out) :
    Works (bind p q) (B + C) S out := by
  intro L m pc ret hm v
  obtain ⟨_ | a', T', w, h, he⟩ := h₁ L m (fun i => pc (.inl i))
    (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) (fun l => hm (.inl l)) v
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨b, U, w', h', hout⟩ := h₂ L m (fun i => pc (.inr ⟨_, i⟩)) ret
    (fun l => hm (.inr ⟨_, l⟩)) w
  exact ⟨b, U, w', h.trans h', hout⟩

theorem bind_none [Fintype α] {p : Partial Γ α} {q : α → Partial Γ β}
    {B : Nat} {S : Stores Γ} (h₁ : Works p B S none) : Works (bind p q) B S none := by
  intro L m pc ret hm v
  obtain ⟨_ | a', T', w, h, he⟩ := h₁ L m (fun i => pc (.inl i))
    (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) (fun l => hm (.inl l)) v
  · exact ⟨none, T', w, h, rfl⟩
  cases he

def iterate (p : Partial Γ Bool) : Partial Γ Unit where
  Lab := p.Lab
  start := p.start
  prog pc ret := p.prog pc fun
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())

theorem repeat_more {p : Partial Γ Bool} {B C : Nat} {S T : Stores Γ} {out}
    (h₁ : Works p B S (some (true, T))) (h₂ : Works (iterate p) C T out) :
    Works (iterate p) (B + C) S out := by
  intro L m pc ret hm v
  let go : Option Bool → L
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())
  obtain ⟨_ | a, U, w, h, he⟩ := h₁ L m pc go hm v
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨b, T, w', h', ht⟩ := h₂ L m pc ret hm w
  exact ⟨b, T, w', h.trans h', ht⟩

theorem repeat_stop {p : Partial Γ Bool} {B : Nat} {S T : Stores Γ}
    (h₁ : Works p B S (some (false, T))) : Works (iterate p) B S (some ((), T)) := by
  intro L m pc ret hm v
  let go : Option Bool → L
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())
  obtain ⟨_ | a, U, w, h, he⟩ := h₁ L m pc go hm v
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨some (), _, w, h, rfl⟩

theorem repeat_fail {p : Partial Γ Bool} {B : Nat} {S : Stores Γ}
    (h₁ : Works p B S none) : Works (iterate p) B S none := by
  intro L m pc ret hm v
  let go : Option Bool → L
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())
  obtain ⟨_ | a, U, w, h, he⟩ := h₁ L m pc go hm v
  · exact ⟨none, _, w, h, rfl⟩
  cases he

end Partial
end Code

open BitstringEncoding Code Code.Partial Cslib.Complexity Cslib.Complexity.PolynomialEncoding

abbrev Store (K : Type) := K → List Bool
abbrev P (K : Type) := Partial (fun _ : K => Bool)

def put2 (S : Store K) (a b : K) (xs ys : List Bool) := update (update S a xs) b ys

private theorem eq_put2 {S T : Store K} {a b : K} {xs ys : List Bool} (hab : a ≠ b)
    (ha : T a = xs) (hb : T b = ys) (h : ∀ k, k ≠ a → k ≠ b → T k = S k) :
    T = put2 S a b xs ys := by
  funext k
  by_cases ka : k = a
  · subst k; simpa [put2, hab] using ha
  by_cases kb : k = b
  · subst k; simpa [put2] using hb
  simp [put2, ka, kb, h k ka kb]

def push (a : K) (b : Bool) : P K Unit := atom fun ret =>
  .push a (fun _ => b) (.goto fun _ => ret (some ()))

theorem push_run (a : K) (b : Bool) (S : Store K) :
    Works (push a b) 1 S (some ((), update S a (b :: S a))) := by
  intro L m pc ret hm v
  exact ⟨_, _, v, (Run.single (by rw [hm]; rfl)).le le_rfl, rfl⟩

def empty (a : K) : P K Bool := atom fun ret =>
  .peek a (fun _ o => o.isNone) (.goto fun b => ret (some b))

theorem empty_run (a : K) (S : Store K) :
    Works (empty a) 1 S (some ((S a).isEmpty, S)) := by
  intro L m pc ret hm v
  refine ⟨some (S a).isEmpty, S, (S a).isEmpty, (Run.single ?_).le le_rfl, rfl⟩
  rw [hm]
  cases h : S a <;> simp [empty, atom, TM2.stepAux, h]

def pop (a : K) : P K (Option Bool) := atom fun ret =>
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) (.goto fun b => ret (some (some b))))
    (.goto fun _ => ret (some none))

theorem pop_run (a : K) (S : Store K) :
    Works (pop a) 1 S (some ((S a).head?, update S a (S a).tail)) := by
  intro L m pc ret hm v
  cases h : S a with
  | nil =>
      refine ⟨some none, S, false, (Run.single ?_).le le_rfl, ?_⟩
      · rw [hm]; simp [pop, atom, TM2.stepAux, h]
      · simp [h]
  | cons b t =>
      refine ⟨some (some b), update S a t, b, (Run.single ?_).le le_rfl, rfl⟩
      rw [hm]; simp [pop, atom, TM2.stepAux, h]

def drain (a : K) : P K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ :=
    .peek a (fun _ o => o.isSome) <| .branch id
      (.pop a (fun _ _ => false) (.goto fun _ => pc ()))
      (.goto fun _ => ret (some ()))

theorem drain_run (a : K) (S : Store K) :
    Works (drain a) ((S a).length + 1) S (some ((), update S a [])) := by
  intro L m pc ret hm v
  have hgen : ∀ (xs : List Bool) (T : Store K), T a = xs → ∀ w : Bool,
      ∃ w', Run m (xs.length + 1) ⟨some (pc (drain a).start), w, T⟩
        ⟨some (ret (some ())), w', update T a []⟩ := by
    intro xs
    induction xs with
    | nil =>
        intro T hT w
        refine ⟨false, Run.single ?_⟩
        have hupd : update T a [] = T := by
          funext k; by_cases hk : k = a <;> simp [hk, hT]
        rw [hupd]
        change TM2.stepAux (m (pc (drain a).start)) w T = _
        rw [hm (drain a).start]
        simp only [drain, TM2.stepAux, hT, List.head?_nil, Option.isSome_none, id, Bool.cond_false]
    | cons b t ih =>
        intro T hT w
        have h1 : TM2.step m ⟨some (pc (drain a).start), w, T⟩ =
            some ⟨some (pc (drain a).start), false, update T a t⟩ := by
          change some (TM2.stepAux (m (pc (drain a).start)) w T) = _
          rw [hm (drain a).start]
          simp only [drain, TM2.stepAux, hT, List.head?_cons, Option.isSome_some, id,
            Bool.cond_true, List.tail_cons]
        obtain ⟨w', hr⟩ := ih (update T a t) (by simp) false
        have hupd : update (update T a t) a [] = update T a [] := by simp
        rw [hupd] at hr
        exact ⟨w', (Run.head h1 hr).of_eq (by simp [Nat.add_comm])⟩
  obtain ⟨w', hr⟩ := hgen (S a) S rfl v
  exact ⟨some (), update S a [], w', hr.le le_rfl, rfl⟩

def singleton (a : K) : P K Bool := atom fun ret =>
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) <| .branch id
      (.peek a (fun _ o => o.isNone) <| .goto fun clean => ret (if clean then some true else none))
      (.peek a (fun _ o => o.isNone)
        <| .goto fun clean => ret (if clean then some false else none)))
    (.goto fun _ => ret none)

theorem singleton_run (a : K) (S : Store K) :
    Works (singleton a) 1 S
      ((BitstringEncoding.bitDecode (α := Bool) (S a)).map (·, update S a [])) := by
  intro L m pc ret hm v
  rcases h : S a with _ | ⟨b, _ | ⟨c, cs⟩⟩
  · refine ⟨none, S, false, (Run.single ?_).le le_rfl, rfl⟩
    rw [hm]; simp [singleton, atom, TM2.stepAux, h]
  · refine ⟨some b, update S a [], true, (Run.single ?_).le le_rfl, rfl⟩
    rw [hm]; cases b <;> simp [singleton, atom, TM2.stepAux, h]
  · refine ⟨none, update S a (c :: cs), false, (Run.single ?_).le le_rfl, rfl⟩
    rw [hm]; cases b <;> simp [singleton, atom, TM2.stepAux, h]

def move (a b : K) : P K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := moveB a b some id (pc ()) (ret (some ()))

theorem move_run (a b : K) (hab : a ≠ b) (S : Store K) :
    Works (move a b) ((S a).length + 1) S (some ((), put2 S a b [] ((S a).reverse ++ S b))) := by
  intro L m pc ret hm v
  obtain ⟨w, T, h, ha, hb, hk⟩ := moveB_run (a := a) (b := b) (d := some) (g := id)
    (self := pc ()) (next := ret (some ())) (hm ()) hab (S a) (S a) [] v S
      (by simp) (by simp [IsBitBlock]) rfl
  exact ⟨_, _, w, h.le le_rfl, congrArg (fun U : Store K => some ((), U))
    (eq_put2 hab ha (by simpa using hb) hk)⟩

def frameOut (a b : K) : P K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := emitFrame a b some id (pc ()) (ret (some ()))

theorem frameOut_run (a b : K) (hab : a ≠ b) (S : Store K) :
    Works (frameOut a b) ((S a).length + 1) S
      (some ((), put2 S a b [] ((delimit (S a)).reverse ++ S b))) := by
  intro L m pc ret hm v
  obtain ⟨T, h, ha, hb, hk⟩ := emitFrame_run (a := a) (b := b) (d := some) (g := id)
    (self := pc ()) (next := ret (some ())) (hm ()) hab id (fun _ => rfl) (S a) [] v S rfl (by simp)
  exact ⟨_, _, _, h.le le_rfl, congrArg (fun U : Store K => some ((), U))
    (eq_put2 hab ha (by simpa using hb) hk)⟩

def split (a b t : K) : P K Unit where
  Lab := Bool
  start := false
  prog pc ret
    | false => FramedCNF.Block.read a t some id (pc false) (pc true) (ret none)
    | true => moveB t b some id (pc true) (ret (some ()))

theorem split_run (a b t : K) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (S : Store K)
    (ht : S t = []) :
    Works (split a b t) ((S a).length + 2) S
      ((undelimit (S a)).map (fun (p, r) => ((), put2 S a b r (p ++ S b)))) := by
  intro L m pc ret hm v
  cases hu : undelimit (S a) with
  | none =>
    obtain ⟨w, T, hr⟩ := FramedCNF.Block.run_none (a := a) (b := t) (d := some) (g := id)
      (self := pc false) (good := pc true) (bad := ret none) (hm false) hat id (fun _ => rfl)
      (S a) v S (by simp) hu
    exact ⟨none, T, w, hr.mono (by omega), rfl⟩
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    obtain ⟨T, hr, ha, ht', hk⟩ := FramedCNF.Block.run_delimit
      (a := a) (b := t) (d := some) (g := id) (self := pc false) (good := pc true)
      (bad := ret none) (hm false) hat id (fun _ => rfl) p r v S (by simpa using he)
    have hT : T t = p.reverse := by simpa [ht] using ht'
    obtain ⟨w, U, hr', htU, hbU, hkU⟩ := moveB_run
      (a := t) (b := b) (d := some) (g := id) (self := pc true) (next := ret (some ()))
      (hm true) hbt.symm p.reverse p.reverse [] false T
        (by simpa using hT) (by simp [IsBitBlock]) rfl
    refine ⟨some (), U, w, (hr.trans hr').le ?_, congrArg (fun U : Store K => some ((), U)) ?_⟩
    · rw [he]; simp [length_delimit]; omega
    · apply eq_put2 hab
      · rw [hkU _ hat hab, ha]
      · simpa [hk _ hab.symm hbt] using hbU
      · intro k hka hkb
        by_cases hkt : k = t
        · subst k; rwa [ht]
        · rw [hkU _ hkt hkb, hk _ hka hkt]

variable {α β : Type}

def workspace (S : Store K) : Store (Option K)
  | none => []
  | some k => S k

def fit (S : Store K) (n : Nat) := ∀ k, (S k).length ≤ n

def pack (out : Option (α × Store K)) := out.map fun (a, T) => (a, workspace T)

@[simp] theorem workspace_update (S : Store K) (k : K) (v : List Bool) :
    update (workspace S) (some k) v = workspace (update S k v) := by
  funext j
  cases j with
  | none => simp [workspace]
  | some i => by_cases hi : i = k <;> simp_all [workspace]

structure Op (K : Type) [DecidableEq K] (α : Type) where
  code : P (Option K) α
  eval : Store K → Option (α × Store K)
  C : Nat
  run : ∀ S n, fit S n → Works code (C * (n + 1)) (workspace S) (pack (eval S))
  size : ∀ S n a T, fit S n → eval S = some (a, T) → fit T (C * (n + 1))

namespace Compare

open TM2Recursive Cslib.Complexity.FramedCNF

private def nextLess (lo x y : Bool) : Bool := if x == y then lo else y

def answer (lo : Bool) (u v : List Bool) : Bool :=
  decide (bitsVal u < bitsVal v ∨ bitsVal u = bitsVal v ∧ lo)

private theorem next_answer (lo x y : Bool) (u v : List Bool) :
    answer lo (x :: u) (y :: v) = answer (nextLess lo x y) u v := by
  have eqv (b : Bool) (t : List Bool) :
      bitsVal (b :: t) = 2 * bitsVal t + (if b then 1 else 0) := by
    cases b <;> rfl
  rw [Bool.eq_iff_iff]
  cases lo <;> cases x <;> cases y <;> simp [answer, eqv, nextLess] <;> omega

private def zeroHead (v : List Bool) : List Bool := false :: v

private theorem answer_zero_left (lo : Bool) (u v : List Bool) (h : bitsVal u = 0) :
    answer lo (zeroHead u) v = answer lo u v := by
  simp [answer, zeroHead, show bitsVal (false :: u) = 2 * bitsVal u from by
    simp [bitsVal], h]

private theorem answer_zero_right (lo : Bool) (u v : List Bool) (h : bitsVal v = 0) :
    answer lo u (zeroHead v) = answer lo u v := by
  simp [answer, zeroHead, show bitsVal (false :: v) = 2 * bitsVal v from by
    simp [bitsVal], h]

private def select {Λ : Type} (lo x : Bool) (again : Bool → Λ) :
    TM2.Stmt (fun _ : Bool => Bool) Λ Bool :=
  .goto fun y => again (nextLess lo x y)

def compareStep {Λ : Type} (again exit : Bool → Λ) (lo : Bool) :
    TM2.Stmt (fun _ : Bool => Bool) Λ Bool :=
  .peek false (fun _ b => b.isSome) <| .branch id
    (.pop false (fun _ b => b.getD false) <| .branch id
      (.pop true (fun _ b => b.getD false) (select lo true again))
      (.pop true (fun _ b => b.getD false) (select lo false again)))
    (.peek true (fun _ b => b.isSome) <| .branch id
      (.pop true (fun _ b => b.getD false) (select lo false again))
      (.goto fun _ => exit lo))

def st (u v : List Bool) : Bool → List Bool
  | false => u
  | true => v

private theorem updL (u v u' : List Bool) :
    update (st u v) false u' = st u' v := by funext k; cases k <;> rfl

private theorem updR (u v v' : List Bool) :
    update (st u v) true v' = st u v' := by funext k; cases k <;> rfl

theorem run {Λ : Type} {M : Λ → TM2.Stmt (fun _ : Bool => Bool) Λ Bool}
    {again exit : Bool → Λ} (hM : ∀ lo, M (again lo) = compareStep again exit lo)
    (u v : List Bool) (lo start : Bool) :
    ∃ b, Run M (max u.length v.length + 1) ⟨some (again lo), start, st u v⟩
      ⟨some (exit (answer lo u v)), b, st [] []⟩ := by
  have step {lo' : Bool} {u' v' : List Bool}
      (h : TM2.stepAux (compareStep again exit lo) start (st u v) =
        ⟨some (again lo'), v.head?.getD false, st u' v'⟩) :
      Run M 1 ⟨some (again lo), start, st u v⟩
        ⟨some (again lo'), v.head?.getD false, st u' v'⟩ :=
    Run.single (by rw [hM]; exact h)
  match u, v with
  | [], [] =>
    refine ⟨false, Run.single ?_⟩
    cases lo <;> simp [hM, compareStep, TM2.stepAux, st, answer, bitsVal]
  | [], y :: v =>
    have r := step (lo' := nextLess lo false y) (u' := []) (v' := v) (by
      simp [compareStep, TM2.stepAux, select, updR, st])
    obtain ⟨b, hr⟩ := run hM [] v (nextLess lo false y) y
    have he := (answer_zero_left lo [] (y :: v) rfl).symm.trans (next_answer lo false y [] v)
    rw [he]
    exact ⟨b, (r.trans hr).of_eq (by simp; omega)⟩
  | x :: u, [] =>
    have r := step (lo' := nextLess lo x false) (u' := u) (v' := []) (by
      cases x <;> simp [compareStep, TM2.stepAux, select, updL, updR, st])
    obtain ⟨b, hr⟩ := run hM u [] (nextLess lo x false) false
    have he := (answer_zero_right lo (x :: u) [] rfl).symm.trans (next_answer lo x false u [])
    rw [he]
    exact ⟨b, (r.trans hr).of_eq (by simp; omega)⟩
  | x :: u, y :: v =>
    have r := step (lo' := nextLess lo x y) (u' := u) (v' := v) (by
      cases x <;> simp [compareStep, TM2.stepAux, select, updL, updR, st])
    obtain ⟨b, hr⟩ := run hM u v (nextLess lo x y) y
    rw [next_answer]
    exact ⟨b, (r.trans hr).of_eq (by simp; omega)⟩
termination_by u.length + v.length

end Compare

namespace Nested

open TM2Embedding

variable {J Λ : Type} [DecidableEq J] [Fintype Λ]
variable (E : SEmb (fun _ : J => Bool) (fun _ : K => Bool))
variable (src : Λ → TM2.Stmt (fun _ : J => Bool) Λ Bool) (start : Λ)
    (exit : Λ → Option α)

def tgt {L : Type} (pc : Λ → L) (ret : α → L) (l : Λ) :=
  (exit l).elim (pc l) ret

def code : Code (fun _ : K => Bool) α where
  Lab := Λ
  start := start
  prog pc ret l := mapS E (tgt exit pc ret) (src l)

theorem run (hs : exit start = none) (hh : ∀ l, (exit l).isSome → src l = .halt)
    {B : Nat} {S T : Store K} {a : α} {s t : Store J} {l : Λ}
    (he : exit l = some a) (ha : Agree E s S) (hT : Agree E t T)
    (hf : Frame E S T)
    (hr : ∀ v, ∃ w, RunLe src B ⟨some start, v, s⟩ ⟨some l, w, t⟩) :
    (code E src start exit).Runs B S (fun b U => b = a ∧ U = T) := by
  intro L m pc ret hm v
  have emb : Embeds E (tgt exit pc ret) src m := by
    intro i
    cases hi : exit i with
    | none =>
      left
      rw [show tgt exit pc ret i = pc i by simp [tgt, hi]]
      exact hm i
    | some b => exact Or.inr (hh _ (by simp [hi]))
  obtain ⟨w, r⟩ := hr v
  obtain ⟨U, r', hU, hF⟩ := runLe_embed _ emb r ha
  refine ⟨a, U, w, by simpa [tgt, hs, he, code] using r', rfl, ?_⟩
  funext k
  by_cases h : ∃ j, E.e j = k
  · obtain ⟨j, rfl⟩ := h; exact (hU j).trans (hT j).symm
  · exact (hF k (by simpa using h)).trans (hf k (by simpa using h)).symm

end Nested

namespace Op

open TM2Embedding FramedCNF

def pure (a : α) : Op K α where
  code := Partial.pure a
  eval S := some (a, S)
  C := 1
  run S n _ := (Partial.pure_run a _).mono (by simp)
  size S n _ _ h he := by cases he; intro k; specialize h k; simp; omega

def fail : Op K α where
  code := Partial.fail
  eval _ := none
  C := 1
  run S n _ := (Partial.fail_run _).mono (by simp)
  size _ _ _ _ _ h := by cases h

noncomputable def bind [Fintype α] (p : Op K α) (q : α → Op K β) : Op K β where
  code := Partial.bind p.code (fun a => (q a).code)
  eval S := (p.eval S).bind fun (a, T) => (q a).eval T
  C := p.C + ((Finset.univ.sup fun a => (q a).C) * (p.C + 1))
  run S n hs := by
    have h := p.run S n hs
    cases he : p.eval S with
    | none =>
      rw [he] at h
      exact (bind_none h).mono (by rw [Nat.add_mul]; omega)
    | some pair =>
      obtain ⟨a, T⟩ := pair
      rw [he] at h
      have hr := (q a).run T _ (p.size S n a T hs he)
      refine (bind_some h hr).mono ?_
      have hc : (q a).C ≤ Finset.univ.sup (fun i => (q i).C) :=
        Finset.le_sup (f := (fun i => (q i).C)) (Finset.mem_univ a)
      calc
        _ ≤ p.C * (n + 1) + (Finset.univ.sup fun i => (q i).C) * ((p.C + 1) * (n + 1)) := by
          gcongr
          rw [Nat.add_mul, Nat.one_mul]
          omega
        _ = _ := by ring
  size S n b U hs he := by
    obtain ⟨⟨a, T⟩, ha, hb⟩ := Option.bind_eq_some_iff.mp he
    have hu := (q a).size T _ b U (p.size S n a T hs ha) hb
    intro k
    have hc : (q a).C ≤ Finset.univ.sup (fun i => (q i).C) :=
      Finset.le_sup (f := (fun i => (q i).C)) (Finset.mem_univ a)
    calc
      _ ≤ _ := hu k
      _ ≤ (Finset.univ.sup fun i => (q i).C) * ((p.C + 1) * (n + 1)) := by
        gcongr
        rw [Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ _ := by rw [← Nat.mul_assoc]; gcongr; omega

theorem eval_bind [Fintype α] (p : Op K α) (q : α → Op K β) (S : Store K) :
    (bind p q).eval S = (p.eval S).bind (fun (a, T) => (q a).eval T) := rfl

def push (a : K) (b : Bool) : Op K Unit where
  code := Machine.push (some a) b
  eval S := some ((), update S a (b :: S a))
  C := 1
  run S n _ := by
    simpa only [workspace_update, workspace, pack, Option.map_some] using
      (push_run (some a) b (workspace S)).mono (show 1 ≤ 1 * (n + 1) by simp)
  size S n _ _ hs he := by
    cases he
    intro j
    by_cases h : j = a
    · subst j; simpa using hs a
    · simpa [h] using Nat.le_succ_of_le (hs j)

def empty (a : K) : Op K Bool where
  code := Machine.empty (some a)
  eval S := some ((S a).isEmpty, S)
  C := 1
  run S n _ := (empty_run (some a) (workspace S)).mono (by simp)
  size S n _ _ hs he := by cases he; intro k; specialize hs k; simp; omega

def pop (a : K) : Op K (Option Bool) where
  code := Machine.pop (some a)
  eval S := some ((S a).head?, update S a (S a).tail)
  C := 1
  run S n _ := by
    simpa only [workspace_update, workspace, pack, Option.map_some] using
      (pop_run (some a) (workspace S)).mono (show 1 ≤ 1 * (n + 1) by simp)
  size S n _ _ hs he := by
    cases he
    intro j
    by_cases h : j = a
    · subst j; have := hs a; cases hS : S a <;> simp [hS] at this ⊢; omega
    · simpa [h] using Nat.le_succ_of_le (hs j)

def drain (a : K) : Op K Unit where
  code := Machine.drain (some a)
  eval S := some ((), update S a [])
  C := 1
  run S n hs := by
    have h := drain_run (some a) (workspace S)
    simpa only [workspace_update, workspace, pack, Option.map_some] using
      h.mono (show (S a).length + 1 ≤ 1 * (n + 1) by have := hs a; omega)
  size S n _ _ hs he := by
    cases he
    intro j
    by_cases h : j = a
    · subst j; simp
    · simpa [h] using Nat.le_succ_of_le (hs j)

def singleton (a : K) : Op K Bool where
  code := Machine.singleton (some a)
  eval S := (bitDecode (α := Bool) (S a)).map (·, update S a [])
  C := 1
  run S n _ := by
    have h := (singleton_run (some a) (workspace S)).mono (show 1 ≤ 1 * (n + 1) by simp)
    simpa [pack, workspace_update, workspace, Option.map_map, Function.comp_def] using h
  size S n _ _ hs he := by
    obtain ⟨b, _, he'⟩ := Option.map_eq_some_iff.mp he
    cases he'
    intro j
    by_cases h : j = a
    · subst j; simp
    · simpa [h] using Nat.le_succ_of_le (hs j)

private theorem fit_put2 {a b : K} {p q : List Bool} {S : Store K} {n m : Nat}
    (hs : fit S n) (hn : n ≤ m) (hp : p.length ≤ m) (hq : q.length ≤ m) :
    fit (put2 S a b p q) m := by
  intro k
  have h := (hs k).trans hn
  by_cases hk : k = b <;> by_cases hj : k = a <;> simp_all [put2]

@[simp] private theorem workspace_put2 (S : Store K) (a b : K) (p q : List Bool) :
    put2 (workspace S) (some a) (some b) p q = workspace (put2 S a b p q) := by
  simp [put2]

def move (a b : K) (hab : a ≠ b := by decide) : Op K Unit where
  code := Machine.move (some a) (some b)
  eval S := some ((), put2 S a b [] ((S a).reverse ++ S b))
  C := 2
  run S n hs := by
    have h := move_run (some a) (some b) (by simpa using hab) (workspace S)
    simpa [pack, workspace] using h.mono (show _ ≤ 2 * (n + 1) by
      change (S a).length + 1 ≤ _; have := hs a; omega)
  size S n _ _ hs he := by
    cases he
    apply fit_put2 hs (by omega) (by simp)
    simp; have := hs a; have := hs b; omega

def frameOut (a b : K) (hab : a ≠ b := by decide) : Op K Unit where
  code := Machine.frameOut (some a) (some b)
  eval S := some ((), put2 S a b [] ((delimit (S a)).reverse ++ S b))
  C := 3
  run S n hs := by
    have h := frameOut_run (some a) (some b) (by simpa using hab) (workspace S)
    simpa [pack, workspace] using h.mono (show _ ≤ 3 * (n + 1) by
      change (S a).length + 1 ≤ _; have := hs a; omega)
  size S n _ _ hs he := by
    cases he
    apply fit_put2 hs (by omega) (by simp)
    simp; have := hs a; have := hs b; omega

def split (a b : K) (hab : a ≠ b := by decide) : Op K Unit where
  code := Machine.split (some a) (some b) none
  eval S := (undelimit (S a)).map fun (p, r) => ((), put2 S a b r (p ++ S b))
  C := 2
  run S n hs := by
    have h := split_run (some a) (some b) none (by simpa using hab) (by simp) (by simp)
      (workspace S) rfl
    have h' := h.mono (show _ ≤ 2 * (n + 1) by change (S a).length + 2 ≤ _; have := hs a; omega)
    cases he : undelimit (S a) with
    | none => simpa [workspace, pack, he] using h'
    | some v => obtain ⟨p, r⟩ := v; simpa [workspace, pack, he] using h'
  size S n _ _ hs he := by
    obtain ⟨⟨p, r⟩, hp, he'⟩ := Option.map_eq_some_iff.mp he
    cases he'
    have h := hs a
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp] at h
    simp only [List.length_append, length_delimit] at h
    apply fit_put2 hs (by omega) (by omega)
    simp; have := hs b; omega

private def normEmb (a b : K) (hab : a ≠ b) :
    SEmb (fun _ : NormalizeMachine.K => Bool) (fun _ : Option K => Bool) where
  e
    | .input => some a
    | .buffer => none
    | .output => some b
  inj i j h := by cases i <;> cases j <;> simp_all
  ι _ := Equiv.refl Bool

private def normExit : NormalizeMachine.Lab → Option (Option Unit)
  | .done => some (some ())
  | _ => none

def norm (a b : K) (hab : a ≠ b := by decide) : Op K Unit where
  code := Nested.code (normEmb a b hab) NormalizeMachine.prog (.read none) normExit
  eval S := some ((), put2 S a b [] (normalizeNat (S a) ++ S b))
  C := 3
  run S n hs := by
    let T := put2 S a b [] (normalizeNat (S a) ++ S b)
    have h := Nested.run (normEmb a b hab) NormalizeMachine.prog (.read none) normExit
      rfl (fun l hl => by cases l <;> trivial)
      (S := workspace S) (T := workspace T)
      (s := NormalizeMachine.st (S a) [] (S b))
      (t := NormalizeMachine.st [] [] (normalizeNat (S a) ++ S b))
      (l := .done) rfl
      (fun j => by cases j <;> simp [normEmb, workspace, NormalizeMachine.st])
      (fun j => by cases j <;> simp [normEmb, workspace, NormalizeMachine.st, T, put2, hab])
      (fun k hk => by
        cases k with
        | none => rfl
        | some i =>
          have ha : i ≠ a := fun hi => hk .input (by simp [normEmb, hi])
          have hb : i ≠ b := fun hi => hk .output (by simp [normEmb, hi])
          simp [workspace, T, put2, ha, hb])
      (normalizeNat_run_frame (S a) (S b))
    exact h.weaken (by have := hs a; omega) (fun _ _ ⟨he, ht⟩ => by rw [he, ht]; rfl)
  size S n _ _ hs he := by
    cases he
    intro j
    have ha := length_normalizeNat_le (S a)
    have := hs a; have := hs b; have := hs j
    by_cases hj : j = b <;> by_cases hk : j = a <;> simp_all [put2] <;> omega

private def cmpEmb (a b : K) (hab : a ≠ b) :
    SEmb (fun _ : Bool => Bool) (fun _ : Option K => Bool) where
  e i := some (if i then b else a)
  inj i j h := by cases i <;> cases j <;> simp_all
  ι _ := Equiv.refl Bool

private def cmpProg : Bool ⊕ Bool → TM2.Stmt (fun _ : Bool => Bool) (Bool ⊕ Bool) Bool
  | .inl lo => Compare.compareStep Sum.inl Sum.inr lo
  | .inr _ => .halt

private def cmpExit : Bool ⊕ Bool → Option (Option Bool)
  | .inl _ => none
  | .inr b => some (some b)

def lt (a b : K) (hab : a ≠ b := by decide) : Op K Bool where
  code := Nested.code (cmpEmb a b hab) cmpProg (.inl false) cmpExit
  eval S := some (decide (TM2Recursive.bitsVal (S a) < TM2Recursive.bitsVal (S b)),
    put2 S a b [] [])
  C := 1
  run S n hs := by
    let T := put2 S a b [] []
    have h := Nested.run (cmpEmb a b hab) cmpProg (.inl false) cmpExit
      rfl (fun l hl => by cases l <;> trivial)
      (S := workspace S) (T := workspace T) (s := Compare.st (S a) (S b)) (t := Compare.st [] [])
      (l := .inr (Compare.answer false (S a) (S b))) rfl
      (fun j => by cases j <;> simp [cmpEmb, workspace, Compare.st])
      (fun j => by cases j <;> simp [cmpEmb, workspace, Compare.st, T, put2, hab])
      (fun k hk => by
        cases k with
        | none => rfl
        | some i =>
          have ha : i ≠ a := fun hi => hk false (by simp [cmpEmb, hi])
          have hb : i ≠ b := fun hi => hk true (by simp [cmpEmb, hi])
          simp [workspace, T, put2, ha, hb])
      (fun v => by
        obtain ⟨w, h⟩ := Compare.run (M := cmpProg) (again := Sum.inl) (exit := Sum.inr)
          (fun _ => rfl) (S a) (S b) false v
        exact ⟨w, h.le le_rfl⟩)
    apply h.weaken (by have := hs a; have := hs b; omega)
    rintro _ _ ⟨rfl, rfl⟩; simp [Compare.answer, pack, T]
  size S n _ _ hs he := by
    cases he
    intro j
    have := hs j
    by_cases hj : j = b <;> by_cases hk : j = a <;> simp_all [put2]
    omega

private def copyCode (a b : K) : P (Option K) Unit where
  Lab := Bool
  start := false
  prog pc ret
    | false => moveB (some a) none some id (pc false) (pc true)
    | true => splitB none (some a) (some b) some id id (pc true) (ret (some ()))

def copy (a b : K) (hab : a ≠ b := by decide) : Op K Unit where
  code := copyCode a b
  eval S := some ((), update S b (S a ++ S b))
  C := 2
  run S n hs := by
    intro L m pc ret hm v
    obtain ⟨T, r, ha, ht, hb, hk⟩ := copyB_run
      (a := some a) (b := some b) (t := none) (da := some) (dt := some) (ga := id) (gb := id)
      (gt := id) (first := pc false) (second := pc true) (next := ret (some ()))
      (hm false) (hm true) (by simpa using hab) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (S a) [] v (workspace S) (by simp [workspace]) rfl rfl
    have he : T = workspace (update S b (S a ++ S b)) := by
      funext k
      cases k with
      | none => exact ht
      | some k =>
        by_cases hka : k = a
        · subst k; simpa [workspace, hab] using ha
        by_cases hkb : k = b
        · subst k; simpa [workspace] using hb
        simpa [workspace, hkb] using
          hk (some k) (by simpa using hka) (by simpa using hkb) (by simp)
    exact ⟨some (), T, false, r.le (by have := hs a; omega), by rw [he]; rfl⟩
  size S n _ _ hs he := by
    cases he
    intro j
    have := hs a; have := hs b; have := hs j
    by_cases hj : j = b <;> simp_all <;> omega

end Op

section ToPolyTime

open TM2Composition Polynomial

variable [Fintype K] (p : P K Unit) (i o : K)

private def label : Option Unit → p.Lab ⊕ Bool
  | none => .inr false
  | some () => .inr true

private def machineProg : p.Lab ⊕ Bool → TM2.Stmt (fun _ : K => Bool) (p.Lab ⊕ Bool) Bool
  | .inl l => p.prog Sum.inl (label p) l
  | .inr false =>
      .peek o (fun _ x => x.isSome) <| .branch id
        (.pop o (fun _ _ => false) (.goto fun _ => .inr false))
        (.push o (fun _ => false) <| .push o (fun _ => true) <|
          .push o (fun _ => false) <| .push o (fun _ => false) (.goto fun _ => .inr true))
  | .inr true => .halt

noncomputable def machine [DecidableEq p.Lab] : FinTM2 where
  K := K
  k₀ := i
  k₁ := o
  Γ _ := Bool
  Λ := p.Lab ⊕ Bool
  main := .inl p.start
  σ := Bool
  initialState := false
  m := machineProg p o

private noncomputable def component [DecidableEq p.Lab] : Host.Comp where
  K := K
  Γ _ := Bool
  L := p.Lab ⊕ Bool
  prog := machineProg p o
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

omit [Fintype K] in
private theorem clearToFailPath_run (xs : List Bool) (S : Store K) (h : S o = xs) (v : Bool) :
    ∃ T w, Run (machineProg p o) (xs.length + 1) ⟨some (.inr false), v, S⟩
      ⟨some (.inr true), w, T⟩ ∧ T o = [false, false, true, false] := by
  induction xs generalizing S v with
  | nil =>
    refine ⟨update S o [false, false, true, false], false, Run.single ?_, by simp⟩
    simp [machineProg, TM2.stepAux, h]
  | cons a xs ih =>
    have hstep : TM2.step (machineProg p o) ⟨some (.inr false), v, S⟩ =
        some ⟨some (.inr false), false, update S o xs⟩ := by
      simp [TM2.step, machineProg, TM2.stepAux, h]
    obtain ⟨T, w, r, ht⟩ := ih (update S o xs) (by simp) false
    exact ⟨T, w, (Run.head hstep r).of_eq (by simp [Nat.add_comm]), ht⟩

omit [Fintype K] in
theorem isPolyTime_of_partial_failPath [Finite K] (f : List Bool → List Bool)
    (B : Polynomial Nat)
    (hr : ∀ x, p.Runs (B.eval x.length) (update (fun _ => []) i x)
      (fun a T => (if a.isSome then T o else [false, false, true, false]) = f x)) :
    ComplexityTheory.IsPolyTime f := by
  classical
  let _ := Fintype.ofFinite K
  let D := pushBound (machine p i o)
  apply Host.isPolyTime_reduction (c := component p o) (cX := i) (cO := o) (gX := id)
    (start := .inl p.start) (done := .inr true) (Equiv.refl Bool) f
    (B + Polynomial.X + Polynomial.C D * B + 1) rfl
  intro x
  let S : Store K := update (fun _ => []) i x
  obtain ⟨a, T, v, ⟨n, hn, r⟩, he⟩ := hr x _ (machineProg p o) Sum.inl (label p)
    (fun _ => rfl) false
  change ∃ (w : Bool) (U : Store K), RunLe (machineProg p o) _
    ⟨some (.inl p.start), false, update (fun _ => []) i (x.map id)⟩
    ⟨some (.inr true), w, U⟩ ∧ U o = (f x).map id
  simp only [List.map_id, eval_add, eval_X, eval_mul, eval_C, eval_one]
  have hlen := length_iter (machine p i o) o n ⟨some (.inl p.start), false, S⟩
    ⟨some (label p a), v, T⟩ r
  change (T o).length ≤ (S o).length + D * n at hlen
  have hS : (S o).length ≤ x.length := by by_cases h : o = i <;> simp [S, h]
  have ht := Nat.mul_le_mul_left D hn
  cases a with
  | none =>
    obtain ⟨U, w, r', hu⟩ := clearToFailPath_run p o _ T rfl v
    exact ⟨w, U, (r.trans r').le (by omega), by simp [hu, ← he]⟩
  | some a =>
    exact ⟨v, T, r.le (by omega), by simpa using he⟩

noncomputable def growth [DecidableEq p.Lab] := pushBound (machine p i o)

theorem fit_after [DecidableEq p.Lab] {B N : Nat} {S T : Store K}
    (h : Works p B S (some ((), T))) (hs : fit S N) : fit T (N + growth p i o * B) := by
  obtain ⟨_ | a, U, w, ⟨m, hm, r⟩, he⟩ := h _ (machineProg p o) Sum.inl (label p)
    (fun _ => rfl) false
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  intro k
  have hlen := length_iter (machine p i o) k m ⟨some (.inl p.start), false, S⟩
    ⟨some (label p (some ())), w, U⟩ r
  exact hlen.trans (Nat.add_le_add (hs k) (Nat.mul_le_mul_left _ hm))

end ToPolyTime

end MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP.Machine

namespace MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP

open Cslib.Complexity.Classes Cslib.Complexity.Path Cslib.Logic.LegacyPL
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-! ### Part 1: Krom's theorem on the occurrence implication graph -/

private def litV (i : ℕ) (b : Bool) : ℕ := 2 * i + if b then 1 else 0

private def negV (u : ℕ) : ℕ := if u % 2 = 0 then u + 1 else u - 1

private theorem negV_litV (i : ℕ) (b : Bool) : negV (litV i b) = litV i (!b) := by
  cases b <;> simp [litV, negV]

private theorem negV_negV (u : ℕ) : negV (negV u) = u := by
  unfold negV; split_ifs <;> omega

private theorem negV_lt {L u : ℕ} (hu : u < 2 * L) : negV u < 2 * L := by
  unfold negV; split_ifs <;> omega

private def occVars (φ : CNF) : List ℕ :=
  φ.flatMap fun c => c.map Prod.fst

private def clauseEdgesFrom : ℕ → CNF → List (ℕ × ℕ)
  | _, [] => []
  | o, c :: cs =>
      let cur := match c with
        | [l] => [(litV o (!l.2), litV o l.2)]
        | [l₁, l₂] => [(litV o (!l₁.2), litV (o + 1) l₂.2),
            (litV (o + 1) (!l₂.2), litV o l₁.2)]
        | _ => []
      cur ++ clauseEdgesFrom (o + c.length) cs

private def eqEdges (vs : List ℕ) : List (ℕ × ℕ) :=
  (List.range vs.length).flatMap fun i =>
    (List.range vs.length).flatMap fun j =>
      if vs.getD i 0 = vs.getD j 0 then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)] else []

private def impEdges (φ : CNF) : List (ℕ × ℕ) :=
  clauseEdgesFrom 0 φ ++ eqEdges (occVars φ)

private theorem clauseEdgesFrom_skew (o : ℕ) (φ : CNF) (u v : ℕ) :
    (u, v) ∈ clauseEdgesFrom o φ → (negV v, negV u) ∈ clauseEdgesFrom o φ := by
  induction φ generalizing o with
  | nil => simp [clauseEdgesFrom]
  | cons c cs ih =>
      simp only [clauseEdgesFrom, List.mem_append]
      rintro (h | h)
      · left
        cases c with
        | nil => simp at h
        | cons l₁ t₁ =>
            cases t₁ with
            | nil =>
                simp only [List.mem_singleton, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                simp [negV_litV]
            | cons l₂ t₂ =>
                cases t₂ with
                | nil =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · simp [negV_litV]
                    · simp [negV_litV]
                | cons _ _ => simp at h
      · exact Or.inr (ih (o + c.length) h)

private theorem eqEdges_skew (vs : List ℕ) (u v : ℕ) :
    (u, v) ∈ eqEdges vs → (negV v, negV u) ∈ eqEdges vs := by
  simp only [eqEdges, List.mem_flatMap, List.mem_range]
  rintro ⟨i, hi, j, hj, h⟩
  split_ifs at h with heq
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    refine ⟨j, hj, i, hi, ?_⟩
    simp only [heq.symm, ↓reduceIte]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      have h1 : negV (2 * j) = 2 * j + 1 := by simp [negV]
      have h2 : negV (2 * i) = 2 * i + 1 := by simp [negV]
      simp [h1, h2]
    · left
      have h1 : negV (2 * j + 1) = 2 * j := by simp [negV]
      have h2 : negV (2 * i + 1) = 2 * i := by simp [negV]
      simp [h1, h2]
  · simp at h

private theorem impEdges_skew (φ : CNF) (u v : ℕ) :
    (u, v) ∈ impEdges φ → (negV v, negV u) ∈ impEdges φ := by
  simp only [impEdges, List.mem_append]
  rintro (h | h)
  · exact Or.inl (clauseEdgesFrom_skew 0 φ u v h)
  · exact Or.inr (eqEdges_skew (occVars φ) u v h)

private theorem reach_skew (φ : CNF) {u v : ℕ}
    (h : Relation.ReflTransGen (arc (2 * (occVars φ).length) (impEdges φ)) u v) :
    Relation.ReflTransGen (arc (2 * (occVars φ).length) (impEdges φ)) (negV v) (negV u) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head
        ⟨impEdges_skew φ _ _ hstep.1, negV_lt hstep.2.2, negV_lt hstep.2.1⟩ ih

private def evalV (vs : List ℕ) (f : ℕ → Bool) (u : ℕ) : Bool :=
  if u % 2 = 0 then !(f (vs.getD (u / 2) 0)) else f (vs.getD (u / 2) 0)

private theorem evalV_litV (vs : List ℕ) (f : ℕ → Bool) (i : ℕ) (b : Bool) :
    evalV vs f (litV i b) = (if b then f (vs.getD i 0) else !(f (vs.getD i 0))) := by
  cases b with
  | false => simp [litV, evalV]
  | true =>
      have h2 : (2 * i + 1) / 2 = i := by omega
      simp [litV, evalV, h2]

private theorem evalV_negV (vs : List ℕ) (f : ℕ → Bool) (u : ℕ) :
    evalV vs f (negV u) = !(evalV vs f u) := by
  unfold evalV negV
  by_cases h : u % 2 = 0
  · have h1 : (u + 1) % 2 ≠ 0 := by omega
    have h2 : (u + 1) / 2 = u / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (u - 1) % 2 = 0 := by omega
    have h2 : (u - 1) / 2 = u / 2 := by omega
    simp [h, h1, h2]

/-- Single-PATH reduction graph `H` on `4 * L^2 + 2` vertices with `s = 0`, `t = 1`. -/
private def vA (L k u : ℕ) : ℕ := 2 + 4 * L * k + u
private def vB (L k u : ℕ) : ℕ := 2 + 4 * L * k + 2 * L + u

private def bigEdges (L : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun k =>
    (0, vA L k (2 * k)) ::
    (vA L k (2 * k + 1), vB L k (2 * k + 1)) ::
    (vB L k (2 * k), 1) ::
    (es.map fun e => (vA L k e.1, vA L k e.2)) ++
    (es.map fun e => (vB L k e.1, vB L k e.2))

private theorem big_reach_iff (L : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < 2 * L ∧ e.2 < 2 * L) :
    Relation.ReflTransGen (arc (4 * L * L + 2) (bigEdges L es)) 0 1 ↔
      ∃ k < L, Relation.ReflTransGen (arc (2 * L) es) (2 * k) (2 * k + 1) ∧
        Relation.ReflTransGen (arc (2 * L) es) (2 * k + 1) (2 * k) := by
  set V := 4 * L * L + 2
  have hvA_lt : ∀ k < L, ∀ u < 2 * L, vA L k u < V := fun k hk u hu => by
    dsimp only [vA, V]
    have : 4 * L * k + 4 * L ≤ 4 * L * L := by
      have : k + 1 ≤ L := hk
      nlinarith
    omega
  have hvB_lt : ∀ k < L, ∀ u < 2 * L, vB L k u < V := fun k hk u hu => by
    dsimp only [vB, V]
    have : 4 * L * k + 4 * L ≤ 4 * L * L := by
      have : k + 1 ≤ L := hk
      nlinarith
    omega
  constructor
  · intro hreach
    -- Classify every edge in `bigEdges L es`
    have hstep_cls : ∀ x y, arc V (bigEdges L es) x y →
        (x = 0 ∧ ∃ k < L, y = vA L k (2 * k)) ∨
        (∃ k < L, x = vA L k (2 * k + 1) ∧ y = vB L k (2 * k + 1)) ∨
        (∃ k < L, x = vB L k (2 * k) ∧ y = 1) ∨
        (∃ k < L, ∃ u v, x = vA L k u ∧ y = vA L k v ∧ arc (2 * L) es u v) ∨
        (∃ k < L, ∃ u v, x = vB L k u ∧ y = vB L k v ∧ arc (2 * L) es u v) := by
      intro x y ⟨hmem, _, _⟩
      simp only [bigEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_append,
        List.mem_map, Prod.mk.injEq] at hmem
      rcases hmem with ⟨k, hk, h⟩
      rcases h with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩) | ⟨e, he, rfl, rfl⟩
      · exact Or.inl ⟨rfl, k, hk, rfl⟩
      · exact Or.inr (Or.inl ⟨k, hk, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨k, hk, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, e.1, e.2, rfl, rfl, he, hes e he⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, e.1, e.2, rfl, rfl, he, hes e he⟩)))
    have hinv : ∀ x, Relation.ReflTransGen (arc V (bigEdges L es)) 0 x →
        x = 0 ∨
        (∃ k < L, ∃ u < 2 * L, x = vA L k u ∧
          Relation.ReflTransGen (arc (2 * L) es) (2 * k) u) ∨
        (∃ k < L, ∃ u < 2 * L, x = vB L k u ∧
          Relation.ReflTransGen (arc (2 * L) es) (2 * k) (2 * k + 1) ∧
          Relation.ReflTransGen (arc (2 * L) es) (2 * k + 1) u) ∨
        (x = 1 ∧ ∃ k < L,
          Relation.ReflTransGen (arc (2 * L) es) (2 * k) (2 * k + 1) ∧
          Relation.ReflTransGen (arc (2 * L) es) (2 * k + 1) (2 * k)) := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | @tail y z _ hyz ih =>
          have hcls := hstep_cls y z hyz
          rcases ih with rfl | ⟨k, hk, u, hu, rfl, hru⟩ | ⟨k, hk, u, hu, rfl, hr1, hr2⟩ |
            ⟨rfl, hk⟩
          · rcases hcls with ⟨_, k, hk, rfl⟩ | ⟨k, hk, h0, _⟩ | ⟨k, hk, h0, _⟩ |
              ⟨k, hk, u, _, h0, _⟩ | ⟨k, hk, u, _, h0, _⟩
            · exact Or.inr (Or.inl ⟨k, hk, 2 * k, by omega, rfl, .refl⟩)
            all_goals (dsimp only [vA, vB] at h0; omega)
          · rcases hcls with ⟨h0, _⟩ | ⟨k', hk', heq, rfl⟩ | ⟨k', hk', heq, _⟩ |
              ⟨k', hk', u', v', heq, rfl, ha⟩ | ⟨k', hk', u', _, heq, _, ha⟩
            · dsimp only [vA] at h0; omega
            · have hk_eq : k = k' ∧ u = 2 * k' + 1 := by
                dsimp only [vA] at heq
                by_contra hne
                rcases lt_trichotomy k k' with hlt | rfl | hgt
                · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                  omega
                · omega
                · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                  omega
              rcases hk_eq with ⟨rfl, rfl⟩
              exact Or.inr (Or.inr (Or.inl ⟨k, hk, 2 * k + 1, by omega, rfl, hru, .refl⟩))
            · dsimp only [vA, vB] at heq
              rcases lt_trichotomy k k' with hlt | rfl | hgt
              · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                omega
              · omega
              · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                omega
            · have hk_eq : k = k' ∧ u = u' := by
                dsimp only [vA] at heq
                have hu' := ha.2.1
                rcases lt_trichotomy k k' with hlt | rfl | hgt
                · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                  omega
                · exact ⟨rfl, by omega⟩
                · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                  omega
              rcases hk_eq with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨k, hk, v', ha.2.2, rfl, hru.tail ha⟩)
            · dsimp only [vA, vB] at heq
              have hu' := ha.2.1
              rcases lt_trichotomy k k' with hlt | rfl | hgt
              · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                omega
              · omega
              · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                omega
          · rcases hcls with ⟨h0, _⟩ | ⟨k', hk', heq, _⟩ | ⟨k', hk', heq, rfl⟩ |
              ⟨k', hk', u', _, heq, _, ha⟩ | ⟨k', hk', u', v', heq, rfl, ha⟩
            · dsimp only [vB] at h0; omega
            · dsimp only [vA, vB] at heq
              rcases lt_trichotomy k k' with hlt | rfl | hgt
              · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                omega
              · omega
              · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                omega
            · have hk_eq : k = k' ∧ u = 2 * k' := by
                dsimp only [vB] at heq
                rcases lt_trichotomy k k' with hlt | rfl | hgt
                · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                  omega
                · exact ⟨rfl, by omega⟩
                · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                  omega
              rcases hk_eq with ⟨rfl, rfl⟩
              exact Or.inr (Or.inr (Or.inr ⟨rfl, k, hk, hr1, hr2⟩))
            · dsimp only [vA, vB] at heq
              have hu' := ha.2.1
              rcases lt_trichotomy k k' with hlt | rfl | hgt
              · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                omega
              · omega
              · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                omega
            · have hk_eq : k = k' ∧ u = u' := by
                dsimp only [vB] at heq
                have hu' := ha.2.1
                rcases lt_trichotomy k k' with hlt | rfl | hgt
                · have : 4 * L * k + 4 * L ≤ 4 * L * k' := by nlinarith
                  omega
                · exact ⟨rfl, by omega⟩
                · have : 4 * L * k' + 4 * L ≤ 4 * L * k := by nlinarith
                  omega
              rcases hk_eq with ⟨rfl, rfl⟩
              exact Or.inr (Or.inr (Or.inl ⟨k, hk, v', ha.2.2, rfl, hr1, hr2.tail ha⟩))
          · rcases hcls with ⟨h0, _⟩ | ⟨k', hk', h0, _⟩ | ⟨k', hk', h0, _⟩ |
              ⟨k', hk', u', _, h0, _⟩ | ⟨k', hk', u', _, h0, _⟩
            all_goals ((try dsimp only [vA, vB] at h0); omega)
    rcases hinv 1 hreach with h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, h⟩
    · omega
    · dsimp only [vA] at h; omega
    · dsimp only [vB] at h; omega
    · exact h
  · rintro ⟨k, hk, hr1, hr2⟩
    have liftA : ∀ u v, Relation.ReflTransGen (arc (2 * L) es) u v →
        Relation.ReflTransGen (arc V (bigEdges L es)) (vA L k u) (vA L k v) := by
      intro u v h
      induction h with
      | refl => exact .refl
      | @tail y z _ ha ih =>
          refine ih.tail ⟨?_, hvA_lt k hk _ ha.2.1, hvA_lt k hk _ ha.2.2⟩
          simp only [bigEdges, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
            List.mem_map]
          exact ⟨k, hk, Or.inl (Or.inr (Or.inr (Or.inr ⟨(y, z), ha.1, rfl⟩)))⟩
    have liftB : ∀ u v, Relation.ReflTransGen (arc (2 * L) es) u v →
        Relation.ReflTransGen (arc V (bigEdges L es)) (vB L k u) (vB L k v) := by
      intro u v h
      induction h with
      | refl => exact .refl
      | @tail y z _ ha ih =>
          refine ih.tail ⟨?_, hvB_lt k hk _ ha.2.1, hvB_lt k hk _ ha.2.2⟩
          simp only [bigEdges, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
            List.mem_map]
          exact ⟨k, hk, Or.inr ⟨(y, z), ha.1, rfl⟩⟩
    have hs : arc V (bigEdges L es) 0 (vA L k (2 * k)) :=
      ⟨by simp only [bigEdges, List.mem_flatMap, List.mem_range]; exact ⟨k, hk, by simp⟩,
        by omega, hvA_lt k hk _ (by omega)⟩
    have hbr : arc V (bigEdges L es) (vA L k (2 * k + 1)) (vB L k (2 * k + 1)) :=
      ⟨by simp only [bigEdges, List.mem_flatMap, List.mem_range]; exact ⟨k, hk, by simp⟩,
        hvA_lt k hk _ (by omega), hvB_lt k hk _ (by omega)⟩
    have ht : arc V (bigEdges L es) (vB L k (2 * k)) 1 :=
      ⟨by simp only [bigEdges, List.mem_flatMap, List.mem_range]; exact ⟨k, hk, by simp⟩,
        hvB_lt k hk _ (by omega), by omega⟩
    exact Relation.ReflTransGen.head hs
      ((liftA _ _ hr1).trans (Relation.ReflTransGen.head hbr ((liftB _ _ hr2).tail ht)))

private theorem krom_closure (L : ℕ) (es : List (ℕ × ℕ))
    (hskew : ∀ u v, (u, v) ∈ es → (negV v, negV u) ∈ es)
    (hno : ∀ k < L, ¬ (Relation.ReflTransGen (arc (2 * L) es) (2 * k) (2 * k + 1) ∧
        Relation.ReflTransGen (arc (2 * L) es) (2 * k + 1) (2 * k))) :
    ∃ val : ℕ → Bool,
      (∀ u < 2 * L, val (negV u) = !(val u)) ∧
      (∀ u v, arc (2 * L) es u v → val u = true → val v = true) := by
  classical
  let R := Relation.ReflTransGen (arc (2 * L) es)
  have hR_skew : ∀ {u v}, R u v → R (negV v) (negV u) := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ ha ih =>
        exact Relation.ReflTransGen.head ⟨hskew _ _ ha.1, negV_lt ha.2.2, negV_lt ha.2.1⟩ ih
  have hno_u : ∀ u < 2 * L, ¬ (R u (negV u) ∧ R (negV u) u) := by
    intro u hu ⟨h1, h2⟩
    set k := u / 2
    have hk : k < L := by omega
    by_cases he : u % 2 = 0
    · have hu1 : u = 2 * k := by omega
      have hu2 : negV u = 2 * k + 1 := by simp [negV, he]; omega
      rw [hu2, hu1] at h1 h2
      exact hno k hk ⟨h1, h2⟩
    · have hu1 : u = 2 * k + 1 := by omega
      have hu2 : negV u = 2 * k := by simp [negV, he]; omega
      rw [hu2, hu1] at h1 h2
      exact hno k hk ⟨h2, h1⟩
  let Good (p : ℕ → Option Bool) : Prop :=
    (∀ u < 2 * L, p (negV u) = (p u).map (!·)) ∧
    (∀ u v, u < 2 * L → v < 2 * L → p u = some true → R u v → p v = some true)
  let rem (p : ℕ → Option Bool) : ℕ :=
    ((Finset.range (2 * L)).filter fun u => p u = none).card
  have hstep : ∀ (n : ℕ) (p : ℕ → Option Bool), Good p → rem p ≤ n →
      ∃ q : ℕ → Option Bool, Good q ∧ ∀ u < 2 * L, (q u).isSome := by
    intro n
    induction n with
    | zero =>
        intro p hp hr
        refine ⟨p, hp, fun u hu => ?_⟩
        by_contra hnone
        have hpn : p u = none := by cases h : p u <;> simp_all
        have hmem : u ∈ (Finset.range (2 * L)).filter fun x => p x = none := by
          simp [hu, hpn]
        have hpos : 0 < rem p := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
    | succ n ih =>
        intro p hp hr
        by_cases hall : ∀ u < 2 * L, (p u).isSome
        · exact ⟨p, hp, hall⟩
        · push Not at hall
          obtain ⟨u0, hu0, hnone0⟩ := hall
          have hp0 : p u0 = none := by cases h : p u0 <;> simp_all
          let a : ℕ := if R u0 (negV u0) then negV u0 else u0
          have ha_lt : a < 2 * L := by
            dsimp only [a]; split_ifs
            · exact negV_lt hu0
            · exact hu0
          have ha_none : p a = none := by
            dsimp only [a]; split_ifs
            · rw [hp.1 u0 hu0, hp0]; rfl
            · exact hp0
          have ha_not : ¬ R a (negV a) := by
            dsimp only [a]; split_ifs with h
            · rw [negV_negV]; intro h'; exact hno_u u0 hu0 ⟨h, h'⟩
            · exact h
          have ha_no_false : ∀ w < 2 * L, R a w → p w ≠ some false := by
            intro w hw haw hpf
            have hnt : p (negV w) = some true := by rw [hp.1 w hw, hpf]; rfl
            have hna : p (negV a) = some true :=
              hp.2 (negV w) (negV a) (negV_lt hw) (negV_lt ha_lt) hnt (hR_skew haw)
            have hpa : p a = some false := by
              have := hp.1 (negV a) (negV_lt ha_lt)
              rw [negV_negV, hna] at this; exact this
            rw [ha_none] at hpa; cases hpa
          let p' : ℕ → Option Bool := fun x =>
            if R a x then some true
            else if R x (negV a) then some false
            else p x
          have hp'_good : Good p' := by
            refine ⟨fun u hu => ?_, fun u v hu hv hpu huv => ?_⟩
            · dsimp only [p']
              have h1 : R a (negV u) ↔ R u (negV a) :=
                ⟨fun h => by simpa [negV_negV] using hR_skew h,
                 fun h => by simpa [negV_negV] using hR_skew h⟩
              have h2 : R (negV u) (negV a) ↔ R a u :=
                ⟨fun h => by simpa [negV_negV] using hR_skew h,
                 fun h => by simpa [negV_negV] using hR_skew h⟩
              by_cases hru : R a u
              · have hnu : ¬ R a (negV u) := fun h => ha_not (hru.trans (h1.mp h))
                have hnu2 : R (negV u) (negV a) := h2.mpr hru
                simp [hru, hnu, hnu2]
              · by_cases hru2 : R u (negV a)
                · have hnu : R a (negV u) := h1.mpr hru2
                  simp [hru, hru2, hnu]
                · have hnu : ¬ R a (negV u) := fun h => hru2 (h1.mp h)
                  have hnu2 : ¬ R (negV u) (negV a) := fun h => hru (h2.mp h)
                  simp [hru, hru2, hnu, hnu2, hp.1 u hu]
            · dsimp only [p'] at hpu ⊢
              by_cases hau : R a u
              · have hav : R a v := hau.trans huv
                simp only [hav, ↓reduceIte]
              · simp only [hau, ↓reduceIte] at hpu
                by_cases hua : R u (negV a)
                · simp [hua] at hpu
                · simp only [hua, ↓reduceIte] at hpu
                  by_cases hav : R a v
                  · simp [hav]
                  · have hpv : p v = some true := hp.2 u v hu hv hpu huv
                    have hnv : ¬ R v (negV a) := by
                      intro hva
                      have hnw : R a (negV v) := by simpa [negV_negV] using hR_skew hva
                      have hnf : p (negV v) = some false := by rw [hp.1 v hv, hpv]; rfl
                      exact ha_no_false (negV v) (negV_lt hv) hnw hnf
                    simp [hav, hnv, hpv]
          have hrem_lt : rem p' < rem p := by
            refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
              refine ⟨hx.1, ?_⟩
              dsimp only [p'] at hx
              by_cases h1 : R a x
              · simp [h1] at hx
              · by_cases h2 : R x (negV a)
                · simp [h1, h2] at hx
                · simpa [h1, h2] using hx.2
            · intro hsub
              have ha_in : a ∈ (Finset.range (2 * L)).filter fun x => p x = none := by
                simp [ha_lt, ha_none]
              have ha_in' := hsub ha_in
              simp only [Finset.mem_filter, Finset.mem_range, p', R, Relation.ReflTransGen.refl,
                ↓reduceIte] at ha_in'
              cases ha_in'.2
          exact ih p' hp'_good (by omega)
  have hgood0 : Good (fun _ => none) := ⟨fun _ _ => rfl, fun _ _ _ _ h => by cases h⟩
  have hrem0 : rem (fun _ => none) ≤ 2 * L :=
    (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨q, hq_good, hq_tot⟩ := hstep (2 * L) (fun _ => none) hgood0 hrem0
  refine ⟨fun u => (q u).getD false, fun u hu => ?_, fun u v ha hqu => ?_⟩
  · have hsome := hq_tot u hu
    dsimp only
    rw [hq_good.1 u hu]
    cases h : q u with
    | none => simp [h] at hsome
    | some b => simp
  · have hsome := hq_tot u ha.2.1
    have hqt : q u = some true := by
      cases h : q u with
      | none => simp [h] at hsome
      | some b => cases b <;> simp_all
    have hqv : q v = some true := hq_good.2 u v ha.2.1 ha.2.2 hqt (.single ha)
    simp [hqv]

private theorem clauseEdgesFrom_bounds (o : ℕ) (φ : CNF) :
    ∀ e ∈ clauseEdgesFrom o φ,
      e.1 < 2 * (o + (occVars φ).length) ∧ e.2 < 2 * (o + (occVars φ).length) := by
  induction φ generalizing o with
  | nil => simp [clauseEdgesFrom]
  | cons c cs ih =>
      intro e he
      simp only [clauseEdgesFrom, List.mem_append] at he
      have hlen : (occVars (c :: cs)).length = c.length + (occVars cs).length := by
        simp [occVars]
      rcases he with h | h
      · cases c with
        | nil => simp at h
        | cons l₁ t₁ =>
            cases t₁ with
            | nil =>
                simp only [List.mem_singleton] at h
                rcases h with ⟨rfl, rfl⟩
                cases l₁.2 <;> simp [litV, hlen] <;> omega
            | cons l₂ t₂ =>
                cases t₂ with
                | nil =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      cases l₁.2 <;> cases l₂.2 <;> simp [litV, hlen] <;> omega
                | cons _ _ => simp at h
      · have hih := ih (o + c.length) e h
        rw [hlen]
        omega

private theorem impEdges_bounds (φ : CNF) :
    ∀ e ∈ impEdges φ, e.1 < 2 * (occVars φ).length ∧ e.2 < 2 * (occVars φ).length := by
  intro e he
  simp only [impEdges, List.mem_append] at he
  rcases he with h | h
  · simpa using clauseEdgesFrom_bounds 0 φ e h
  · simp only [eqEdges, List.mem_flatMap, List.mem_range] at h
    rcases h with ⟨i, hi, j, hj, h⟩
    split_ifs at h with _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · simp at h

private theorem twoSat_iff_not_big_reach (n : ℕ) (φ : CNF)
    (hlen : ∀ c ∈ φ, c.length ≤ 2 ∧ ∀ l ∈ c, l.1 < n) (hne : [] ∉ φ) :
    (∃ assign : List Bool, assign.length = n ∧
        CNF.Satisfies (fun v => assign.getD v false) φ) ↔
      ¬ Relation.ReflTransGen
          (arc (4 * (occVars φ).length * (occVars φ).length + 2)
            (bigEdges (occVars φ).length (impEdges φ))) 0 1 := by
  set L := (occVars φ).length
  rw [big_reach_iff L (impEdges φ) (impEdges_bounds φ)]
  constructor
  · rintro ⟨assign, _, hsat⟩ ⟨k, hk, hr1, hr2⟩
    let f : ℕ → Bool := fun v => assign.getD v false
    have hedge : ∀ u v, arc (2 * L) (impEdges φ) u v →
        evalV (occVars φ) f u = true → evalV (occVars φ) f v = true := by
      intro u v ⟨hmem, _, _⟩ hu
      simp only [impEdges, List.mem_append] at hmem
      rcases hmem with hc | he
      · have hcl : ∀ (o : ℕ) (ψ : CNF) (pre : List ℕ),
            pre.length = o → (∀ c ∈ ψ, CNFClause.Satisfies f c) →
            (u, v) ∈ clauseEdgesFrom o ψ →
            evalV (pre ++ occVars ψ) f u = true → evalV (pre ++ occVars ψ) f v = true := by
          intro o ψ
          induction ψ generalizing o with
          | nil => intro _ _ _ h; simp [clauseEdgesFrom] at h
          | cons c cs ih =>
              intro pre hpre hcs hm hu'
              simp only [clauseEdgesFrom, List.mem_append] at hm
              rcases hm with hcur | htail
              · have hc_sat := hcs c (by simp)
                cases c with
                | nil => simp at hcur
                | cons l₁ t₁ =>
                    cases t₁ with
                    | nil =>
                        simp only [List.mem_singleton, Prod.mk.injEq] at hcur
                        rcases hcur with ⟨rfl, rfl⟩
                        obtain ⟨l, hl, hls⟩ := hc_sat
                        simp only [List.mem_singleton] at hl
                        rw [hl] at hls
                        have hget' : (pre ++ occVars ([l₁] :: cs)).getD o 0 = l₁.1 := by
                          rw [List.getD_eq_getElem _ _ (by simp [occVars, hpre])]
                          simp [occVars, hpre]
                        rw [evalV_litV, hget']
                        cases hb : l₁.2 <;> simp_all [CNFLiteral.Satisfies]
                    | cons l₂ t₂ =>
                        cases t₂ with
                        | nil =>
                            have hget0 : (pre ++ occVars ([l₁, l₂] :: cs)).getD o 0 = l₁.1 := by
                              rw [List.getD_eq_getElem _ _ (by simp [occVars, hpre])]
                              simp [occVars, hpre]
                            have hget1 :
                                (pre ++ occVars ([l₁, l₂] :: cs)).getD (o + 1) 0 = l₂.1 := by
                              rw [List.getD_eq_getElem _ _ (by simp [occVars, hpre])]
                              rw [List.getElem_append_right (by omega)]
                              simp [occVars, hpre]
                            obtain ⟨l, hl, hls⟩ := hc_sat
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                            simp only [List.mem_cons, List.not_mem_nil, or_false,
                              Prod.mk.injEq] at hcur
                            rcases hcur with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                            · rw [evalV_litV, hget0] at hu'
                              rw [evalV_litV, hget1]
                              rcases hl with heq | heq <;>
                                (rw [heq] at hls; cases h1 : l₁.2 <;> cases h2 : l₂.2 <;>
                                  simp_all [CNFLiteral.Satisfies])
                            · rw [evalV_litV, hget1] at hu'
                              rw [evalV_litV, hget0]
                              rcases hl with heq | heq <;>
                                (rw [heq] at hls; cases h1 : l₁.2 <;> cases h2 : l₂.2 <;>
                                  simp_all [CNFLiteral.Satisfies])
                        | cons _ _ => simp at hcur
              · have heq : pre ++ occVars (c :: cs) = (pre ++ c.map Prod.fst) ++ occVars cs := by
                  simp [occVars, List.append_assoc]
                rw [heq] at hu' ⊢
                exact ih (o + c.length) (pre ++ c.map Prod.fst) (by simp [hpre])
                  (fun c' hc' => hcs c' (by simp [hc'])) htail hu'
        exact hcl 0 φ [] rfl hsat hc (by simpa using hu)
      · simp only [eqEdges, List.mem_flatMap, List.mem_range] at he
        rcases he with ⟨i, _, j, _, h⟩
        split_ifs at h with heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 : (2 * i) % 2 = 0 := by omega
            have h2 : (2 * j) % 2 = 0 := by omega
            have h3 : (2 * i) / 2 = i := by omega
            have h4 : (2 * j) / 2 = j := by omega
            simp only [evalV, h1, h2, h3, h4, ↓reduceIte] at hu ⊢
            rwa [← heq]
          · have h1 : (2 * i + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * j + 1) % 2 ≠ 0 := by omega
            have h3 : (2 * i + 1) / 2 = i := by omega
            have h4 : (2 * j + 1) / 2 = j := by omega
            simp only [evalV, h1, h2, h3, h4, ↓reduceIte] at hu ⊢
            rwa [← heq]
        · simp at h
    have hreach_pres : ∀ {u v}, Relation.ReflTransGen (arc (2 * L) (impEdges φ)) u v →
        evalV (occVars φ) f u = true → evalV (occVars φ) f v = true := by
      intro u v h
      induction h with
      | refl => exact id
      | tail _ ha ih => exact fun hu => hedge _ _ ha (ih hu)
    cases h0 : evalV (occVars φ) f (2 * k) with
    | true =>
        have h1 := hreach_pres hr1 h0
        have hn : evalV (occVars φ) f (2 * k + 1) = !(evalV (occVars φ) f (2 * k)) := by
          have : 2 * k + 1 = negV (2 * k) := by simp [negV]
          rw [this, evalV_negV]
        rw [h0] at hn; simp [h1] at hn
    | false =>
        have h1 : evalV (occVars φ) f (2 * k + 1) = true := by
          have : 2 * k + 1 = negV (2 * k) := by simp [negV]
          rw [this, evalV_negV, h0]; rfl
        have h2 := hreach_pres hr2 h1
        rw [h0] at h2; cases h2
  · intro hno
    have hno' : ∀ k < L, ¬ (Relation.ReflTransGen (arc (2 * L) (impEdges φ)) (2 * k) (2 * k + 1) ∧
        Relation.ReflTransGen (arc (2 * L) (impEdges φ)) (2 * k + 1) (2 * k)) :=
      fun k hk h => hno ⟨k, hk, h⟩
    obtain ⟨val, hval_neg, hval_arc⟩ := krom_closure L (impEdges φ) (impEdges_skew φ) hno'
    classical
    let f : ℕ → Bool := fun v =>
      if h : ∃ i < L, (occVars φ).getD i 0 = v then val (2 * h.choose + 1) else false
    have hf_eq : ∀ i < L, f ((occVars φ).getD i 0) = val (2 * i + 1) := by
      intro i hi
      have hex : ∃ j < L, (occVars φ).getD j 0 = (occVars φ).getD i 0 := ⟨i, hi, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      set j := hex.choose
      have hj : j < L := hex.choose_spec.1
      have heq : (occVars φ).getD j 0 = (occVars φ).getD i 0 := hex.choose_spec.2
      have hmem1 : (2 * j + 1, 2 * i + 1) ∈ impEdges φ := by
        simp only [impEdges, List.mem_append, eqEdges, List.mem_flatMap, List.mem_range]
        right; exact ⟨j, hj, i, hi, by simp only [heq, ↓reduceIte]; simp⟩
      have hmem2 : (2 * i + 1, 2 * j + 1) ∈ impEdges φ := by
        simp only [impEdges, List.mem_append, eqEdges, List.mem_flatMap, List.mem_range]
        right; exact ⟨i, hi, j, hj, by simp only [heq.symm, ↓reduceIte]; simp⟩
      cases h1 : val (2 * j + 1) with
      | true => exact (hval_arc _ _ ⟨hmem1, by omega, by omega⟩ h1).symm
      | false =>
          cases h2 : val (2 * i + 1) with
          | false => rfl
          | true =>
              have := hval_arc _ _ ⟨hmem2, by omega, by omega⟩ h2
              rw [h1] at this; cases this
    have hf_lit : ∀ i < L, ∀ b : Bool,
        CNFLiteral.Satisfies f ((occVars φ).getD i 0, b) ↔ val (litV i b) = true := by
      intro i hi b
      cases b with
      | true =>
          simp only [CNFLiteral.Satisfies, litV, ↓reduceIte, hf_eq i hi]
      | false =>
          have hneg : val (litV i false) = !(val (litV i true)) := by
            have := hval_neg (litV i true) (by simp [litV]; omega)
            simpa [negV_litV] using this
          simp only [CNFLiteral.Satisfies, hf_eq i hi, hneg]
          simp only [litV, ↓reduceIte]
          cases val (2 * i + 1) <;> simp
    have hsat_f : CNF.Satisfies f φ := by
      have hsub : ∀ (o : ℕ) (ψ : CNF) (pre : List ℕ),
          pre ++ occVars ψ = occVars φ → pre.length = o →
          (∀ c ∈ ψ, c.length ≤ 2) → [] ∉ ψ →
          (∀ e ∈ clauseEdgesFrom o ψ, e ∈ impEdges φ) →
          CNF.Satisfies f ψ := by
        intro o ψ
        induction ψ generalizing o with
        | nil => intro _ _ _ _ _ _ c hc; cases hc
        | cons c cs ih =>
            intro pre hpre ho hcl hne_ψ hce c' hc'
            simp only [List.mem_cons] at hc'
            rcases hc' with heq | hc'
            · rw [heq]
              cases c with
              | nil => exact absurd (by simp) hne_ψ
              | cons l₁ t₁ =>
                  cases t₁ with
                  | nil =>
                      have ho_lt : o < L := by
                        have hlenL : L = (occVars φ).length := rfl
                        rw [hlenL, ← hpre, List.length_append, ho]
                        simp [occVars]
                      have hget0 : (occVars φ).getD o 0 = l₁.1 := by
                        rw [← hpre, List.getD_eq_getElem _ _ (by simp [occVars, ho])]
                        simp [occVars, ho]
                      have hedge0 : (litV o (!l₁.2), litV o l₁.2) ∈ impEdges φ :=
                        hce _ (by simp [clauseEdgesFrom])
                      refine ⟨l₁, by simp, ?_⟩
                      have hlt1 : litV o (!l₁.2) < 2 * L := by cases l₁.2 <;> simp [litV] <;> omega
                      have hlt2 : litV o l₁.2 < 2 * L := by cases l₁.2 <;> simp [litV] <;> omega
                      have hvt : val (litV o l₁.2) = true := by
                        cases hv : val (litV o l₁.2) with
                        | true => rfl
                        | false =>
                            have hvn : val (litV o (!l₁.2)) = true := by
                              rw [← negV_litV, hval_neg _ hlt2, hv]; rfl
                            have := hval_arc _ _ ⟨hedge0, hlt1, hlt2⟩ hvn
                            rw [hv] at this; cases this
                      have hsat0 := (hf_lit o ho_lt l₁.2).mpr hvt
                      rwa [hget0] at hsat0
                  | cons l₂ t₂ =>
                      cases t₂ with
                      | nil =>
                          have ho1_lt : o + 1 < L := by
                            have hlenL : L = (occVars φ).length := rfl
                            rw [hlenL, ← hpre, List.length_append, ho]
                            simp [occVars]
                          have hget0 : (occVars φ).getD o 0 = l₁.1 := by
                            rw [← hpre, List.getD_eq_getElem _ _ (by simp [occVars, ho])]
                            simp [occVars, ho]
                          have hget1 : (occVars φ).getD (o + 1) 0 = l₂.1 := by
                            rw [← hpre, List.getD_eq_getElem _ _ (by simp [occVars, ho])]
                            rw [List.getElem_append_right (by omega)]
                            simp [occVars, ho]
                          have hedge0 : (litV o (!l₁.2), litV (o + 1) l₂.2) ∈ impEdges φ :=
                            hce _ (by simp [clauseEdgesFrom])
                          have hlt1 : litV o (!l₁.2) < 2 * L := by
                            cases l₁.2 <;> simp [litV] <;> omega
                          have hlt2 : litV (o + 1) l₂.2 < 2 * L := by
                            cases l₂.2 <;> simp [litV] <;> omega
                          have hlt1' : litV o l₁.2 < 2 * L := by
                            cases l₁.2 <;> simp [litV] <;> omega
                          cases hv1 : val (litV o l₁.2) with
                          | true =>
                              refine ⟨l₁, by simp, ?_⟩
                              have := (hf_lit o (by omega) l₁.2).mpr hv1
                              rwa [hget0] at this
                          | false =>
                              have hvn : val (litV o (!l₁.2)) = true := by
                                rw [← negV_litV, hval_neg _ hlt1', hv1]; rfl
                              have hv2 := hval_arc _ _ ⟨hedge0, hlt1, hlt2⟩ hvn
                              refine ⟨l₂, by simp, ?_⟩
                              have := (hf_lit (o + 1) ho1_lt l₂.2).mpr hv2
                              rwa [hget1] at this
                      | cons l₃ t₃ =>
                          have := hcl (l₁ :: l₂ :: l₃ :: t₃) (by simp); simp at this
            · exact ih (o + c.length) (pre ++ c.map Prod.fst)
                (by simpa [occVars, List.append_assoc] using hpre) (by simp [ho])
                (fun x hx => hcl x (by simp [hx])) (fun h => hne_ψ (by simp [h]))
                (fun e he => hce e (by simp [clauseEdgesFrom, he])) c' hc'
      exact hsub 0 φ [] rfl rfl (fun c hc => (hlen c hc).1) hne
        (fun e he => by simp [impEdges, he])
    refine ⟨List.ofFn fun i : Fin n => f i.val, by simp, ?_⟩
    intro c hc
    obtain ⟨l, hl, hls⟩ := hsat_f c hc
    refine ⟨l, hl, ?_⟩
    have hlt : l.1 < n := (hlen c hc).2 l hl
    have hget : (List.ofFn fun i : Fin n => f i.val).getD l.1 false = f l.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hlt])]
      simp
    rw [CNFLiteral.Satisfies, hget]
    exact hls

/-! ### Part 2: Polynomial-time reduction from 2-SAT to `pathDecᶜ` -/

section Reduction

open MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP.Machine
open MetaMathlibExt.TM2Program Cslib.Complexity.Karp

private def encodeEdges (es : List (ℕ × ℕ)) : List Bool :=
  es.flatMap fun e => List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])

private def shiftEnc (off : ℕ) (bs : List Bool) : List Bool :=
  bs.flatMap fun b => if b then [true] else List.replicate off true ++ [false]

private theorem shiftEnc_append (off : ℕ) (a b : List Bool) :
    shiftEnc off (a ++ b) = shiftEnc off a ++ shiftEnc off b :=
  List.flatMap_append

private theorem shiftEnc_replicate_true (off u : ℕ) :
    shiftEnc off (List.replicate u true) = List.replicate u true := by
  induction u with
  | zero => rfl
  | succ u ih =>
      simp only [List.replicate_succ, shiftEnc, List.flatMap_cons, ↓reduceIte,
        List.singleton_append] at ih ⊢
      exact congrArg (true :: ·) ih

private theorem shiftEnc_encodeEdges (off : ℕ) (es : List (ℕ × ℕ)) :
    shiftEnc off (encodeEdges es) =
      encodeEdges (es.map fun e => (off + e.1, off + e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [encodeEdges, List.flatMap_cons, List.map_cons] at ih ⊢
      rw [shiftEnc_append, ih]
      congr 1
      rw [shiftEnc_append, shiftEnc_replicate_true]
      simp only [shiftEnc, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte]
      rw [List.flatMap_append, show (List.replicate e.2 true).flatMap
          (fun b => if b then [true] else List.replicate off true ++ [false]) =
          List.replicate e.2 true from shiftEnc_replicate_true off e.2]
      simp only [List.flatMap_cons, List.flatMap_nil, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      rw [← List.append_assoc,
        show List.replicate e.1 true ++ List.replicate off true =
          List.replicate (off + e.1) true by rw [← List.replicate_add, Nat.add_comm]]
      congr 1; congr 1
      rw [← List.append_assoc,
        show List.replicate e.2 true ++ List.replicate off true =
          List.replicate (off + e.2) true by rw [← List.replicate_add, Nat.add_comm]]

private theorem length_encodeEdges (es : List (ℕ × ℕ)) :
    (encodeEdges es).length = (es.map fun e => e.1 + e.2 + 2).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      rw [encodeEdges, List.flatMap_cons, List.length_append, ← encodeEdges, ih]
      simp only [List.map_cons, List.sum_cons, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate]
      omega

private theorem encodeP_eq_encodeEdges (s t n : ℕ) (es : List (ℕ × ℕ)) :
    encodeP s t n es =
      List.replicate s true ++ false :: (List.replicate t true ++ false ::
        (List.replicate n true ++ false :: encodeEdges es)) := rfl

private theorem encodeP_append (s t n : ℕ) (a b : List (ℕ × ℕ)) :
    encodeP s t n (a ++ b) = encodeP s t n a ++ encodeEdges b := by
  simp [encodeP_eq_encodeEdges, encodeEdges, List.flatMap_append, List.append_assoc]

private theorem pathDec_failPath : pathDec [false, false, true, false] = true := by
  have heq : encodeP 0 0 1 [] = [false, false, true, false] := rfl
  simp only [pathDec, decide_eq_true_eq]
  exact ⟨0, 0, 1, [], heq, by omega, by omega, Relation.ReflTransGen.refl⟩

private noncomputable def twoSatToPath (x : List Bool) : List Bool :=
  match bitDecode (α := ℕ × CNF) x with
  | none => [false, false, true, false]
  | some (n, φ) =>
      if (∀ clause ∈ φ, clause.length ≤ 2 ∧ ∀ l ∈ clause, l.1 < n) ∧ [] ∉ φ then
        let L := (occVars φ).length
        encodeP 0 1 (4 * L * L + 2) (bigEdges L (impEdges φ))
      else [false, false, true, false]

private theorem twoSatDec_eq_not_pathDec (x : List Bool) :
    twoSatDec x = !(pathDec (twoSatToPath x)) := by
  classical
  cases hd : bitDecode (α := ℕ × CNF) x with
  | none =>
      simp [twoSatDec, twoSatToPath, hd, pathDec_failPath]
  | some p =>
      rcases p with ⟨n, φ⟩
      by_cases hok : (∀ clause ∈ φ, clause.length ≤ 2 ∧ ∀ l ∈ clause, l.1 < n) ∧ [] ∉ φ
      · have hlen := hok.1
        have hne := hok.2
        have hred := twoSat_iff_not_big_reach n φ hlen hne
        simp only [twoSatDec, twoSatToPath, hd, eq_true hok, ↓reduceIte]
        have hpath : pathDec (encodeP 0 1 (4 * (occVars φ).length * (occVars φ).length + 2)
            (bigEdges (occVars φ).length (impEdges φ))) =
            decide (Relation.ReflTransGen
              (arc (4 * (occVars φ).length * (occVars φ).length + 2)
                (bigEdges (occVars φ).length (impEdges φ))) 0 1) := by
          simp only [pathDec, decide_eq_decide]
          constructor
          · rintro ⟨s, t, m, es, henc, _, _, hr⟩
            have hdec := congrArg decodeP henc
            rw [decodeP_encodeP, decodeP_encodeP] at hdec
            simp only [Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨rfl, rfl, rfl, rfl⟩
            exact hr
          · intro hr
            exact ⟨0, 1, 4 * (occVars φ).length * (occVars φ).length + 2,
              bigEdges (occVars φ).length (impEdges φ), rfl, by omega, by omega, hr⟩
        rw [hpath]
        by_cases hsat : ∃ assign : List Bool, assign.length = n ∧
            CNF.Satisfies (fun v => assign.getD v false) φ
        · have hnr : ¬ Relation.ReflTransGen
              (arc (4 * (occVars φ).length * (occVars φ).length + 2)
                (bigEdges (occVars φ).length (impEdges φ))) 0 1 := hred.mp hsat
          rw [decide_eq_true_eq.mpr ⟨hlen, hsat⟩, decide_eq_false_iff_not.mpr hnr]
          rfl
        · have hr : Relation.ReflTransGen
              (arc (4 * (occVars φ).length * (occVars φ).length + 2)
                (bigEdges (occVars φ).length (impEdges φ))) 0 1 := by
            by_contra hnr
            exact hsat (hred.mpr hnr)
          rw [decide_eq_false_iff_not.mpr (fun h => hsat h.2), decide_eq_true_eq.mpr hr]
          rfl
      · simp only [twoSatDec, twoSatToPath, hd, hok, ↓reduceIte, pathDec_failPath, Bool.not_true]
        rw [decide_eq_false_iff_not]
        rintro ⟨hlen, ⟨assign, _, hsat⟩⟩
        apply hok
        refine ⟨hlen, ?_⟩
        intro hnil
        obtain ⟨l, hl, _⟩ := hsat [] hnil
        cases hl

end Reduction

/-! ### Part 3: Polynomial-time `Op` encoder computing `twoSatToPath` -/

namespace TwoSatToPath

open Cslib.Logic.LegacyPL Cslib.Complexity.Path Cslib.Complexity.Karp
open Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP.Machine
open MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP.Machine.Code
open MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP.Machine.Code.Partial
open Polynomial

inductive TK
  | input | bound | raw | clause | lit | v1 | v2 | testA | testB
  | oCnt | varsRev | varsF | varsI | varsJ | iCnt | jCnt
  | edgesRev | edges | edgesB | base | twoL | kCnt | outRev | out
  deriving DecidableEq

instance : Fintype TK := Fintype.ofList
  [.input, .bound, .raw, .clause, .lit, .v1, .v2, .testA, .testB,
   .oCnt, .varsRev, .varsF, .varsI, .varsJ, .iCnt, .jCnt,
   .edgesRev, .edges, .edgesB, .base, .twoL, .kCnt, .outRev, .out]
  (fun k => by cases k <;> decide)

local infixr:55 " ⇢ " => Op.bind
noncomputable def tseq {A : Type} (p : Op TK Unit) (q : Op TK A) := Op.bind p (fun _ => q)
local infixr:55 " ▷▷ " => tseq

def treq (b : Bool) : Op TK Unit := if b then Op.pure () else Op.fail

def optPush (k : TK) (b : Bool) : Op TK Unit :=
  if b then Op.push k true else Op.pure ()

noncomputable def emitPair (u1 u2 : Op TK Unit) (dst : TK) : Op TK Unit :=
  u1 ▷▷ Op.push dst false ▷▷ u2 ▷▷ Op.push dst false

noncomputable def tInit : Op TK Unit :=
  Op.split .input .raw ▷▷ Op.norm .raw .bound

noncomputable def readCheckedLit (vDst : TK) (hv1 : vDst ≠ .raw := by decide)
    (hv2 : vDst ≠ .testA := by decide) : Op TK Bool :=
  Op.split .clause .lit ▷▷ Op.split .lit .raw ▷▷ Op.singleton .lit ⇢ fun b =>
  Op.norm .raw vDst (hab := hv1.symm) ▷▷ Op.copy .bound .testB ▷▷
  Op.copy vDst .testA (hab := hv2) ▷▷
  Op.lt .testA .testB ⇢ fun below =>
  treq below ▷▷ Op.pure b

noncomputable def stepParse : Op TK Bool :=
  Op.empty .input ⇢ fun done =>
  if done then Op.pure false
  else
    Op.split .input .clause ▷▷
    readCheckedLit .v1 ⇢ fun b1 =>
    Op.frameOut .v1 .varsRev ▷▷
    Op.empty .clause ⇢ fun isUnit =>
    if isUnit then
      emitPair
        (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷ optPush .edgesRev (!b1))
        (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷ optPush .edgesRev b1)
        .edgesRev ▷▷
      Op.push .oCnt true ▷▷ Op.pure true
    else
      readCheckedLit .v2 ⇢ fun b2 =>
      Op.empty .clause ⇢ fun doneCl =>
      treq doneCl ▷▷
      Op.frameOut .v2 .varsRev ▷▷
      emitPair
        (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷ optPush .edgesRev (!b1))
        (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
          Op.push .edgesRev true ▷▷ Op.push .edgesRev true ▷▷ optPush .edgesRev b2)
        .edgesRev ▷▷
      emitPair
        (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
          Op.push .edgesRev true ▷▷ Op.push .edgesRev true ▷▷ optPush .edgesRev (!b2))
        (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷ optPush .edgesRev b1)
        .edgesRev ▷▷
      Op.push .oCnt true ▷▷ Op.push .oCnt true ▷▷ Op.pure true

noncomputable def stepEqInner : Op TK Bool :=
  Op.empty .varsJ ⇢ fun done =>
  if done then Op.pure false
  else
    Op.split .varsJ .v2 ▷▷
    Op.copy .v1 .testA ▷▷ Op.copy .v2 .testB ▷▷ Op.lt .testA .testB ⇢ fun lt1 =>
    Op.copy .v2 .testA ▷▷ Op.copy .v1 .testB ▷▷ Op.lt .testA .testB ⇢ fun lt2 =>
    Op.drain .v2 ▷▷
    (if !lt1 && !lt2 then
      emitPair
        (Op.copy .iCnt .edgesRev ▷▷ Op.copy .iCnt .edgesRev)
        (Op.copy .jCnt .edgesRev ▷▷ Op.copy .jCnt .edgesRev)
        .edgesRev ▷▷
      emitPair
        (Op.copy .iCnt .edgesRev ▷▷ Op.copy .iCnt .edgesRev ▷▷ Op.push .edgesRev true)
        (Op.copy .jCnt .edgesRev ▷▷ Op.copy .jCnt .edgesRev ▷▷ Op.push .edgesRev true)
        .edgesRev
     else Op.pure ()) ▷▷
    Op.push .jCnt true ▷▷ Op.pure true

noncomputable def eqOuterPrep : Op TK Bool :=
  Op.empty .varsI ⇢ fun done =>
  if done then Op.pure false
  else Op.split .varsI .v1 ▷▷ Op.copy .varsF .varsJ ▷▷ Op.pure true

noncomputable def eqOuterFin : Op TK Bool :=
  Op.drain .v1 ▷▷ Op.drain .jCnt ▷▷ Op.push .iCnt true ▷▷ Op.pure true

noncomputable def stepEqOuter : P (Option TK) Bool :=
  Partial.bind eqOuterPrep.code fun cont =>
    if cont then
      Partial.bind (Partial.iterate stepEqInner.code) fun _ => eqOuterFin.code
    else Partial.pure false

noncomputable def prepEq : Op TK Unit :=
  Op.move .varsRev .varsF ▷▷ Op.copy .varsF .varsI

noncomputable def prepBigHeader : Op TK Unit :=
  Op.move .edgesRev .edges ▷▷
  Op.copy .oCnt .twoL ▷▷ Op.copy .oCnt .twoL ▷▷
  Op.push .outRev false ▷▷
  Op.push .outRev true ▷▷ Op.push .outRev false ▷▷
  Op.push .outRev true ▷▷ Op.push .outRev true ▷▷
  Op.copy .oCnt .raw

noncomputable def stepV : Op TK Bool :=
  Op.pop .raw ⇢ fun ob =>
  match ob with
  | none => Op.pure false
  | some _ => Op.copy .twoL .outRev ▷▷ Op.copy .twoL .outRev ▷▷ Op.pure true

noncomputable def prepBigLoop : Op TK Unit :=
  Op.push .outRev false ▷▷
  Op.push .base true ▷▷ Op.push .base true ▷▷
  Op.copy .oCnt .raw

noncomputable def stepShift : Op TK Bool :=
  Op.pop .edgesB ⇢ fun ob =>
  match ob with
  | none => Op.pure false
  | some true => Op.push .outRev true ▷▷ Op.pure true
  | some false => Op.copy .base .outRev ▷▷ Op.push .outRev false ▷▷ Op.pure true

noncomputable def bigKPre : Op TK Bool :=
  Op.pop .raw ⇢ fun ob =>
  match ob with
  | none => Op.pure false
  | some _ =>
      emitPair
        (Op.pure ())
        (Op.copy .base .outRev ▷▷ Op.copy .kCnt .outRev ▷▷ Op.copy .kCnt .outRev)
        .outRev ▷▷
      emitPair
        (Op.copy .base .outRev ▷▷ Op.copy .kCnt .outRev ▷▷ Op.copy .kCnt .outRev ▷▷
          Op.push .outRev true)
        (Op.copy .base .outRev ▷▷ Op.copy .twoL .outRev ▷▷ Op.copy .kCnt .outRev ▷▷
          Op.copy .kCnt .outRev ▷▷ Op.push .outRev true)
        .outRev ▷▷
      emitPair
        (Op.copy .base .outRev ▷▷ Op.copy .twoL .outRev ▷▷ Op.copy .kCnt .outRev ▷▷
          Op.copy .kCnt .outRev)
        (Op.push .outRev true)
        .outRev ▷▷
      Op.copy .edges .edgesB ▷▷ Op.pure true

noncomputable def bigKMid : Op TK Unit :=
  Op.copy .twoL .base ▷▷ Op.copy .edges .edgesB

noncomputable def bigKPost : Op TK Bool :=
  Op.copy .twoL .base ▷▷ Op.push .kCnt true ▷▷ Op.pure true

noncomputable def stepBigK : P (Option TK) Bool :=
  Partial.bind bigKPre.code fun cont =>
    if cont then
      Partial.bind (Partial.iterate stepShift.code) fun _ =>
        Partial.bind bigKMid.code fun _ =>
          Partial.bind (Partial.iterate stepShift.code) fun _ => bigKPost.code
    else Partial.pure false

noncomputable def finishOut : Op TK Unit :=
  Op.move .outRev .out

noncomputable def twoSatProg : P (Option TK) Unit :=
  Partial.bind tInit.code fun _ =>
  Partial.bind (Partial.iterate stepParse.code) fun _ =>
  Partial.bind prepEq.code fun _ =>
  Partial.bind (Partial.iterate stepEqOuter) fun _ =>
  Partial.bind prepBigHeader.code fun _ =>
  Partial.bind (Partial.iterate stepV.code) fun _ =>
  Partial.bind prepBigLoop.code fun _ =>
  Partial.bind (Partial.iterate stepBigK) fun _ =>
  finishOut.code

private structure TS where
  inp : List Bool := []
  bound : List Bool := []
  raw : List Bool := []
  clause : List Bool := []
  lit : List Bool := []
  v1 : List Bool := []
  v2 : List Bool := []
  testA : List Bool := []
  testB : List Bool := []
  oCnt : List Bool := []
  varsRev : List Bool := []
  varsF : List Bool := []
  varsI : List Bool := []
  varsJ : List Bool := []
  iCnt : List Bool := []
  jCnt : List Bool := []
  edgesRev : List Bool := []
  edges : List Bool := []
  edgesB : List Bool := []
  base : List Bool := []
  twoL : List Bool := []
  kCnt : List Bool := []
  outRev : List Bool := []
  out : List Bool := []

private def TS.st (s : TS) : Store TK
  | .input => s.inp | .bound => s.bound | .raw => s.raw | .clause => s.clause
  | .lit => s.lit | .v1 => s.v1 | .v2 => s.v2 | .testA => s.testA | .testB => s.testB
  | .oCnt => s.oCnt | .varsRev => s.varsRev | .varsF => s.varsF | .varsI => s.varsI
  | .varsJ => s.varsJ | .iCnt => s.iCnt | .jCnt => s.jCnt | .edgesRev => s.edgesRev
  | .edges => s.edges | .edgesB => s.edgesB | .base => s.base | .twoL => s.twoL
  | .kCnt => s.kCnt | .outRev => s.outRev | .out => s.out

private def encVars (vs : List ℕ) : List Bool :=
  vs.flatMap fun v => delimit (Computability.encodeNat v)

private theorem encVars_nil : encVars [] = [] := rfl

private theorem encVars_cons (v : ℕ) (vs : List ℕ) :
    encVars (v :: vs) = delimit (Computability.encodeNat v) ++ encVars vs := rfl

private theorem encVars_append (a b : List ℕ) :
    encVars (a ++ b) = encVars a ++ encVars b :=
  List.flatMap_append

private theorem encodeEdges_nil : encodeEdges [] = [] := rfl

private theorem encodeEdges_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    encodeEdges (e :: es) =
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: encodeEdges es) := by
  simp [encodeEdges, List.append_assoc]

private theorem encodeEdges_append (a b : List (ℕ × ℕ)) :
    encodeEdges (a ++ b) = encodeEdges a ++ encodeEdges b :=
  List.flatMap_append

private theorem encodeEdges_singleton_rev (a b : ℕ) :
    (encodeEdges [(a, b)]).reverse =
      false :: (List.replicate b true ++ false :: List.replicate a true) := by
  simp [encodeEdges, List.reverse_append, List.reverse_replicate, List.append_assoc]

private theorem eval_tseq {A : Type} (p : Op TK Unit) (q : Op TK A) (S : Store TK) :
    (p ▷▷ q).eval S = (p.eval S).bind (fun (_, T) => q.eval T) := rfl

private theorem bitDecode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (y : List Bool) :
    bitDecode (α := α × β) y =
      match undelimit y with
      | none => none
      | some (p, r) =>
          match bitDecode (α := α) p, bitDecode (α := β) r with
          | some a, some b => some (a, b)
          | _, _ => none := by
  unfold bitDecode BitstringEncoding.instProd
  rfl

private theorem pairNat_decode {α : Type} [BitstringEncoding α] (y : List Bool) :
    bitDecode (α := ℕ × α) y =
      (undelimit y).bind fun (p, r) =>
        (bitDecode (α := α) r).map (Computability.decodeNat p, ·) := by
  rw [bitDecode_prod_eq]
  cases hu : undelimit y with
  | none => rfl
  | some v =>
      obtain ⟨p, r⟩ := v
      have hn : bitDecode (α := ℕ) p = some (Computability.decodeNat p) := rfl
      cases hr : bitDecode (α := α) r <;> simp [hn, hr]

private theorem list_decode_cons {α : Type} [BitstringEncoding α] {x : List Bool} (hx : x ≠ []) :
    bitDecode (α := List α) x =
      (undelimit x).bind fun (p, r) =>
        (bitDecode (α := α) p).bind fun a => (bitDecode (α := List α) r).map (a :: ·) := by
  cases hu : undelimit x with
  | none => exact decode_list_none_of_undelimit_none hx hu
  | some v =>
      obtain ⟨p, r⟩ := v
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu, decode_list_delimit]
      rfl

private def getLit (c : List Bool) : Option ((ℕ × Bool) × List Bool) :=
  (undelimit c).bind fun (p, r) => (bitDecode (α := ℕ × Bool) p).map (·, r)

private theorem decode_clause_nil_iff (x : List Bool) :
    bitDecode (α := CNFClause) x = some [] ↔ x = [] := by
  cases x with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons b t =>
      rw [list_decode_cons (by simp)]
      simp [Option.bind_eq_some_iff, Option.map_eq_some_iff]

private theorem decode_clause_getLit {x : List Bool} (hx : x ≠ []) :
    bitDecode (α := CNFClause) x =
      (getLit x).bind fun (l, r) => (bitDecode (α := CNFClause) r).map (l :: ·) := by
  rw [list_decode_cons hx]
  cases hu : undelimit x with
  | none => simp [getLit, hu]
  | some v =>
      obtain ⟨p, r⟩ := v
      cases hd : bitDecode (α := ℕ × Bool) p <;> simp [getLit, hu, hd]

private theorem tInit_eval (x : List Bool) :
    tInit.eval ({ inp := x } : TS).st =
      (undelimit x).map fun (p, r) =>
        ((), ({ inp := r, bound := normalizeNat p } : TS).st) := by
  cases hu : undelimit x with
  | none => simp [tInit, eval_tseq, Op.split, TS.st, hu]
  | some v =>
      obtain ⟨p, r⟩ := v
      simp only [tInit, eval_tseq, Op.split, Op.norm, put2, TS.st, hu, Option.map_some,
        Option.bind_some, List.append_nil, Option.some.injEq, Prod.mk.injEq, true_and]
      funext k; cases k <;> simp [TS.st]

private theorem readCheckedLit_eval_v1 (s : TS) (n : ℕ)
    (hb : s.bound = Computability.encodeNat n) (hr : s.raw = []) (hl : s.lit = [])
    (hv : s.v1 = []) (ha : s.testA = []) (htb : s.testB = []) :
    (readCheckedLit .v1).eval s.st =
      (getLit s.clause).bind fun (l, r) =>
        if l.1 < n then
          some (l.2, ({ s with clause := r, v1 := Computability.encodeNat l.1 } : TS).st)
        else none := by
  cases h1 : undelimit s.clause with
  | none => simp [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, getLit, TS.st, h1]
  | some v =>
      obtain ⟨p, r⟩ := v
      cases h2 : undelimit p with
      | none =>
          simp [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, getLit, pairNat_decode,
            TS.st, put2, hl, hr, h1, h2]
      | some w =>
          obtain ⟨q, rem⟩ := w
          cases h3 : bitDecode (α := Bool) rem with
          | none =>
              simp [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, Op.singleton, getLit,
                pairNat_decode, TS.st, put2, hl, hr, h1, h2, h3]
          | some b =>
              by_cases hlt : Computability.decodeNat q < n
              · simp only [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, Op.singleton,
                  Op.norm, Op.copy, Op.lt, treq, Op.pure, put2, TS.st, hl, hr, hv, ha,
                  htb, hb, h1, h2, h3, List.append_nil, normalizeNat_eq_encode_decode,
                  TM2Recursive.bitsVal_encodeNat, hlt, ↓reduceIte, decide_true,
                  Option.map_some, Option.bind_some, Function.update_self, Function.update_idem,
                  Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, getLit,
                  pairNat_decode, Option.some.injEq, Prod.mk.injEq, true_and]
                funext k; cases k <;> simp [TS.st, hb]
              · simp only [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, Op.singleton,
                  Op.norm, Op.copy, Op.lt, treq, Op.fail, put2, TS.st, hl, hr, hv, ha,
                  htb, hb, h1, h2, h3, List.append_nil, normalizeNat_eq_encode_decode,
                  TM2Recursive.bitsVal_encodeNat, hlt, ↓reduceIte, decide_false,
                  Bool.false_eq_true, Option.map_some, Option.bind_some, Option.bind_none,
                  Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
                  not_false_eq_true, getLit, pairNat_decode]

private theorem readCheckedLit_eval_v2 (s : TS) (n : ℕ)
    (hb : s.bound = Computability.encodeNat n) (hr : s.raw = []) (hl : s.lit = [])
    (hv : s.v2 = []) (ha : s.testA = []) (htb : s.testB = []) :
    (readCheckedLit .v2).eval s.st =
      (getLit s.clause).bind fun (l, r) =>
        if l.1 < n then
          some (l.2, ({ s with clause := r, v2 := Computability.encodeNat l.1 } : TS).st)
        else none := by
  cases h1 : undelimit s.clause with
  | none => simp [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, getLit, TS.st, h1]
  | some v =>
      obtain ⟨p, r⟩ := v
      cases h2 : undelimit p with
      | none =>
          simp [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, getLit, pairNat_decode,
            TS.st, put2, hl, hr, h1, h2]
      | some w =>
          obtain ⟨q, rem⟩ := w
          cases h3 : bitDecode (α := Bool) rem with
          | none =>
              simp [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, Op.singleton, getLit,
                pairNat_decode, TS.st, put2, hl, hr, h1, h2, h3]
          | some b =>
              by_cases hlt : Computability.decodeNat q < n
              · simp only [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, Op.singleton,
                  Op.norm, Op.copy, Op.lt, treq, Op.pure, put2, TS.st, hl, hr, hv, ha,
                  htb, hb, h1, h2, h3, List.append_nil, normalizeNat_eq_encode_decode,
                  TM2Recursive.bitsVal_encodeNat, hlt, ↓reduceIte, decide_true,
                  Option.map_some, Option.bind_some, Function.update_self, Function.update_idem,
                  Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, getLit,
                  pairNat_decode, Option.some.injEq, Prod.mk.injEq, true_and]
                funext k; cases k <;> simp [TS.st, hb]
              · simp only [readCheckedLit, eval_tseq, Op.eval_bind, Op.split, Op.singleton,
                  Op.norm, Op.copy, Op.lt, treq, Op.fail, put2, TS.st, hl, hr, hv, ha,
                  htb, hb, h1, h2, h3, List.append_nil, normalizeNat_eq_encode_decode,
                  TM2Recursive.bitsVal_encodeNat, hlt, ↓reduceIte, decide_false,
                  Bool.false_eq_true, Option.map_some, Option.bind_some, Option.bind_none,
                  Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
                  not_false_eq_true, getLit, pairNat_decode]

private def parseState (inp : List Bool) (n o : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) : TS :=
  { inp := inp
    bound := Computability.encodeNat n
    oCnt := List.replicate o true
    varsRev := (encVars vs).reverse
    edgesRev := (encodeEdges es).reverse }

private theorem stepParse_eval_nil (n o : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    stepParse.eval (parseState [] n o vs es).st = some (false, (parseState [] n o vs es).st) := by
  simp [stepParse, Op.eval_bind, Op.empty, Op.pure, parseState, TS.st]

private theorem optPush_edgesRev_eval (S : Store TK) (b : Bool) :
    (optPush .edgesRev b).eval S =
      some ((), Function.update S .edgesRev
        (List.replicate (if b then 1 else 0) true ++ S .edgesRev)) := by
  cases b <;> simp [optPush, Op.push, Op.pure]

private theorem stepParse_eval_cons (inp : List Bool) (hne : inp ≠ []) (n o : ℕ)
    (vs : List ℕ) (es : List (ℕ × ℕ)) :
    stepParse.eval (parseState inp n o vs es).st =
      (undelimit inp).bind fun (cl, rem) =>
        (bitDecode (α := CNFClause) cl).bind fun c =>
          if c.length ≤ 2 ∧ c ≠ [] ∧ ∀ l ∈ c, l.1 < n then
            some (true,
              (parseState rem n (o + c.length) (vs ++ c.map Prod.fst)
                (es ++ clauseEdgesFrom o [c])).st)
          else none := by
  have hne' : inp.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  cases hu : undelimit inp with
  | none =>
      simp [stepParse, eval_tseq, Op.eval_bind, Op.empty, Op.split, parseState, TS.st, hne', hu]
  | some pr =>
      obtain ⟨cl, rem⟩ := pr
      have hpre : stepParse.eval (parseState inp n o vs es).st =
          ((readCheckedLit .v1).eval ({ parseState rem n o vs es with clause := cl }).st).bind
            fun (b1, T1) =>
              (Op.frameOut .v1 .varsRev ▷▷ Op.empty .clause ⇢ fun isUnit =>
                if isUnit then
                  emitPair
                    (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
                      optPush .edgesRev (!b1))
                    (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
                      optPush .edgesRev b1)
                    .edgesRev ▷▷
                  Op.push .oCnt true ▷▷ Op.pure true
                else
                  readCheckedLit .v2 ⇢ fun b2 =>
                  Op.empty .clause ⇢ fun doneCl =>
                  treq doneCl ▷▷
                  Op.frameOut .v2 .varsRev ▷▷
                  emitPair
                    (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
                      optPush .edgesRev (!b1))
                    (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
                      Op.push .edgesRev true ▷▷ Op.push .edgesRev true ▷▷
                      optPush .edgesRev b2)
                    .edgesRev ▷▷
                  emitPair
                    (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
                      Op.push .edgesRev true ▷▷ Op.push .edgesRev true ▷▷
                      optPush .edgesRev (!b2))
                    (Op.copy .oCnt .edgesRev ▷▷ Op.copy .oCnt .edgesRev ▷▷
                      optPush .edgesRev b1)
                    .edgesRev ▷▷
                  Op.push .oCnt true ▷▷ Op.push .oCnt true ▷▷ Op.pure true).eval T1 := by
        simp only [stepParse, eval_tseq, Op.eval_bind, Op.empty, Op.split, parseState, TS.st,
          hne', Bool.false_eq_true, ↓reduceIte, hu, Option.map_some, Option.bind_some, put2,
          List.append_nil]
        congr 2; funext k; cases k <;> simp [TS.st]
      rw [hpre, readCheckedLit_eval_v1 _ n rfl rfl rfl rfl rfl rfl]
      simp only [Option.bind_some]
      by_cases hcl0 : cl = []
      · subst hcl0
        have hgl : getLit [] = none := rfl
        have hdec : bitDecode (α := CNFClause) [] = some [] := rfl
        simp [hgl, hdec]
      · rw [decode_clause_getLit hcl0]
        cases hg1 : getLit cl with
        | none => simp
        | some lr1 =>
            obtain ⟨l1, r1⟩ := lr1
            by_cases hl1 : l1.1 < n
            · simp only [hl1, ↓reduceIte, Option.bind_some]
              by_cases hr1 : r1 = []
              · subst hr1
                have hdec0 : bitDecode (α := CNFClause) [] = some [] := rfl
                have hone2 : (1 : ℕ) ≤ 2 := by omega
                simp only [hdec0, Option.map_some, Option.bind_some, List.length_singleton,
                  hone2, ne_eq, reduceCtorEq, not_false_eq_true, List.mem_singleton,
                  forall_eq, hl1, and_self, ↓reduceIte]
                have hstep1 : (Op.frameOut .v1 .varsRev).eval
                    ({ parseState rem n o vs es with
                      clause := [], v1 := Computability.encodeNat l1.1 }).st =
                    some ((), ({ parseState rem n o vs es with
                      varsRev := (encVars (vs ++ [l1.1])).reverse }).st) := by
                  simp only [Op.frameOut, put2, parseState, TS.st, encVars_append, encVars_cons,
                    encVars_nil, List.append_nil, List.reverse_append, Option.some.injEq,
                    Prod.mk.injEq, true_and]
                  funext k; cases k <;> simp [TS.st]
                rw [eval_tseq, hstep1]
                simp only [Option.bind_some, Op.eval_bind, Op.empty, TS.st, parseState,
                  List.isEmpty_nil, ↓reduceIte, eval_tseq,
                  emitPair, Op.copy, Op.push, Op.pure, optPush_edgesRev_eval,
                  Option.some.injEq, Prod.mk.injEq, true_and]
                funext k
                cases k with
                | oCnt =>
                    simp [TS.st, List.replicate_succ]
                | edgesRev =>
                    have hrep2 : ∀ (a b : ℕ) (l : List Bool),
                        List.replicate a true ++ (List.replicate b true ++ l) =
                          List.replicate (a + b) true ++ l :=
                      fun a b l => by rw [← List.append_assoc, ← List.replicate_add]
                    simp only [TS.st, Function.update_self, Function.update_of_ne, ne_eq,
                      reduceCtorEq, not_false_eq_true, clauseEdgesFrom, List.append_nil,
                      encodeEdges_append, List.reverse_append, encodeEdges_singleton_rev, litV]
                    cases l1.2 <;>
                      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                        List.append_assoc, List.cons_append, List.nil_append, List.replicate_zero,
                        Nat.add_zero, hrep2, show 2 * o = o + o by omega,
                        show 1 + (o + o) = o + o + 1 by omega]
                | _ =>
                    simp [TS.st]
              · have hne1 : r1.isEmpty = false := List.isEmpty_eq_false_iff.mpr hr1
                have hstep1 : (Op.frameOut .v1 .varsRev).eval
                    ({ parseState rem n o vs es with
                      clause := r1, v1 := Computability.encodeNat l1.1 }).st =
                    some ((), ({ parseState rem n o vs es with
                      clause := r1, varsRev := (encVars (vs ++ [l1.1])).reverse }).st) := by
                  simp only [Op.frameOut, put2, parseState, TS.st, encVars_append, encVars_cons,
                    encVars_nil, List.append_nil, List.reverse_append, Option.some.injEq,
                    Prod.mk.injEq, true_and]
                  funext k; cases k <;> simp [TS.st]
                rw [decode_clause_getLit hr1]
                rw [eval_tseq, hstep1]
                simp only [Option.bind_some, Op.eval_bind, Op.empty, TS.st, hne1,
                  Bool.false_eq_true, ↓reduceIte]
                rw [readCheckedLit_eval_v2 ({ parseState rem n o vs es with
                  clause := r1, varsRev := (encVars (vs ++ [l1.1])).reverse })
                  n rfl rfl rfl rfl rfl rfl]
                cases hg2 : getLit r1 with
                | none => simp
                | some lr2 =>
                    obtain ⟨l2, r2⟩ := lr2
                    by_cases hl2 : l2.1 < n
                    · simp only [hl2, ↓reduceIte, Option.bind_some]
                      by_cases hr2 : r2 = []
                      · subst hr2
                        have hdec0 : bitDecode (α := CNFClause) [] = some [] := rfl
                        simp only [hdec0, Option.map_some, Option.bind_some, List.length_cons,
                          List.length_nil, le_refl, ne_eq, reduceCtorEq, not_false_eq_true,
                          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
                          hl1, hl2, and_self, ↓reduceIte, eval_tseq, treq,
                          Op.pure, Op.frameOut, emitPair, Op.copy, Op.push, optPush_edgesRev_eval,
                          put2, parseState, TS.st, List.isEmpty_nil, Option.some.injEq,
                          Prod.mk.injEq, true_and]
                        funext k
                        cases k with
                        | oCnt =>
                            simp [TS.st, List.replicate_succ]
                        | varsRev =>
                            simp [TS.st, encVars_append, encVars_cons, encVars_nil,
                              List.reverse_append, List.append_assoc]
                        | edgesRev =>
                            simp only [TS.st, Function.update_self, Function.update_of_ne, ne_eq,
                              reduceCtorEq, not_false_eq_true, clauseEdgesFrom, List.append_nil,
                              encodeEdges_append, encodeEdges_cons, encodeEdges_nil,
                              List.reverse_append, List.reverse_cons, List.reverse_nil,
                              List.reverse_replicate, litV]
                            have hrep2 : ∀ (a b : ℕ) (l : List Bool),
                                List.replicate a true ++ (List.replicate b true ++ l) =
                                  List.replicate (a + b) true ++ l :=
                              fun a b l => by rw [← List.append_assoc, ← List.replicate_add]
                            have hpush : ∀ (m : ℕ) (l : List Bool),
                                true :: (List.replicate m true ++ l) =
                                  List.replicate (1 + m) true ++ l :=
                              fun m l => by simp [Nat.one_add, List.replicate_succ]
                            cases l1.2 <;> cases l2.2 <;>
                              simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                                ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
                                List.replicate_zero, Nat.add_zero, hpush, hrep2,
                                show 2 * o = o + o by omega,
                                show 2 * (o + 1) = 1 + (1 + (o + o)) by omega,
                                show o + o + 1 = 1 + (o + o) by omega,
                                show 1 + (1 + (o + o)) + 1 = 1 + (1 + (1 + (o + o))) by omega]
                        | _ => simp [TS.st]
                      · have hne2 : r2.isEmpty = false := List.isEmpty_eq_false_iff.mpr hr2
                        simp only [eval_tseq, treq, Op.fail, TS.st, hne2,
                          Bool.false_eq_true, ↓reduceIte, Option.bind_none]
                        cases hdec2 : bitDecode (α := CNFClause) r2 with
                        | none => rfl
                        | some rest =>
                            have hrest_ne : rest ≠ [] := by
                              intro h; subst h
                              exact hr2 ((decode_clause_nil_iff r2).mp hdec2)
                            have hlen3 : ¬ (rest.length + 1 + 1 ≤ 2) := by
                              cases rest with
                              | nil => exact absurd rfl hrest_ne
                              | cons _ _ => simp
                            simp [hlen3]
                    · simp only [Option.bind_some, hl2, ↓reduceIte, Option.bind_none]
                      cases bitDecode (α := CNFClause) r2 with
                      | none => rfl
                      | some rest => simp [hl2]
            · simp only [Option.bind_some, hl1, ↓reduceIte, Option.bind_none]
              cases bitDecode (α := CNFClause) r1 with
              | none => rfl
              | some rest => simp [hl1]

private theorem length_encVars_le (vs : List ℕ) (n : ℕ) (h : ∀ v ∈ vs, v < n)
    (hn : ∀ v < n, (Computability.encodeNat v).length ≤ (Computability.encodeNat n).length) :
    (encVars vs).length ≤ vs.length * (2 * (Computability.encodeNat n).length + 1) := by
  induction vs with
  | nil => simp [encVars]
  | cons v vs ih =>
      simp only [encVars_cons, List.length_append, length_delimit, List.length_cons]
      have hv := hn v (h v (by simp))
      have hrest := ih (fun u hu => h u (by simp [hu]))
      nlinarith

private theorem length_encodeNat_mono {a b : ℕ} (h : a ≤ b) :
    (Computability.encodeNat a).length ≤ (Computability.encodeNat b).length := by
  rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le_size h

private theorem fit_parseState {inp : List Bool} {n o : ℕ} {vs : List ℕ} {es : List (ℕ × ℕ)}
    {N : ℕ} (hi : inp.length ≤ N) (hb : (Computability.encodeNat n).length ≤ N)
    (ho : o ≤ N) (hv : (encVars vs).length ≤ N) (he : (encodeEdges es).length ≤ N) :
    fit (parseState inp n o vs es).st N := by
  rw [BinaryNatEncoding.length_encodeNat] at hb
  intro k
  cases k <;> simp [parseState, TS.st, hi, hb, ho, hv, he]

private theorem parseLoop_works (N0 : ℕ) (n : ℕ)
    (hbn : (Computability.encodeNat n).length ≤ N0) :
    ∀ (inp : List Bool) (o : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)),
      inp.length ≤ N0 → o + inp.length ≤ N0 →
      vs.length = o → (∀ v ∈ vs, v < n) →
      (∀ e ∈ es, e.1 < 2 * o ∧ e.2 < 2 * o) → es.length ≤ o →
      let M := 4 * N0 * N0 + 4 * N0 + 10
      match bitDecode (α := CNF) inp with
      | some φ =>
          if (∀ c ∈ φ, c.length ≤ 2 ∧ ∀ l ∈ c, l.1 < n) ∧ [] ∉ φ then
            Works (Partial.iterate stepParse.code) ((inp.length + 1) * (stepParse.C * (M + 1)))
              (workspace (parseState inp n o vs es).st)
              (some ((), workspace (parseState [] n (o + (occVars φ).length)
                (vs ++ occVars φ) (es ++ clauseEdgesFrom o φ)).st))
          else
            Works (Partial.iterate stepParse.code) ((inp.length + 1) * (stepParse.C * (M + 1)))
              (workspace (parseState inp n o vs es).st) none
      | none =>
          Works (Partial.iterate stepParse.code) ((inp.length + 1) * (stepParse.C * (M + 1)))
            (workspace (parseState inp n o vs es).st) none := by
  intro inp
  induction hlen : inp.length using Nat.strong_induction_on generalizing inp with
  | ind L ih =>
      intro o vs es hL hO hvsLen hvsB hesB hesLen
      dsimp only
      set M := 4 * N0 * N0 + 4 * N0 + 10
      have hfit : fit (parseState inp n o vs es).st M := by
        refine fit_parseState (by omega) (by omega) (by omega) ?_ ?_
        · have hv := length_encVars_le vs n hvsB (fun v hv => length_encodeNat_mono (by omega))
          have : o * (2 * N0 + 1) ≤ M := by dsimp only [M]; nlinarith
          have : (encVars vs).length ≤ o * (2 * N0 + 1) := by
            calc (encVars vs).length
                ≤ vs.length * (2 * (Computability.encodeNat n).length + 1) := hv
              _ = o * (2 * (Computability.encodeNat n).length + 1) := by rw [hvsLen]
              _ ≤ o * (2 * N0 + 1) := Nat.mul_le_mul_left o (by omega)
          omega
        · rw [length_encodeEdges]
          have hsum : (es.map fun e => e.1 + e.2 + 2).sum ≤ es.length * (4 * o + 2) := by
            have hle : ∀ a ∈ es.map (fun e => e.1 + e.2 + 2), a ≤ 4 * o + 2 := by
              intro a ha
              rw [List.mem_map] at ha
              obtain ⟨e, he, rfl⟩ := ha
              have := hesB e he; omega
            have := List.sum_le_length_nsmul _ (4 * o + 2) hle
            simpa using this
          have : es.length * (4 * o + 2) ≤ M := by dsimp only [M]; nlinarith
          omega
      have hstep := stepParse.run (parseState inp n o vs es).st M hfit
      cases inp with
      | nil =>
          simp only [List.length_nil] at hlen
          subst hlen
          have hdec0 : bitDecode (α := CNF) [] = some [] := rfl
          simp only [hdec0, List.not_mem_nil, IsEmpty.forall_iff, implies_true, not_false_eq_true,
            and_self, ↓reduceIte, occVars, List.flatMap_nil, List.length_nil, Nat.add_zero,
            List.append_nil, clauseEdgesFrom, Nat.zero_add, Nat.one_mul]
          rw [stepParse_eval_nil] at hstep
          simpa [parseState, occVars, clauseEdgesFrom] using repeat_stop hstep
      | cons b t =>
          have hne : (b :: t) ≠ [] := by simp
          rw [stepParse_eval_cons (b :: t) hne] at hstep
          rw [list_decode_cons hne]
          cases hu : undelimit (b :: t) with
          | none =>
              simp only [hu, Option.bind_none] at hstep ⊢
              exact (repeat_fail hstep).mono (by rw [Nat.succ_mul]; omega)
          | some pr =>
              obtain ⟨cl, rem⟩ := pr
              have hrem_eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
              have hrem_len : 2 * cl.length + 1 + rem.length = (b :: t).length := by
                have := congrArg List.length hrem_eq
                simp only [List.length_append, length_delimit] at this
                omega
              simp only [hu, Option.bind_some] at hstep ⊢
              cases hdc : bitDecode (α := CNFClause) cl with
              | none =>
                  simp only [hdc, Option.bind_none] at hstep ⊢
                  exact (repeat_fail hstep).mono (by rw [Nat.succ_mul]; omega)
              | some c =>
                  simp only [hdc, Option.bind_some] at hstep ⊢
                  by_cases hgoodC : c.length ≤ 2 ∧ c ≠ [] ∧ ∀ l ∈ c, l.1 < n
                  · simp only [eq_true hgoodC, ↓reduceIte] at hstep
                    simp only [pack, Option.map_some] at hstep
                    have hcl_ge : c.length ≤ 2 * cl.length + 1 := by
                      -- Each nonempty clause has cl ≠ [], hence cl.length ≥ 1 and c.length ≤ 2.
                      by_cases hcl0 : cl = []
                      · subst hcl0
                        have hdc0 : bitDecode (α := CNFClause) [] = some [] := rfl
                        rw [hdc0] at hdc
                        have hc0 : c = [] := Option.some.inj hdc.symm
                        exact absurd hc0 hgoodC.2.1
                      · have : 1 ≤ cl.length := List.length_pos_of_ne_nil hcl0
                        omega
                    have hrem_lt : rem.length < L := by omega
                    have hvsB' : ∀ v ∈ vs ++ c.map Prod.fst, v < n := by
                      intro v hv
                      rw [List.mem_append] at hv
                      rcases hv with hv | hv
                      · exact hvsB v hv
                      · rw [List.mem_map] at hv
                        obtain ⟨l, hl, rfl⟩ := hv
                        exact hgoodC.2.2 l hl
                    have hesB' : ∀ e ∈ es ++ clauseEdgesFrom o [c],
                        e.1 < 2 * (o + c.length) ∧ e.2 < 2 * (o + c.length) := by
                      intro e he
                      rw [List.mem_append] at he
                      rcases he with he | he
                      · have := hesB e he; omega
                      · have hb := clauseEdgesFrom_bounds o [c] e he
                        simpa [occVars] using hb
                    have hesLen' : (es ++ clauseEdgesFrom o [c]).length ≤ o + c.length := by
                      rw [List.length_append]
                      cases c with
                      | nil => exact absurd rfl hgoodC.2.1
                      | cons l1 t1 =>
                          cases t1 with
                          | nil => simp [clauseEdgesFrom]; omega
                          | cons l2 t2 =>
                              cases t2 with
                              | nil => simp [clauseEdgesFrom]; omega
                              | cons _ _ => have := hgoodC.1; simp at this
                    have hrec := ih rem.length hrem_lt rem rfl (o + c.length) (vs ++ c.map Prod.fst)
                      (es ++ clauseEdgesFrom o [c]) (by omega) (by omega)
                      (by simp [hvsLen]) hvsB' hesB' hesLen'
                    dsimp only at hrec
                    have hmono_bound : stepParse.C * (M + 1) +
                        (rem.length + 1) * (stepParse.C * (M + 1)) ≤
                        (L + 1) * (stepParse.C * (M + 1)) := by
                      have h1 : rem.length + 1 + 1 ≤ L + 1 := by omega
                      have h2 := Nat.mul_le_mul_right (stepParse.C * (M + 1)) h1
                      rw [Nat.succ_mul, Nat.add_comm] at h2
                      exact h2
                    cases hdr : bitDecode (α := CNF) rem with
                    | none =>
                        simp only [hdr, Option.map_none] at hrec ⊢
                        exact (repeat_more hstep hrec).mono hmono_bound
                    | some φ =>
                        simp only [hdr, Option.map_some] at hrec ⊢
                        by_cases hgoodPhi : (∀ d ∈ φ, d.length ≤ 2 ∧ ∀ l ∈ d, l.1 < n) ∧ [] ∉ φ
                        · have hgoodAll :
                              (∀ d ∈ c :: φ, d.length ≤ 2 ∧ ∀ l ∈ d, l.1 < n) ∧ [] ∉ c :: φ := by
                            refine ⟨?_, ?_⟩
                            · intro d hd
                              simp only [List.mem_cons] at hd
                              rcases hd with rfl | hd
                              · exact ⟨hgoodC.1, hgoodC.2.2⟩
                              · exact hgoodPhi.1 d hd
                            · simp [hgoodC.2.1.symm, hgoodPhi.2]
                          simp only [eq_true hgoodPhi, ↓reduceIte] at hrec
                          simp only [eq_true hgoodAll, ↓reduceIte]
                          have hstEq :
                              parseState [] n (o + c.length + (occVars φ).length)
                                (vs ++ c.map Prod.fst ++ occVars φ)
                                (es ++ clauseEdgesFrom o [c] ++ clauseEdgesFrom (o + c.length) φ) =
                              parseState [] n (o + (occVars (c :: φ)).length)
                                (vs ++ occVars (c :: φ)) (es ++ clauseEdgesFrom o (c :: φ)) := by
                            simp only [parseState, occVars, List.flatMap_cons, List.length_append,
                              List.length_map, List.append_assoc, Nat.add_assoc]
                            congr 3
                            simp [clauseEdgesFrom]
                          rw [hstEq] at hrec
                          exact (repeat_more hstep hrec).mono hmono_bound
                        · have hbadAll :
                              ¬((∀ d ∈ c :: φ, d.length ≤ 2 ∧ ∀ l ∈ d, l.1 < n) ∧ [] ∉ c :: φ) := by
                            intro hall
                            apply hgoodPhi
                            exact ⟨fun d hd => hall.1 d (by simp [hd]),
                              fun h => hall.2 (by simp [h])⟩
                          simp only [eq_false hgoodPhi, ↓reduceIte] at hrec
                          simp only [eq_false hbadAll, ↓reduceIte]
                          exact (repeat_more hstep hrec).mono hmono_bound
                  · simp only [eq_false hgoodC, ↓reduceIte] at hstep
                    simp only [pack, Option.map_none] at hstep
                    cases hdr : bitDecode (α := CNF) rem with
                    | none =>
                        simp only [Option.map_none]
                        exact (repeat_fail hstep).mono (by rw [Nat.succ_mul]; omega)
                    | some φ =>
                        simp only [Option.map_some]
                        have hbadAll :
                            ¬((∀ d ∈ c :: φ, d.length ≤ 2 ∧ ∀ l ∈ d, l.1 < n) ∧
                              [] ∉ c :: φ) := by
                          intro hall
                          apply hgoodC
                          have hc := hall.1 c (by simp)
                          refine ⟨hc.1, fun h0 => hall.2 (by simp [h0]), hc.2⟩
                        simp only [eq_false hbadAll, ↓reduceIte]
                        exact (repeat_fail hstep).mono (by rw [Nat.succ_mul]; omega)

private theorem prepEq_eval (n L : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    prepEq.eval (parseState [] n L vs es).st =
      some ((), ({ bound := Computability.encodeNat n
                   oCnt := List.replicate L true
                   varsF := encVars vs
                   varsI := encVars vs
                   edgesRev := (encodeEdges es).reverse } : TS).st) := by
  simp only [prepEq, eval_tseq, Op.move, Op.copy, put2, parseState, TS.st, List.reverse_reverse,
    List.append_nil, Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext k; cases k <;> simp [TS.st]

private def eqEdgesFrom (vs : List ℕ) (i : ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | v :: rest, j =>
      (if vs.getD i 0 = v then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)] else []) ++
        eqEdgesFrom vs i rest (j + 1)

private theorem eqEdgesFrom_eq (vs : List ℕ) (i : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ vs.length),
      eqEdgesFrom vs i (vs.drop k) k =
        ((List.range (vs.length - k)).flatMap fun d =>
          let j := k + d
          if vs.getD i 0 = vs.getD j 0 then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)] else []) := by
  intro k hk
  induction hrem : vs.length - k generalizing k with
  | zero =>
      have hk' : vs.length ≤ k := by omega
      simp [List.drop_eq_nil_of_le hk', eqEdgesFrom]
  | succ m ih =>
      have hk_lt : k < vs.length := by omega
      rw [List.drop_eq_getElem_cons hk_lt, eqEdgesFrom, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero]
      have hget : vs[k] = vs.getD k 0 := (List.getD_eq_getElem vs 0 hk_lt).symm
      rw [hget]
      congr 1
      have hrec := ih (k + 1) (by omega) (by omega)
      rw [hrec]
      congr 1; funext d
      have : k + 1 + d = k + (d + 1) := by omega
      rw [this]

private theorem eqEdges_eq_flatMap_eqEdgesFrom (vs : List ℕ) :
    eqEdges vs = (List.range vs.length).flatMap fun i => eqEdgesFrom vs i vs 0 := by
  simp only [eqEdges]
  congr 1; funext i
  have h := eqEdgesFrom_eq vs i 0 (Nat.zero_le _)
  simpa [Nat.sub_zero, List.drop_zero] using h.symm

private theorem stepEqInner_eval_nil (s : TS) (hj : s.varsJ = []) :
    stepEqInner.eval s.st = some (false, s.st) := by
  simp [stepEqInner, Op.eval_bind, Op.empty, Op.pure, TS.st, hj]

private theorem encVars_cons_isEmpty (v : ℕ) (vs : List ℕ) :
    (encVars (v :: vs)).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff]
  intro h
  have := congrArg List.length h
  simp [encVars_cons, length_delimit] at this

private theorem stepEqInner_eval_cons (s : TS) (vi vj i j : ℕ) (rest : List ℕ)
    (es : List (ℕ × ℕ)) (hv1 : s.v1 = Computability.encodeNat vi)
    (hv2 : s.v2 = []) (ha : s.testA = []) (hb : s.testB = [])
    (hvj : s.varsJ = encVars (vj :: rest)) (hi : s.iCnt = List.replicate i true)
    (hj : s.jCnt = List.replicate j true) (he : s.edgesRev = (encodeEdges es).reverse) :
    stepEqInner.eval s.st =
      some (true, ({ s with
        varsJ := encVars rest
        jCnt := List.replicate (j + 1) true
        edgesRev := (encodeEdges (es ++
          if vi = vj then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)]
          else [])).reverse } : TS).st) := by
  have hne : (encVars (vj :: rest)).isEmpty = false := encVars_cons_isEmpty vj rest
  have hu : undelimit (encVars (vj :: rest)) = some (Computability.encodeNat vj, encVars rest) := by
    simp [encVars_cons]
  by_cases hEQ : vi = vj
  · subst hEQ
    simp only [stepEqInner, eval_tseq, Op.eval_bind, Op.empty, Op.split, Op.copy, Op.lt,
      Op.drain, emitPair, Op.push, Op.pure, put2, TS.st, hv1, hv2, ha, hb, hvj, hi, hj, he, hne,
      Bool.false_eq_true, ↓reduceIte, hu, Option.map_some, Option.bind_some, List.append_nil,
      TM2Recursive.bitsVal_encodeNat, lt_self_iff_false, decide_false,
      Bool.not_false, Bool.and_self,
      Function.update_self, Function.update_idem, Function.update_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
    funext k
    cases k with
    | jCnt => simp [TS.st, List.replicate_succ]
    | edgesRev =>
        have hrep2 : ∀ (a b : ℕ) (l : List Bool),
            List.replicate a true ++ (List.replicate b true ++ l) =
              List.replicate (a + b) true ++ l :=
          fun a b l => by rw [← List.append_assoc, ← List.replicate_add]
        have hpush : ∀ (m : ℕ) (l : List Bool),
            true :: (List.replicate m true ++ l) = List.replicate (1 + m) true ++ l :=
          fun m l => by simp [Nat.one_add, List.replicate_succ]
        simp only [TS.st, Function.update_self, Function.update_of_ne, ne_eq,
          reduceCtorEq, not_false_eq_true, encodeEdges_append, encodeEdges_cons, encodeEdges_nil,
          List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
          List.append_assoc, List.cons_append, List.nil_append, hpush, hrep2,
          show j + j = 2 * j by omega, show i + i = 2 * i by omega,
          show 1 + 2 * j = 2 * j + 1 by omega, show 1 + 2 * i = 2 * i + 1 by omega]
    | _ => simp [Function.update_of_ne, TS.st, hv1, hi]
  · have hcond : (!decide (vi < vj) && !decide (vj < vi)) = false := by
      have : vi < vj ∨ vj < vi := lt_or_gt_of_ne hEQ
      rcases this with h | h <;> simp [h, not_lt.mpr (le_of_lt h)]
    simp only [stepEqInner, eval_tseq, Op.eval_bind, Op.empty, Op.split, Op.copy, Op.lt,
      Op.drain, Op.push, Op.pure, put2, TS.st, hv1, hv2, ha, hb, hvj, hi, hj, hne,
      Bool.false_eq_true, ↓reduceIte, hu, Option.map_some, Option.bind_some, List.append_nil,
      TM2Recursive.bitsVal_encodeNat, hcond, hEQ,
      Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
    funext k
    cases k with
    | jCnt => simp [TS.st, List.replicate_succ]
    | _ => simp [Function.update_of_ne, TS.st, hv1, hi, he]

private theorem eqInner_works (M : ℕ) (vs : List ℕ) (i : ℕ)
    (s : TS) (hv1 : s.v1 = Computability.encodeNat (vs.getD i 0))
    (hv2 : s.v2 = []) (ha : s.testA = []) (hb : s.testB = [])
    (hi : s.iCnt = List.replicate i true) :
    ∀ (rem : List ℕ) (j : ℕ) (es : List (ℕ × ℕ)),
      (∀ k, k ≠ .varsJ → k ≠ .jCnt → k ≠ .edgesRev → (s.st k).length ≤ M) →
      (encVars rem).length ≤ M → j + rem.length ≤ M →
      (encodeEdges (es ++ eqEdgesFrom vs i rem j)).length ≤ M →
      Works (Partial.iterate stepEqInner.code) ((rem.length + 1) * (stepEqInner.C * (M + 1)))
        (workspace ({ s with
          varsJ := encVars rem
          jCnt := List.replicate j true
          edgesRev := (encodeEdges es).reverse } : TS).st)
        (some ((), workspace ({ s with
          varsJ := []
          jCnt := List.replicate (j + rem.length) true
          edgesRev := (encodeEdges (es ++ eqEdgesFrom vs i rem j)).reverse } : TS).st)) := by
  intro rem
  induction rem with
  | nil =>
      intro j es hother _ hjM heM
      have hfit : fit ({ s with
          varsJ := [], jCnt := List.replicate j true,
          edgesRev := (encodeEdges es).reverse } : TS).st M := by
        intro k
        by_cases h1 : k = .varsJ
        · subst h1; simp [TS.st]
        by_cases h2 : k = .jCnt
        · subst h2; simp [TS.st]; omega
        by_cases h3 : k = .edgesRev
        · subst h3; simpa [TS.st, eqEdgesFrom] using heM
        · have heq : ({ s with
              varsJ := [], jCnt := List.replicate j true,
              edgesRev := (encodeEdges es).reverse } : TS).st k = s.st k := by
            cases k <;> first | contradiction | rfl
          rw [heq]; exact hother k h1 h2 h3
      have hstep := stepEqInner.run _ M hfit
      rw [stepEqInner_eval_nil _ rfl] at hstep
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Nat.add_zero, eqEdgesFrom,
        List.append_nil]
      exact repeat_stop hstep
  | cons vj rest ih =>
      intro j es hother hremM hjM heM
      let sj : TS := { s with
        varsJ := encVars (vj :: rest)
        jCnt := List.replicate j true
        edgesRev := (encodeEdges es).reverse }
      have hfit : fit sj.st M := by
        intro k
        by_cases h1 : k = .varsJ
        · subst h1; simpa [sj, TS.st] using hremM
        by_cases h2 : k = .jCnt
        · subst h2; simp [sj, TS.st]; omega
        by_cases h3 : k = .edgesRev
        · subst h3
          simp only [sj, TS.st, List.length_reverse]
          have : (encodeEdges es).length ≤
              (encodeEdges (es ++ eqEdgesFrom vs i (vj :: rest) j)).length := by
            simp [encodeEdges_append]
          omega
        · have heq : sj.st k = s.st k := by cases k <;> first | contradiction | rfl
          rw [heq]; exact hother k h1 h2 h3
      have hstep := stepEqInner.run sj.st M hfit
      rw [stepEqInner_eval_cons sj (vs.getD i 0) vj i j rest es
        hv1 hv2 ha hb rfl hi rfl rfl] at hstep
      set es1 := es ++ if vs.getD i 0 = vj then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)] else []
      have hrem' : (encVars rest).length ≤ M := by
        have : (encVars rest).length ≤ (encVars (vj :: rest)).length := by simp [encVars_cons]
        omega
      have heM' : (encodeEdges (es1 ++ eqEdgesFrom vs i rest (j + 1))).length ≤ M := by
        simpa [es1, eqEdgesFrom, List.append_assoc] using heM
      have hrec := ih (j + 1) es1 hother hrem' (by simp at hjM ⊢; omega) heM'
      have heqOut : ({ s with
          varsJ := [], jCnt := List.replicate (j + 1 + rest.length) true,
          edgesRev := (encodeEdges (es1 ++ eqEdgesFrom vs i rest (j + 1))).reverse } : TS) =
          ({ s with
            varsJ := [], jCnt := List.replicate (j + (vj :: rest).length) true,
            edgesRev := (encodeEdges (es ++ eqEdgesFrom vs i (vj :: rest) j)).reverse } : TS) := by
        simp [es1, eqEdgesFrom, List.append_assoc,
          show j + 1 + rest.length = j + (rest.length + 1) by omega]
      rw [heqOut] at hrec
      have htot := repeat_more hstep hrec
      refine htot.mono ?_
      simp only [List.length_cons, Nat.succ_mul]
      omega

private theorem eqOuterPrep_eval_nil (s : TS) (hi : s.varsI = []) :
    eqOuterPrep.eval s.st = some (false, s.st) := by
  simp [eqOuterPrep, Op.eval_bind, Op.empty, Op.pure, TS.st, hi]

private theorem eqOuterPrep_eval_cons (s : TS) (v : ℕ) (rest vs : List ℕ)
    (hi : s.varsI = encVars (v :: rest)) (hf : s.varsF = encVars vs)
    (hv1 : s.v1 = []) (hvj : s.varsJ = []) :
    eqOuterPrep.eval s.st =
      some (true, ({ s with
        varsI := encVars rest
        v1 := Computability.encodeNat v
        varsJ := encVars vs } : TS).st) := by
  have hne : (encVars (v :: rest)).isEmpty = false := encVars_cons_isEmpty v rest
  have hu : undelimit (encVars (v :: rest)) =
      some (Computability.encodeNat v, encVars rest) := by
    simp [encVars_cons]
  simp only [eqOuterPrep, eval_tseq, Op.eval_bind, Op.empty, Op.split, Op.copy, Op.pure, put2,
    TS.st, hi, hf, hv1, hvj, hne, Bool.false_eq_true, ↓reduceIte, hu, Option.map_some,
    Option.bind_some, List.append_nil, Function.update_of_ne, ne_eq,
    reduceCtorEq, not_false_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
  funext k; cases k <;> simp [TS.st, hf]

private theorem eqOuterFin_eval (s : TS) (i : ℕ) (hi : s.iCnt = List.replicate i true) :
    eqOuterFin.eval s.st =
      some (true, ({ s with
        v1 := []
        jCnt := []
        iCnt := List.replicate (i + 1) true } : TS).st) := by
  simp only [eqOuterFin, eval_tseq, Op.drain, Op.push, Op.pure,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext k
  cases k with
  | iCnt => simp [TS.st, hi, List.replicate_succ]
  | _ => simp [Function.update_of_ne, TS.st]

private def eqEdgesOuter (vs : List ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | _ :: rest, i => eqEdgesFrom vs i vs 0 ++ eqEdgesOuter vs rest (i + 1)

private theorem eqEdgesOuter_eq (vs : List ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ vs.length),
      eqEdgesOuter vs (vs.drop k) k =
        ((List.range (vs.length - k)).flatMap fun d => eqEdgesFrom vs (k + d) vs 0) := by
  intro k hk
  induction hrem : vs.length - k generalizing k with
  | zero =>
      have hk' : vs.length ≤ k := by omega
      simp [List.drop_eq_nil_of_le hk', eqEdgesOuter]
  | succ m ih =>
      have hk_lt : k < vs.length := by omega
      rw [List.drop_eq_getElem_cons hk_lt, eqEdgesOuter, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero]
      congr 1
      have hrec := ih (k + 1) (by omega) (by omega)
      rw [hrec]
      congr 1; funext d
      have : k + 1 + d = k + (d + 1) := by omega
      rw [this]

private theorem eqEdgesOuter_zero (vs : List ℕ) :
    eqEdgesOuter vs vs 0 = eqEdges vs := by
  rw [eqEdges_eq_flatMap_eqEdgesFrom]
  have h := eqEdgesOuter_eq vs 0 (Nat.zero_le _)
  simpa using h

private theorem eqOuter_works (M : ℕ) (vs : List ℕ) (n : ℕ)
    (hbn : (Computability.encodeNat n).length ≤ M)
    (hL : vs.length ≤ M) (hvf : (encVars vs).length ≤ M) :
    ∀ (i : ℕ) (_hi : i ≤ vs.length) (es : List (ℕ × ℕ)),
      (encodeEdges (es ++ eqEdgesOuter vs (vs.drop i) i)).length ≤ M →
      let stepT := eqOuterPrep.C * (M + 1) +
        (vs.length + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1
      Works (Partial.iterate stepEqOuter) ((vs.length - i + 1) * stepT)
        (workspace ({ bound := Computability.encodeNat n
                      oCnt := List.replicate vs.length true
                      varsF := encVars vs
                      varsI := encVars (vs.drop i)
                      iCnt := List.replicate i true
                      edgesRev := (encodeEdges es).reverse } : TS).st)
        (some ((), workspace ({ bound := Computability.encodeNat n
                                oCnt := List.replicate vs.length true
                                varsF := encVars vs
                                iCnt := List.replicate vs.length true
                                edgesRev := (encodeEdges
                                  (es ++ eqEdgesOuter vs (vs.drop i) i)).reverse } : TS).st)) := by
  intro i hi
  induction hrem : vs.length - i generalizing i with
  | zero =>
      intro es heM
      dsimp only
      have hi_eq : i = vs.length := by omega
      subst hi_eq
      simp only [List.drop_length, encVars_nil, eqEdgesOuter, List.append_nil, Nat.zero_add,
        Nat.one_mul] at heM ⊢
      let s0 : TS := { bound := Computability.encodeNat n
                       oCnt := List.replicate vs.length true
                       varsF := encVars vs
                       iCnt := List.replicate vs.length true
                       edgesRev := (encodeEdges es).reverse }
      have hbn' : n.size ≤ M := by simpa using hbn
      have hfit0 : fit s0.st M := by
        intro k; cases k <;> simp [s0, TS.st, hbn', hL, hvf, heM]
      have hprep := eqOuterPrep.run s0.st M hfit0
      rw [eqOuterPrep_eval_nil s0 rfl] at hprep
      have hstep : Works stepEqOuter (eqOuterPrep.C * (M + 1) + 1)
          (workspace s0.st) (some (false, workspace s0.st)) :=
        bind_some hprep (pure_run false _)
      exact (repeat_stop hstep).mono (by omega)
  | succ rem ih =>
      intro es heM
      dsimp only
      have hi_lt : i < vs.length := by omega
      have hdrop : vs.drop i = vs[i] :: vs.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
      have hvi : vs[i] = vs.getD i 0 := (List.getD_eq_getElem vs 0 hi_lt).symm
      have hes_le : (encodeEdges es).length ≤ M := by
        have : (encodeEdges es).length ≤
            (encodeEdges (es ++ eqEdgesOuter vs (vs.drop i) i)).length := by
          simp [encodeEdges_append]
        omega
      have hvi_len : (encVars (vs.drop i)).length ≤ M := by
        have hsub : vs.take i ++ vs.drop i = vs := List.take_append_drop i vs
        have hlen := congrArg (fun l => (encVars l).length) hsub
        rw [encVars_append, List.length_append] at hlen
        omega
      let s0 : TS := { bound := Computability.encodeNat n
                       oCnt := List.replicate vs.length true
                       varsF := encVars vs
                       varsI := encVars (vs.drop i)
                       iCnt := List.replicate i true
                       edgesRev := (encodeEdges es).reverse }
      have hbn' : n.size ≤ M := by simpa using hbn
      have hfit0 : fit s0.st M := by
        intro k; cases k <;> simp [s0, TS.st, hbn', hL, hvf, hvi_len, hes_le]; omega
      have hprep := eqOuterPrep.run s0.st M hfit0
      rw [eqOuterPrep_eval_cons s0 vs[i] (vs.drop (i + 1)) vs
        (by dsimp only [s0]; rw [hdrop]) rfl rfl rfl] at hprep
      let s1 : TS := { bound := Computability.encodeNat n
                       oCnt := List.replicate vs.length true
                       varsF := encVars vs
                       varsI := encVars (vs.drop (i + 1))
                       v1 := Computability.encodeNat (vs.getD i 0)
                       iCnt := List.replicate i true }
      have hs1_eq : ({ s0 with
          varsI := encVars (vs.drop (i + 1)),
          v1 := Computability.encodeNat vs[i], varsJ := encVars vs } : TS) =
          ({ s1 with
            varsJ := encVars vs, jCnt := List.replicate 0 true,
            edgesRev := (encodeEdges es).reverse } : TS) := by
        simp [s0, s1, hvi]
      rw [hs1_eq] at hprep
      have hv1_len : (Computability.encodeNat (vs.getD i 0)).length ≤ M := by
        have hlen : (delimit (Computability.encodeNat (vs.getD i 0))).length ≤
            (encVars (vs.drop i)).length := by
          rw [hdrop, hvi, encVars_cons, List.length_append]
          omega
        rw [length_delimit] at hlen
        omega
      have hvi1_len : (encVars (vs.drop (i + 1))).length ≤ M := by
        have hlen : (encVars (vs.drop (i + 1))).length ≤ (encVars (vs.drop i)).length := by
          rw [hdrop, encVars_cons, List.length_append]; omega
        omega
      have hv1_len' : (vs[i]?.getD 0).size ≤ M := by
        simpa [List.getD_eq_getElem?_getD] using hv1_len
      have hother1 : ∀ k, k ≠ .varsJ → k ≠ .jCnt → k ≠ .edgesRev → (s1.st k).length ≤ M := by
        intro k h1 h2 h3
        cases k <;> simp [s1, TS.st, hbn', hL, hvf, hvi1_len, hv1_len']; omega
      have he1_le : (encodeEdges (es ++ eqEdgesFrom vs i vs 0)).length ≤ M := by
        rw [hdrop, eqEdgesOuter] at heM
        have : (encodeEdges (es ++ eqEdgesFrom vs i vs 0)).length ≤
            (encodeEdges (es ++ (eqEdgesFrom vs i vs 0 ++
              eqEdgesOuter vs (vs.drop (i + 1)) (i + 1)))).length := by
          simp [encodeEdges_append]
        omega
      have hinner := eqInner_works M vs i s1 rfl rfl rfl rfl rfl vs 0 es hother1
        hvf (by omega) he1_le
      set es1 := es ++ eqEdgesFrom vs i vs 0
      let s2 : TS := { s1 with
        varsJ := [], jCnt := List.replicate vs.length true,
        edgesRev := (encodeEdges es1).reverse }
      have hfit2 : fit s2.st M := by
        intro k
        cases k <;> simp [s2, s1, TS.st, hbn', hL, hvf, hvi1_len, hv1_len', he1_le]; omega
      have hfin := eqOuterFin.run s2.st M hfit2
      rw [eqOuterFin_eval s2 i rfl] at hfin
      have hstep : Works stepEqOuter
          (eqOuterPrep.C * (M + 1) +
            ((vs.length + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1)))
          (workspace s0.st)
          (some (true, workspace ({ bound := Computability.encodeNat n
                                    oCnt := List.replicate vs.length true
                                    varsF := encVars vs
                                    varsI := encVars (vs.drop (i + 1))
                                    iCnt := List.replicate (i + 1) true
                                    edgesRev := (encodeEdges es1).reverse } : TS).st)) := by
        have hfin' : Works eqOuterFin.code (eqOuterFin.C * (M + 1))
            (workspace ({ s1 with
              varsJ := [], jCnt := List.replicate (0 + vs.length) true,
              edgesRev := (encodeEdges es1).reverse } : TS).st)
            (some (true, workspace ({ bound := Computability.encodeNat n
                                      oCnt := List.replicate vs.length true
                                      varsF := encVars vs
                                      varsI := encVars (vs.drop (i + 1))
                                      iCnt := List.replicate (i + 1) true
                                      edgesRev := (encodeEdges es1).reverse } : TS).st)) := by
          simpa [pack, s2, s1, Nat.zero_add] using hfin
        exact bind_some hprep (bind_some hinner hfin')
      have heM' : (encodeEdges (es1 ++ eqEdgesOuter vs (vs.drop (i + 1)) (i + 1))).length ≤ M := by
        rw [hdrop, eqEdgesOuter] at heM
        simpa [es1, List.append_assoc] using heM
      have hrec := ih (i + 1) (by omega) (by omega) es1 heM'
      have heqOut : ({ bound := Computability.encodeNat n
                       oCnt := List.replicate vs.length true
                       varsF := encVars vs
                       iCnt := List.replicate vs.length true
                       edgesRev := (encodeEdges
                         (es1 ++ eqEdgesOuter vs (vs.drop (i + 1)) (i + 1))).reverse } : TS) =
          ({ bound := Computability.encodeNat n
             oCnt := List.replicate vs.length true
             varsF := encVars vs
             iCnt := List.replicate vs.length true
             edgesRev := (encodeEdges (es ++ eqEdgesOuter vs (vs.drop i) i)).reverse } : TS) := by
        rw [hdrop, eqEdgesOuter]
        simp [es1, List.append_assoc]
      rw [heqOut] at hrec
      refine (repeat_more hstep hrec).mono ?_
      have hmul : (rem + 1 + 1) * (eqOuterPrep.C * (M + 1) +
          (vs.length + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1) =
          (eqOuterPrep.C * (M + 1) +
            (vs.length + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1) +
          (rem + 1) * (eqOuterPrep.C * (M + 1) +
            (vs.length + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1) := by
        rw [Nat.succ_mul, Nat.add_comm]
      omega

private theorem prepBigHeader_eval (n L : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    prepBigHeader.eval ({ bound := Computability.encodeNat n
                          oCnt := List.replicate L true
                          varsF := encVars vs
                          iCnt := List.replicate L true
                          edgesRev := (encodeEdges es).reverse } : TS).st =
      some ((), ({ bound := Computability.encodeNat n
                   raw := List.replicate L true
                   oCnt := List.replicate L true
                   varsF := encVars vs
                   iCnt := List.replicate L true
                   edges := encodeEdges es
                   twoL := List.replicate (2 * L) true
                   outRev := List.replicate 2 true ++ [false, true, false] } : TS).st) := by
  simp only [prepBigHeader, eval_tseq, Op.move, Op.copy, Op.push, put2, TS.st,
    List.reverse_reverse, List.append_nil, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq, true_and]
  funext k
  cases k with
  | twoL =>
      simp only [TS.st, Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, List.append_nil]
      rw [Nat.two_mul, List.replicate_add]
  | outRev => simp [TS.st]
  | _ => simp [Function.update_of_ne, TS.st]

private theorem stepV_eval_nil (s : TS) (hr : s.raw = []) :
    stepV.eval s.st = some (false, s.st) := by
  simp [stepV, Op.eval_bind, Op.pop, Op.pure, TS.st, hr]

private theorem stepV_eval_cons (s : TS) (b : Bool) (rest : List Bool) (L : ℕ)
    (hr : s.raw = b :: rest) (htL : s.twoL = List.replicate (2 * L) true) :
    stepV.eval s.st =
      some (true, ({ s with
        raw := rest
        outRev := List.replicate (4 * L) true ++ s.outRev } : TS).st) := by
  simp only [stepV, eval_tseq, Op.eval_bind, Op.pop, Op.copy, Op.pure, TS.st, hr,
    List.head?_cons, List.tail_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext k
  cases k with
  | outRev =>
      simp only [TS.st, htL, Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ← List.append_assoc, ← List.replicate_add]
      congr 2; omega
  | _ => simp [Function.update_of_ne, TS.st, htL]

private theorem stepV_works (M L : ℕ) (s : TS) (htL : s.twoL = List.replicate (2 * L) true)
    (hother : ∀ k, k ≠ .raw → k ≠ .outRev → (s.st k).length ≤ M) :
    ∀ (k a : ℕ), k ≤ M → a + 4 * L * k + 3 ≤ M →
      Works (Partial.iterate stepV.code) ((k + 1) * (stepV.C * (M + 1)))
        (workspace ({ s with
          raw := List.replicate k true,
          outRev := List.replicate a true ++ [false, true, false] } : TS).st)
        (some ((), workspace ({ s with
          raw := [],
          outRev := List.replicate (a + 4 * L * k) true ++ [false, true, false] } : TS).st)) := by
  intro k
  induction k with
  | zero =>
      intro a hk ha
      have hfit : fit ({ s with
          raw := [],
          outRev := List.replicate a true ++ [false, true, false] } : TS).st M := by
        intro j
        by_cases h1 : j = .raw
        · subst h1; simp [TS.st]
        by_cases h2 : j = .outRev
        · subst h2; simp [TS.st]; omega
        · have heq : ({ s with
              raw := [],
              outRev := List.replicate a true ++ [false, true, false] } : TS).st j = s.st j := by
            cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h1 h2
      have hstep := stepV.run _ M hfit
      rw [stepV_eval_nil _ rfl] at hstep
      simpa using repeat_stop hstep
  | succ k ih =>
      intro a hk ha
      let sk : TS := { s with
        raw := List.replicate (k + 1) true
        outRev := List.replicate a true ++ [false, true, false] }
      have hfit : fit sk.st M := by
        intro j
        by_cases h1 : j = .raw
        · subst h1; simp [sk, TS.st]; omega
        by_cases h2 : j = .outRev
        · subst h2; simp [sk, TS.st]; nlinarith
        · have heq : sk.st j = s.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h1 h2
      have hstep := stepV.run sk.st M hfit
      rw [stepV_eval_cons sk true (List.replicate k true) L
        (by dsimp only [sk]; exact List.replicate_succ) htL] at hstep
      have hrep : List.replicate (4 * L) true ++
          (List.replicate a true ++ [false, true, false]) =
          List.replicate (a + 4 * L) true ++ [false, true, false] := by
        rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]
      rw [hrep] at hstep
      have hrec := ih (a + 4 * L) (by omega) (by nlinarith)
      have heqOut : a + 4 * L + 4 * L * k = a + 4 * L * (k + 1) := by ring
      rw [heqOut] at hrec
      exact (repeat_more hstep hrec).mono (by simp only [Nat.succ_mul]; omega)

private theorem prepBigLoop_eval (s : TS) (L V : ℕ)
    (ho : s.oCnt = List.replicate L true) (hr : s.raw = []) (hb : s.base = [])
    (hout : s.outRev = List.replicate V true ++ [false, true, false]) :
    prepBigLoop.eval s.st =
      some ((), ({ s with
        raw := List.replicate L true
        base := List.replicate 2 true
        outRev := (encodeP 0 1 V []).reverse } : TS).st) := by
  simp only [prepBigLoop, eval_tseq, Op.push, Op.copy, TS.st, ho, hout,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext k
  cases k with
  | outRev =>
      simp [TS.st, encodeP_eq_encodeEdges, encodeEdges, List.reverse_append,
        List.reverse_replicate]
  | base => simp [TS.st, hb]
  | _ => simp [Function.update_of_ne, TS.st, ho, hr, hb]

private theorem stepShift_eval_nil (s : TS) (he : s.edgesB = []) :
    stepShift.eval s.st = some (false, s.st) := by
  simp [stepShift, Op.eval_bind, Op.pop, Op.pure, TS.st, he]

private theorem stepShift_eval_cons_true (s : TS) (rest : List Bool)
    (he : s.edgesB = true :: rest) :
    stepShift.eval s.st =
      some (true, ({ s with edgesB := rest, outRev := true :: s.outRev } : TS).st) := by
  simp only [stepShift, eval_tseq, Op.eval_bind, Op.pop, Op.push, Op.pure, TS.st, he,
    List.head?_cons, List.tail_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext k; cases k <;> simp [Function.update_of_ne, TS.st]

private theorem stepShift_eval_cons_false (s : TS) (rest : List Bool) (off : ℕ)
    (he : s.edgesB = false :: rest) (hb : s.base = List.replicate off true) :
    stepShift.eval s.st =
      some (true, ({ s with
        edgesB := rest
        outRev := false :: (List.replicate off true ++ s.outRev) } : TS).st) := by
  simp only [stepShift, eval_tseq, Op.eval_bind, Op.pop, Op.copy, Op.push, Op.pure, TS.st,
    he, hb, List.head?_cons, List.tail_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq,
    true_and]
  funext k; cases k <;> simp [Function.update_of_ne, TS.st, hb]

private theorem stepShift_works (M off : ℕ) (s : TS) (hb : s.base = List.replicate off true)
    (hother : ∀ k, k ≠ .edgesB → k ≠ .outRev → (s.st k).length ≤ M) :
    ∀ (bs prev : List Bool), bs.length ≤ M → (prev ++ shiftEnc off bs).length ≤ M →
      Works (Partial.iterate stepShift.code) ((bs.length + 1) * (stepShift.C * (M + 1)))
        (workspace ({ s with edgesB := bs, outRev := prev.reverse } : TS).st)
        (some ((), workspace ({ s with
          edgesB := [],
          outRev := (prev ++ shiftEnc off bs).reverse } : TS).st)) := by
  intro bs
  induction bs with
  | nil =>
      intro prev _ hlen
      have hfit : fit ({ s with edgesB := [], outRev := prev.reverse } : TS).st M := by
        intro j
        by_cases h1 : j = .edgesB
        · subst h1; simp [TS.st]
        by_cases h2 : j = .outRev
        · subst h2; simpa [TS.st, shiftEnc] using hlen
        · have heq : ({ s with edgesB := [], outRev := prev.reverse } : TS).st j = s.st j := by
            cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h1 h2
      have hstep := stepShift.run _ M hfit
      rw [stepShift_eval_nil _ rfl] at hstep
      simpa [shiftEnc] using repeat_stop hstep
  | cons b rest ih =>
      intro prev hbs hlen
      have hprev_le : prev.length ≤ M := by
        simp only [List.length_append] at hlen; omega
      let sb : TS := { s with edgesB := b :: rest, outRev := prev.reverse }
      have hfit : fit sb.st M := by
        intro j
        by_cases h1 : j = .edgesB
        · subst h1; simpa [sb, TS.st] using hbs
        by_cases h2 : j = .outRev
        · subst h2; simpa [sb, TS.st] using hprev_le
        · have heq : sb.st j = s.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h1 h2
      have hstep := stepShift.run sb.st M hfit
      cases b with
      | true =>
          rw [stepShift_eval_cons_true sb rest rfl] at hstep
          have hrev : true :: prev.reverse = (prev ++ [true]).reverse := by simp
          rw [hrev] at hstep
          have hlen' : ((prev ++ [true]) ++ shiftEnc off rest).length ≤ M := by
            simpa [shiftEnc, List.append_assoc] using hlen
          have hrec := ih (prev ++ [true]) (by simp at hbs; omega) hlen'
          have heq : (prev ++ [true] ++ shiftEnc off rest).reverse =
              (prev ++ shiftEnc off (true :: rest)).reverse := by
            simp [shiftEnc, List.append_assoc]
          rw [heq] at hrec
          exact (repeat_more hstep hrec).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)
      | false =>
          rw [stepShift_eval_cons_false sb rest off rfl hb] at hstep
          have hrev : false :: (List.replicate off true ++ prev.reverse) =
              (prev ++ (List.replicate off true ++ [false])).reverse := by
            simp [List.reverse_append, List.reverse_replicate]
          rw [hrev] at hstep
          have hlen' : ((prev ++ (List.replicate off true ++ [false])) ++
              shiftEnc off rest).length ≤ M := by
            simpa [shiftEnc, List.append_assoc] using hlen
          have hrec := ih (prev ++ (List.replicate off true ++ [false]))
            (by simp at hbs; omega) hlen'
          have heq : (prev ++ (List.replicate off true ++ [false]) ++
              shiftEnc off rest).reverse =
              (prev ++ shiftEnc off (false :: rest)).reverse := by
            simp [shiftEnc, List.append_assoc]
          rw [heq] at hrec
          exact (repeat_more hstep hrec).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)

private theorem bigKPre_eval_nil (s : TS) (hr : s.raw = []) :
    bigKPre.eval s.st = some (false, s.st) := by
  simp [bigKPre, Op.eval_bind, Op.pop, Op.pure, TS.st, hr]

private theorem bigKPre_eval_cons (s : TS) (L k V : ℕ) (rest : List Bool)
    (es prevEs : List (ℕ × ℕ))
    (hr : s.raw = true :: rest)
    (hb : s.base = List.replicate (2 + 4 * L * k) true)
    (htL : s.twoL = List.replicate (2 * L) true)
    (hk : s.kCnt = List.replicate k true)
    (he : s.edges = encodeEdges es) (heB : s.edgesB = [])
    (hout : s.outRev = (encodeP 0 1 V prevEs).reverse) :
    bigKPre.eval s.st =
      some (true, ({ s with
        raw := rest
        edgesB := encodeEdges es
        outRev := (encodeP 0 1 V (prevEs ++
          [(0, vA L k (2 * k)),
           (vA L k (2 * k + 1), vB L k (2 * k + 1)),
           (vB L k (2 * k), 1)])).reverse } : TS).st) := by
  simp only [bigKPre, eval_tseq, Op.eval_bind, Op.pop, emitPair, Op.copy, Op.push, Op.pure,
    TS.st, hr, hb, htL, hk, he, List.head?_cons, List.tail_cons,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext j
  cases j with
  | outRev =>
      have hpush : ∀ (m : ℕ) (l : List Bool),
          true :: (List.replicate m true ++ l) = List.replicate (1 + m) true ++ l :=
        fun m l => by simp [Nat.one_add, List.replicate_succ]
      have h1 : k + (k + (2 * L + (2 + 4 * L * k))) = vB L k (2 * k) := by
        dsimp only [vB]; omega
      have h2 : 1 + vB L k (2 * k) = vB L k (2 * k + 1) := by
        dsimp only [vB]; omega
      have h3 : 1 + vA L k (2 * k) = vA L k (2 * k + 1) := by
        dsimp only [vA]; omega
      have h4 : k + (k + (2 + 4 * L * k)) = vA L k (2 * k) := by
        dsimp only [vA]; omega
      have hrep2 : ∀ (a b : ℕ) (l : List Bool),
          List.replicate a true ++ (List.replicate b true ++ l) =
            List.replicate (a + b) true ++ l :=
        fun a b l => by rw [← List.append_assoc, ← List.replicate_add]
      simp only [TS.st, hb, htL, hk, hout, Function.update_self, Function.update_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true, encodeP_append, encodeEdges_cons, encodeEdges_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
        List.replicate_zero, List.replicate_one, List.append_assoc, List.cons_append,
        List.nil_append, hpush, hrep2, h1, h4, h2, h3]
  | _ => simp [Function.update_of_ne, TS.st, hb, htL, hk, he, heB, hout]

private theorem bigKMid_eval (s : TS) (L off : ℕ) (es : List (ℕ × ℕ))
    (hb : s.base = List.replicate off true) (htL : s.twoL = List.replicate (2 * L) true)
    (he : s.edges = encodeEdges es) (heB : s.edgesB = []) :
    bigKMid.eval s.st =
      some ((), ({ s with
        base := List.replicate (off + 2 * L) true
        edgesB := encodeEdges es } : TS).st) := by
  simp only [bigKMid, eval_tseq, Op.copy, TS.st, hb, htL, he,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext j
  cases j with
  | base =>
      simp only [TS.st, Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ← List.replicate_add, Nat.add_comm]
  | _ => simp [Function.update_of_ne, TS.st, htL, he, heB]

private theorem bigKPost_eval (s : TS) (L off k : ℕ)
    (hb : s.base = List.replicate off true) (htL : s.twoL = List.replicate (2 * L) true)
    (hk : s.kCnt = List.replicate k true) :
    bigKPost.eval s.st =
      some (true, ({ s with
        base := List.replicate (off + 2 * L) true
        kCnt := List.replicate (k + 1) true } : TS).st) := by
  simp only [bigKPost, eval_tseq, Op.copy, Op.push, Op.pure, TS.st, hb, htL,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  funext j
  cases j with
  | base =>
      simp only [TS.st, Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ← List.replicate_add, Nat.add_comm]
  | kCnt => simp [TS.st, hk, List.replicate_succ]
  | _ => simp [Function.update_of_ne, TS.st, htL, hk]

private def bigEdgesFrom (L : ℕ) (es : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | rem + 1, k =>
      ((0, vA L k (2 * k)) ::
        (vA L k (2 * k + 1), vB L k (2 * k + 1)) ::
        (vB L k (2 * k), 1) ::
        (es.map fun e => (vA L k e.1, vA L k e.2)) ++
        (es.map fun e => (vB L k e.1, vB L k e.2))) ++
      bigEdgesFrom L es rem (k + 1)

private theorem bigEdgesFrom_eq (L : ℕ) (es : List (ℕ × ℕ)) :
    ∀ (rem k : ℕ),
      bigEdgesFrom L es rem k =
        ((List.range rem).flatMap fun d =>
          let j := k + d
          (0, vA L j (2 * j)) ::
          (vA L j (2 * j + 1), vB L j (2 * j + 1)) ::
          (vB L j (2 * j), 1) ::
          (es.map fun e => (vA L j e.1, vA L j e.2)) ++
          (es.map fun e => (vB L j e.1, vB L j e.2))) := by
  intro rem
  induction rem with
  | zero => intro k; simp [bigEdgesFrom]
  | succ rem ih =>
      intro k
      rw [bigEdgesFrom, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero]
      congr 1
      rw [ih (k + 1)]
      congr 1; funext d
      have : k + 1 + d = k + (d + 1) := by omega
      rw [this]

private theorem bigEdgesFrom_zero (L : ℕ) (es : List (ℕ × ℕ)) :
    bigEdgesFrom L es L 0 = bigEdges L es := by
  simpa [bigEdges] using bigEdgesFrom_eq L es L 0

private theorem stepBigK_works (M L V : ℕ) (s : TS) (es : List (ℕ × ℕ))
    (htL : s.twoL = List.replicate (2 * L) true)
    (he : s.edges = encodeEdges es) (heB : s.edgesB = [])
    (hother : ∀ j, j ≠ .raw → j ≠ .base → j ≠ .kCnt → j ≠ .edgesB → j ≠ .outRev →
      (s.st j).length ≤ M)
    (heM : (encodeEdges es).length ≤ M) :
    ∀ (rem k : ℕ) (prevEs : List (ℕ × ℕ)),
      rem + k ≤ M → 2 + 4 * L * (k + rem) ≤ M →
      (encodeP 0 1 V (prevEs ++ bigEdgesFrom L es rem k)).length ≤ M →
      let stepT := bigKPre.C * (M + 1) +
        2 * ((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) +
        bigKMid.C * (M + 1) + bigKPost.C * (M + 1) + 1
      Works (Partial.iterate stepBigK) ((rem + 1) * stepT)
        (workspace ({ s with
          raw := List.replicate rem true
          base := List.replicate (2 + 4 * L * k) true
          kCnt := List.replicate k true
          outRev := (encodeP 0 1 V prevEs).reverse } : TS).st)
        (some ((), workspace ({ s with
          raw := []
          base := List.replicate (2 + 4 * L * (k + rem)) true
          kCnt := List.replicate (k + rem) true
          outRev := (encodeP 0 1 V (prevEs ++ bigEdgesFrom L es rem k)).reverse } : TS).st)) := by
  intro rem
  induction rem with
  | zero =>
      intro k prevEs hkr hbaseM houtM
      dsimp only
      let s0 : TS := { s with
        raw := [], base := List.replicate (2 + 4 * L * k) true,
        kCnt := List.replicate k true, outRev := (encodeP 0 1 V prevEs).reverse }
      have hfit0 : fit s0.st M := by
        intro j
        by_cases h1 : j = .raw
        · subst h1; simp [s0, TS.st]
        by_cases h2 : j = .base
        · subst h2; simp [s0, TS.st]; omega
        by_cases h3 : j = .kCnt
        · subst h3; simp [s0, TS.st]; omega
        by_cases h4 : j = .edgesB
        · subst h4; simp [s0, TS.st, heB]
        by_cases h5 : j = .outRev
        · subst h5; simpa [s0, TS.st, bigEdgesFrom] using houtM
        · have heq : s0.st j = s.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h1 h2 h3 h4 h5
      have hpre := bigKPre.run s0.st M hfit0
      rw [bigKPre_eval_nil s0 rfl] at hpre
      have hstep : Works stepBigK (bigKPre.C * (M + 1) + 1)
          (workspace s0.st) (some (false, workspace s0.st)) :=
        bind_some hpre (pure_run false _)
      simpa [s0, bigEdgesFrom] using (repeat_stop hstep).mono (by omega)
  | succ rem ih =>
      intro k prevEs hkr hbaseM houtM
      dsimp only
      have hout_prev : (encodeP 0 1 V prevEs).length ≤ M := by
        have : (encodeP 0 1 V prevEs).length ≤
            (encodeP 0 1 V (prevEs ++ bigEdgesFrom L es (rem + 1) k)).length := by
          simp [encodeP_eq_encodeEdges, encodeEdges_append]
        omega
      let s0 : TS := { s with
        raw := List.replicate (rem + 1) true,
        base := List.replicate (2 + 4 * L * k) true,
        kCnt := List.replicate k true,
        outRev := (encodeP 0 1 V prevEs).reverse }
      have hfit0 : fit s0.st M := by
        intro j
        by_cases h1 : j = .raw
        · subst h1; simp [s0, TS.st]; omega
        by_cases h2 : j = .base
        · subst h2; simp [s0, TS.st]; nlinarith
        by_cases h3 : j = .kCnt
        · subst h3; simp [s0, TS.st]; omega
        by_cases h4 : j = .edgesB
        · subst h4; simp [s0, TS.st, heB]
        by_cases h5 : j = .outRev
        · subst h5; simpa [s0, TS.st] using hout_prev
        · have heq : s0.st j = s.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h1 h2 h3 h4 h5
      have hpre := bigKPre.run s0.st M hfit0
      rw [bigKPre_eval_cons s0 L k V (List.replicate rem true) es prevEs
        (by simp [s0, List.replicate_succ]) rfl htL rfl he heB rfl] at hpre
      set esA := prevEs ++ [(0, vA L k (2 * k)),
        (vA L k (2 * k + 1), vB L k (2 * k + 1)), (vB L k (2 * k), 1)]
      set esB := esA ++ (es.map fun e => (vA L k e.1, vA L k e.2))
      set esC := esB ++ (es.map fun e => (vB L k e.1, vB L k e.2))
      have hesC_eq : prevEs ++ bigEdgesFrom L es (rem + 1) k =
          esC ++ bigEdgesFrom L es rem (k + 1) := by
        simp [esC, esB, esA, bigEdgesFrom, List.append_assoc]
      have hout_esB : (encodeP 0 1 V esB).length ≤ M := by
        rw [hesC_eq] at houtM
        have : (encodeP 0 1 V esB).length ≤
            (encodeP 0 1 V (esC ++ bigEdgesFrom L es rem (k + 1))).length := by
          simp [esC, encodeP_eq_encodeEdges, encodeEdges_append]
        omega
      have hout_esC : (encodeP 0 1 V esC).length ≤ M := by
        rw [hesC_eq] at houtM
        have : (encodeP 0 1 V esC).length ≤
            (encodeP 0 1 V (esC ++ bigEdgesFrom L es rem (k + 1))).length := by
          simp [encodeP_eq_encodeEdges, encodeEdges_append]
        omega
      -- 1st shift: base = 2 + 4*L*k = vA L k 0
      let s1 : TS := { s with
        raw := List.replicate rem true,
        base := List.replicate (2 + 4 * L * k) true, kCnt := List.replicate k true }
      have hother1 : ∀ j, j ≠ .edgesB → j ≠ .outRev → (s1.st j).length ≤ M := by
        intro j h1 h2
        by_cases h3 : j = .raw
        · subst h3; simp [s1, TS.st]; omega
        by_cases h4 : j = .base
        · subst h4; simp [s1, TS.st]; nlinarith
        by_cases h5 : j = .kCnt
        · subst h5; simp [s1, TS.st]; omega
        · have heq : s1.st j = s.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h3 h4 h5 h1 h2
      have hshift1_eq : encodeP 0 1 V esA ++ shiftEnc (2 + 4 * L * k) (encodeEdges es) =
          encodeP 0 1 V esB := by
        rw [shiftEnc_encodeEdges]
        simp [esB, encodeP_eq_encodeEdges, encodeEdges_append, vA, List.append_assoc]
      have hsh1 := stepShift_works M (2 + 4 * L * k) s1 rfl hother1
        (encodeEdges es) (encodeP 0 1 V esA) heM (by rw [hshift1_eq]; exact hout_esB)
      rw [hshift1_eq] at hsh1
      -- Mid: add 2*L to base -> 2 + 4*L*k + 2*L, copy edges to edgesB
      let s2 : TS := { s1 with edgesB := [], outRev := (encodeP 0 1 V esB).reverse }
      have hfit2 : fit s2.st M := by
        intro j
        by_cases h1 : j = .edgesB
        · subst h1; simp [s2, TS.st]
        by_cases h2 : j = .outRev
        · subst h2; simpa [s2, TS.st] using hout_esB
        · have heq : s2.st j = s1.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother1 j h1 h2
      have hmid := bigKMid.run s2.st M hfit2
      rw [bigKMid_eval s2 L (2 + 4 * L * k) es rfl htL he rfl] at hmid
      -- 2nd shift: base = 2 + 4*L*k + 2*L = vB L k 0
      let s3 : TS := { s with
        raw := List.replicate rem true,
        base := List.replicate (2 + 4 * L * k + 2 * L) true, kCnt := List.replicate k true }
      have hother3 : ∀ j, j ≠ .edgesB → j ≠ .outRev → (s3.st j).length ≤ M := by
        intro j h1 h2
        by_cases h3 : j = .raw
        · subst h3; simp [s3, TS.st]; omega
        by_cases h4 : j = .base
        · subst h4; simp [s3, TS.st]; nlinarith
        by_cases h5 : j = .kCnt
        · subst h5; simp [s3, TS.st]; omega
        · have heq : s3.st j = s.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother j h3 h4 h5 h1 h2
      have hshift2_eq : encodeP 0 1 V esB ++ shiftEnc (2 + 4 * L * k + 2 * L) (encodeEdges es) =
          encodeP 0 1 V esC := by
        rw [shiftEnc_encodeEdges]
        simp [esC, encodeP_eq_encodeEdges, encodeEdges_append, vB, List.append_assoc]
      have hsh2 := stepShift_works M (2 + 4 * L * k + 2 * L) s3 rfl hother3
        (encodeEdges es) (encodeP 0 1 V esB) heM (by rw [hshift2_eq]; exact hout_esC)
      rw [hshift2_eq] at hsh2
      -- Post: add 2*L to base -> 2 + 4*L*(k+1), push true to kCnt
      let s4 : TS := { s3 with edgesB := [], outRev := (encodeP 0 1 V esC).reverse }
      have hfit4 : fit s4.st M := by
        intro j
        by_cases h1 : j = .edgesB
        · subst h1; simp [s4, TS.st]
        by_cases h2 : j = .outRev
        · subst h2; simpa [s4, TS.st] using hout_esC
        · have heq : s4.st j = s3.st j := by cases j <;> first | contradiction | rfl
          rw [heq]; exact hother3 j h1 h2
      have hpost := bigKPost.run s4.st M hfit4
      rw [bigKPost_eval s4 L (2 + 4 * L * k + 2 * L) k rfl htL rfl] at hpost
      have hbase_next : 2 + 4 * L * k + 2 * L + 2 * L = 2 + 4 * L * (k + 1) := by ring
      rw [hbase_next] at hpost
      have hstep : Works stepBigK
          (bigKPre.C * (M + 1) +
            (((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) +
              (bigKMid.C * (M + 1) +
                (((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) +
                  bigKPost.C * (M + 1)))))
          (workspace s0.st)
          (some (true, workspace ({ s with
            raw := List.replicate rem true
            base := List.replicate (2 + 4 * L * (k + 1)) true
            kCnt := List.replicate (k + 1) true
            outRev := (encodeP 0 1 V esC).reverse } : TS).st)) := by
        have hsh1' : Works (Partial.iterate stepShift.code)
            (((encodeEdges es).length + 1) * (stepShift.C * (M + 1)))
            (workspace ({ s0 with
              raw := List.replicate rem true, edgesB := encodeEdges es,
              outRev := (encodeP 0 1 V esA).reverse } : TS).st)
            (some ((), workspace s2.st)) := by
          simpa [s0, s1, s2] using hsh1
        have hmid' : Works bigKMid.code (bigKMid.C * (M + 1)) (workspace s2.st)
            (some ((), workspace ({ s3 with
              edgesB := encodeEdges es,
              outRev := (encodeP 0 1 V esB).reverse } : TS).st)) := by
          simpa [pack, s2, s1, s3] using hmid
        have hpost' : Works bigKPost.code (bigKPost.C * (M + 1)) (workspace s4.st)
            (some (true, workspace ({ s with
              raw := List.replicate rem true
              base := List.replicate (2 + 4 * L * (k + 1)) true
              kCnt := List.replicate (k + 1) true
              outRev := (encodeP 0 1 V esC).reverse } : TS).st)) := by
          simpa [pack, s4, s3, heB] using hpost
        exact bind_some hpre (bind_some hsh1' (bind_some hmid' (bind_some hsh2 hpost')))
      have hrec := ih (k + 1) esC (by omega)
        (by rw [show k + 1 + rem = k + (rem + 1) by omega]; exact hbaseM)
        (by rw [← hesC_eq]; exact houtM)
      have heqOut : ({ s with
          raw := []
          base := List.replicate (2 + 4 * L * (k + 1 + rem)) true
          kCnt := List.replicate (k + 1 + rem) true
          outRev := (encodeP 0 1 V (esC ++ bigEdgesFrom L es rem (k + 1))).reverse } : TS) =
          ({ s with
            raw := []
            base := List.replicate (2 + 4 * L * (k + (rem + 1))) true
            kCnt := List.replicate (k + (rem + 1)) true
            outRev := (encodeP 0 1 V
              (prevEs ++ bigEdgesFrom L es (rem + 1) k)).reverse } : TS) := by
        rw [← hesC_eq, show k + 1 + rem = k + (rem + 1) by omega]
      rw [heqOut] at hrec
      refine (repeat_more hstep hrec).mono ?_
      set stepT := bigKPre.C * (M + 1) +
        2 * ((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) +
        bigKMid.C * (M + 1) + bigKPost.C * (M + 1) + 1
      have hmul : (rem + 1 + 1) * stepT = stepT + (rem + 1) * stepT := by
        rw [Nat.succ_mul, Nat.add_comm]
      have hstep_le : bigKPre.C * (M + 1) +
          (((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) +
            (bigKMid.C * (M + 1) +
              (((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) +
                bigKPost.C * (M + 1)))) ≤ stepT := by
        dsimp only [stepT]
        have h2r : 2 * ((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) =
            2 * (((encodeEdges es).length + 1) * (stepShift.C * (M + 1))) := by ring
        rw [h2r]; omega
      omega

private theorem finishOut_eval (s : TS) (xs : List Bool)
    (hout : s.outRev = xs.reverse) (ho : s.out = []) :
    finishOut.eval s.st = some ((), ({ s with outRev := [], out := xs } : TS).st) := by
  simp only [finishOut, Op.move, put2, TS.st, hout, ho, List.reverse_reverse, List.append_nil,
    Option.some.injEq, Prod.mk.injEq, true_and]
  funext k; cases k <;> simp [Function.update_of_ne, TS.st]

private theorem length_encodeEdges_bound (es : List (ℕ × ℕ)) (B : ℕ)
    (hB : ∀ e ∈ es, e.1 < B ∧ e.2 < B) :
    (encodeEdges es).length ≤ es.length * (2 * B + 2) := by
  rw [length_encodeEdges]
  have hle : ∀ a ∈ es.map (fun e => e.1 + e.2 + 2), a ≤ 2 * B + 2 := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨e, he, rfl⟩ := ha
    have := hB e he; omega
  simpa using List.sum_le_length_nsmul _ (2 * B + 2) hle

private theorem impEdges_length_le (φ : CNF) (hlen : ∀ c ∈ φ, c.length ≤ 2) (hne : [] ∉ φ) :
    (impEdges φ).length ≤ (occVars φ).length + 2 * (occVars φ).length * (occVars φ).length := by
  rw [impEdges, List.length_append]
  have h1 : ∀ (o : ℕ) (ψ : CNF), (∀ c ∈ ψ, c.length ≤ 2) → [] ∉ ψ →
      (clauseEdgesFrom o ψ).length ≤ (occVars ψ).length := by
    intro o ψ
    induction ψ generalizing o with
    | nil => intros; simp [clauseEdgesFrom]
    | cons c cs ih =>
        intro hc hne'
        have hrec := ih (o + c.length) (fun d hd => hc d (by simp [hd]))
          (fun h => hne' (by simp [h]))
        simp only [clauseEdgesFrom, occVars, List.flatMap_cons, List.length_append, List.length_map]
        cases c with
        | nil => exact absurd (by simp) hne'
        | cons l1 t1 =>
            cases t1 with
            | nil =>
                simp only [occVars, List.length_cons, List.length_nil, Nat.zero_add] at hrec ⊢
                omega
            | cons l2 t2 =>
                cases t2 with
                | nil =>
                    simp only [occVars, List.length_cons, List.length_nil, Nat.zero_add] at hrec ⊢
                    omega
                | cons l3 t3 =>
                    have := hc (l1 :: l2 :: l3 :: t3) (by simp)
                    simp at this
  have h2 : (eqEdges (occVars φ)).length ≤ 2 * (occVars φ).length * (occVars φ).length := by
    set vs := occVars φ
    simp only [eqEdges, List.length_flatMap]
    have hinner : ∀ i ∈ List.range vs.length,
        ((List.range vs.length).flatMap fun j =>
          if vs.getD i 0 = vs.getD j 0 then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)]
          else []).length ≤ 2 * vs.length := by
      intro i _
      rw [List.length_flatMap]
      have hle : ∀ a ∈ (List.range vs.length).map (fun j =>
          (if vs.getD i 0 = vs.getD j 0 then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)]
            else []).length), a ≤ 2 := by
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨j, _, rfl⟩ := ha
        split_ifs <;> simp
      have hs := List.sum_le_length_nsmul _ 2 hle
      simpa [Nat.mul_comm] using hs
    have hle2 : ∀ a ∈ (List.range vs.length).map (fun i =>
        ((List.range vs.length).flatMap fun j =>
          if vs.getD i 0 = vs.getD j 0 then [(2 * i, 2 * j), (2 * i + 1, 2 * j + 1)]
          else []).length), a ≤ 2 * vs.length := by
      intro a ha
      rw [List.mem_map] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact hinner i hi
    have hs := List.sum_le_length_nsmul _ (2 * vs.length) hle2
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hs
  have := h1 0 φ hlen hne
  omega

private theorem bigEdges_length_le (L : ℕ) (es : List (ℕ × ℕ)) :
    (bigEdges L es).length = L * (3 + 2 * es.length) := by
  simp only [bigEdges, List.length_flatMap]
  have hmap : (List.range L).map (fun k =>
      ((0, vA L k (2 * k)) ::
       (vA L k (2 * k + 1), vB L k (2 * k + 1)) ::
       (vB L k (2 * k), 1) ::
       (es.map fun e => (vA L k e.1, vA L k e.2)) ++
       (es.map fun e => (vB L k e.1, vB L k e.2))).length) =
      List.replicate L (3 + 2 * es.length) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_replicate,
        List.length_cons, List.length_append, List.length_map]
      omega
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem bigEdges_bounds (L : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < 2 * L ∧ e.2 < 2 * L) :
    ∀ e ∈ bigEdges L es, e.1 < 4 * L * L + 2 ∧ e.2 < 4 * L * L + 2 := by
  intro e he
  simp only [bigEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_append,
    List.mem_map] at he
  obtain ⟨k, hk, h⟩ := he
  have h4k : 4 * L * k + 4 * L ≤ 4 * L * L := by
    have : k + 1 ≤ L := hk
    nlinarith
  rcases h with (rfl | rfl | rfl | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
  · dsimp only [vA]; omega
  · dsimp only [vA, vB]; omega
  · dsimp only [vB]; omega
  · have := hes e' he'; dsimp only [vA]; omega
  · have := hes e' he'; dsimp only [vB]; omega

private theorem occVars_length_le_bits (φ : CNF) (inp : List Bool)
    (hdec : bitDecode (α := CNF) inp = some φ)
    (hlen : ∀ c ∈ φ, c.length ≤ 2) (hne : [] ∉ φ) :
    (occVars φ).length ≤ inp.length := by
  induction hlenI : inp.length using Nat.strong_induction_on generalizing inp φ with
  | ind n ih =>
      cases inp with
      | nil =>
          have hdec0 : bitDecode (α := CNF) [] = some [] := rfl
          rw [hdec0] at hdec
          have h0 : φ = [] := Option.some.inj hdec.symm
          subst h0; simp [occVars]
      | cons b t =>
          have hneI : b :: t ≠ [] := by simp
          rw [list_decode_cons hneI] at hdec
          cases hu : undelimit (b :: t) with
          | none => simp [hu] at hdec
          | some pr =>
              obtain ⟨cl, rem⟩ := pr
              rw [hu] at hdec
              simp only [Option.bind_some] at hdec
              cases hdc : bitDecode (α := CNFClause) cl with
              | none => simp [hdc] at hdec
              | some c =>
                  rw [hdc] at hdec
                  simp only [Option.bind_some] at hdec
                  cases hdr : bitDecode (α := CNF) rem with
                  | none => simp [hdr] at hdec
                  | some cs =>
                      rw [hdr] at hdec
                      simp only [Option.map_some, Option.some.injEq] at hdec
                      subst hdec
                      have hrem_eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
                      have hrem_len : 2 * cl.length + 1 + rem.length = (b :: t).length := by
                        have := congrArg List.length hrem_eq
                        simp only [List.length_append, length_delimit] at this
                        omega
                      have hc_ne : c ≠ [] := fun h => hne (by simp [h])
                      have hcl_ne : cl ≠ [] := by
                        intro h0; subst h0
                        have hdc0 : bitDecode (α := CNFClause) [] = some [] := rfl
                        rw [hdc0] at hdc
                        have : c = [] := Option.some.inj hdc.symm
                        exact hc_ne this
                      have hcl_pos : 1 ≤ cl.length := List.length_pos_of_ne_nil hcl_ne
                      have hc_le : c.length ≤ 2 := hlen c (by simp)
                      have hrec := ih rem.length (by omega) cs rem hdr
                        (fun d hd => hlen d (List.mem_cons_of_mem c hd))
                        (fun h => hne (List.mem_cons_of_mem c h)) rfl
                      have hocc : (occVars (c :: cs)).length = c.length + (occVars cs).length := by
                        simp [occVars]
                      omega

private theorem fit_bh_helper (M n L : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hbn : n.size ≤ M) (hL : L ≤ M) (hvs : (encVars vs).length ≤ M)
    (hes : (encodeEdges es).length ≤ M) :
    fit ({ bound := Computability.encodeNat n
           oCnt := List.replicate L true
           varsF := encVars vs
           iCnt := List.replicate L true
           edgesRev := (encodeEdges es).reverse } : TS).st M := by
  intro k; cases k <;> simp [TS.st, hbn, hL, hvs, hes]

private theorem fit_sV_helper (M n L : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hbn : n.size ≤ M) (hL : 2 * L ≤ M) (hvs : (encVars vs).length ≤ M)
    (hes : (encodeEdges es).length ≤ M) :
    fit ({ bound := Computability.encodeNat n
           oCnt := List.replicate L true
           varsF := encVars vs
           iCnt := List.replicate L true
           edges := encodeEdges es
           twoL := List.replicate (2 * L) true } : TS).st M := by
  intro k; cases k <;> simp [TS.st, hbn, hL, hvs, hes] <;> omega

private theorem fit_sBL_helper (M n L : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hbn : n.size ≤ M) (hL : 2 * L ≤ M) (hvs : (encVars vs).length ≤ M)
    (hes : (encodeEdges es).length ≤ M) (h4LL : 2 + 4 * L * L + 3 ≤ M) :
    fit ({ bound := Computability.encodeNat n
           oCnt := List.replicate L true
           varsF := encVars vs
           iCnt := List.replicate L true
           edges := encodeEdges es
           twoL := List.replicate (2 * L) true
           outRev := List.replicate (2 + 4 * L * L) true ++ [false, true, false] } : TS).st M := by
  intro k; cases k <;> simp [TS.st, hbn, hL, hvs, hes] <;> omega

private theorem fit_sFin_helper (M n L : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hbn : n.size ≤ M) (hL : 2 * L ≤ M) (hvs : (encVars vs).length ≤ M)
    (hes : (encodeEdges es).length ≤ M) (h4LL : 2 + 4 * L * L ≤ M)
    (hbig : (encodeP 0 1 (4 * L * L + 2) (bigEdges L es)).length ≤ M) :
    fit ({ bound := Computability.encodeNat n
           oCnt := List.replicate L true
           varsF := encVars vs
           iCnt := List.replicate L true
           edges := encodeEdges es
           base := List.replicate (2 + 4 * L * L) true
           twoL := List.replicate (2 * L) true
           kCnt := List.replicate L true
           outRev := (encodeP 0 1 (4 * L * L + 2) (bigEdges L es)).reverse } : TS).st M := by
  intro k; cases k <;> simp [TS.st, hbn, hL, hvs, hes, h4LL, hbig] <;> omega

private theorem twoSatToPath_ok_time (K N0 M L remLen esLen : ℕ)
    (hK : tInit.C + stepParse.C + prepEq.C + eqOuterPrep.C + stepEqInner.C +
      eqOuterFin.C + prepBigHeader.C + stepV.C + prepBigLoop.C + bigKPre.C +
      stepShift.C + bigKMid.C + bigKPost.C + finishOut.C + 10 = K)
    (hM_eq : M = 100 * (N0 + 2) ^ 5)
    (hM_parse : 4 * N0 * N0 + 4 * N0 + 10 ≤ M)
    (hL_le : L ≤ N0) (hrem_le : remLen ≤ N0)
    (hes_le : esLen ≤ (L + 2 * L * L) * (4 * L + 2)) :
    tInit.C * (M + 1) +
      ((remLen + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)) +
        (prepEq.C * (M + 1) +
          ((L + 1) * (eqOuterPrep.C * (M + 1) +
              (L + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1) +
            (prepBigHeader.C * (M + 1) +
              ((L + 1) * (stepV.C * (M + 1)) +
                (prepBigLoop.C * (M + 1) +
                  ((L + 1) * (bigKPre.C * (M + 1) +
                      2 * (esLen + 1) * (stepShift.C * (M + 1)) +
                      bigKMid.C * (M + 1) + bigKPost.C * (M + 1) + 1) +
                    finishOut.C * (M + 1)))))))) ≤
      20 * K * (M + 2) ^ 2 := by
  set U := K * (M + 2) ^ 2
  have hB_U : 20 * K * (M + 2) ^ 2 = 20 * U := by dsimp only [U]; ring
  rw [hB_U]
  have hN0_le_M : N0 ≤ M := by omega
  have hM1 : M + 1 ≤ M + 2 := by omega
  have hL1 : L + 1 ≤ M + 2 := by omega
  have hP1 : 4 * N0 * N0 + 4 * N0 + 10 + 1 ≤ M + 2 := by omega
  have hrem1 : remLen + 1 ≤ M + 2 := by omega
  have hL2 : (L + 1) * (L + 1) ≤ M + 2 := by
    have h1 : (L + 1) * (L + 1) ≤ (N0 + 2) ^ 2 := by
      calc (L + 1) * (L + 1) ≤ (N0 + 2) * (N0 + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (N0 + 2) ^ 2 := (Nat.pow_two _).symm
    have h2 : (N0 + 2) ^ 2 ≤ (N0 + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hM_eq]; omega
  have hLes : (L + 1) * (esLen + 1) ≤ M + 2 := by
    have h1 : L + 2 * L * L ≤ 2 * (N0 + 2) ^ 2 := by
      have hLsq : L * L ≤ N0 * N0 := Nat.mul_le_mul hL_le hL_le
      have hexp : 2 * (N0 + 2) ^ 2 = 2 * (N0 * N0) + 8 * N0 + 8 := by ring
      rw [Nat.mul_assoc]; omega
    have h2 : 4 * L + 2 ≤ 4 * (N0 + 2) := by omega
    have h3 : esLen + 1 ≤ 9 * (N0 + 2) ^ 3 := by
      calc esLen + 1 ≤ (2 * (N0 + 2) ^ 2) * (4 * (N0 + 2)) + 1 := by
            have := Nat.mul_le_mul h1 h2; omega
        _ = 8 * (N0 + 2) ^ 3 + 1 := by ring
        _ ≤ 9 * (N0 + 2) ^ 3 := by
            have : 1 ≤ (N0 + 2) ^ 3 := Nat.one_le_pow _ _ (by omega); omega
    have hC : (L + 1) * (esLen + 1) ≤ 9 * (N0 + 2) ^ 4 := by
      calc (L + 1) * (esLen + 1)
          ≤ (N0 + 2) * (9 * (N0 + 2) ^ 3) := Nat.mul_le_mul (by omega) h3
        _ = 9 * (N0 + 2) ^ 4 := by ring
    have hD : (N0 + 2) ^ 4 ≤ (N0 + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hM_eq]; omega
  have hmul_U : ∀ a, a ≤ K → a * (M + 1) ≤ U := fun a ha => by
    dsimp only [U]
    calc a * (M + 1) ≤ K * (M + 2) := Nat.mul_le_mul ha hM1
      _ = K * ((M + 2) * 1) := by rw [Nat.mul_one]
      _ ≤ K * ((M + 2) * (M + 2)) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_left (M + 2) (by omega))
      _ = K * (M + 2) ^ 2 := by rw [Nat.pow_two]
  have hL1_U : (L + 1) * 1 ≤ U := by
    have hK1 : 1 ≤ K := by omega
    have hKM : 1 ≤ K * (M + 2) := by
      calc 1 = 1 * 1 := rfl
        _ ≤ K * (M + 2) := Nat.mul_le_mul hK1 (by omega)
    calc (L + 1) * 1 ≤ (M + 2) * 1 := by omega
      _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul_left (M + 2) hKM
      _ = U := by dsimp only [U]; ring
  have ht1 : tInit.C * (M + 1) ≤ U := hmul_U _ (by omega)
  have ht2 : (remLen + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)) ≤ U := by
    dsimp only [U]
    calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hrem1 (Nat.mul_le_mul (by omega) hP1)
      _ = K * (M + 2) ^ 2 := by ring
  have ht3 : prepEq.C * (M + 1) ≤ U := hmul_U _ (by omega)
  have ht4 : (L + 1) * (eqOuterPrep.C * (M + 1) +
      (L + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1) ≤ 4 * U := by
    have ha : (L + 1) * (eqOuterPrep.C * (M + 1)) ≤ U := by
      dsimp only [U]
      calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hL1 (Nat.mul_le_mul (by omega) hM1)
        _ = K * (M + 2) ^ 2 := by ring
    have hb : (L + 1) * ((L + 1) * (stepEqInner.C * (M + 1))) ≤ U := by
      dsimp only [U]; rw [← Nat.mul_assoc]
      calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hL2 (Nat.mul_le_mul (by omega) hM1)
        _ = K * (M + 2) ^ 2 := by ring
    have hc : (L + 1) * (eqOuterFin.C * (M + 1)) ≤ U := by
      dsimp only [U]
      calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hL1 (Nat.mul_le_mul (by omega) hM1)
        _ = K * (M + 2) ^ 2 := by ring
    have hd : (L + 1) * 1 ≤ U := hL1_U
    calc (L + 1) * (eqOuterPrep.C * (M + 1) +
            (L + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1)
        = (L + 1) * (eqOuterPrep.C * (M + 1)) +
          (L + 1) * ((L + 1) * (stepEqInner.C * (M + 1))) +
          (L + 1) * (eqOuterFin.C * (M + 1)) + (L + 1) * 1 := by ring
      _ ≤ 4 * U := by omega
  have ht5 : prepBigHeader.C * (M + 1) ≤ U := hmul_U _ (by omega)
  have ht6 : (L + 1) * (stepV.C * (M + 1)) ≤ U := by
    dsimp only [U]
    calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hL1 (Nat.mul_le_mul (by omega) hM1)
      _ = K * (M + 2) ^ 2 := by ring
  have ht7 : prepBigLoop.C * (M + 1) ≤ U := hmul_U _ (by omega)
  have ht8 : (L + 1) * (bigKPre.C * (M + 1) +
      2 * (esLen + 1) * (stepShift.C * (M + 1)) +
      bigKMid.C * (M + 1) + bigKPost.C * (M + 1) + 1) ≤ 6 * U := by
    have ha : (L + 1) * (bigKPre.C * (M + 1)) ≤ U := by
      dsimp only [U]
      calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hL1 (Nat.mul_le_mul (by omega) hM1)
        _ = K * (M + 2) ^ 2 := by ring
    have hb : (L + 1) * (2 * (esLen + 1) * (stepShift.C * (M + 1))) ≤ 2 * U := by
      dsimp only [U]
      have hrew : (L + 1) * (2 * (esLen + 1) * (stepShift.C * (M + 1))) =
          2 * ((L + 1) * (esLen + 1)) * (stepShift.C * (M + 1)) := by ring
      rw [hrew]
      calc _ ≤ 2 * (M + 2) * (K * (M + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hLes) (Nat.mul_le_mul (by omega) hM1)
        _ = 2 * (K * (M + 2) ^ 2) := by ring
    have hc : (L + 1) * (bigKMid.C * (M + 1)) ≤ U := by
      dsimp only [U]
      calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hL1 (Nat.mul_le_mul (by omega) hM1)
        _ = K * (M + 2) ^ 2 := by ring
    have hd : (L + 1) * (bigKPost.C * (M + 1)) ≤ U := by
      dsimp only [U]
      calc _ ≤ (M + 2) * (K * (M + 2)) := Nat.mul_le_mul hL1 (Nat.mul_le_mul (by omega) hM1)
        _ = K * (M + 2) ^ 2 := by ring
    have he : (L + 1) * 1 ≤ U := hL1_U
    calc (L + 1) * (bigKPre.C * (M + 1) +
            2 * (esLen + 1) * (stepShift.C * (M + 1)) +
            bigKMid.C * (M + 1) + bigKPost.C * (M + 1) + 1)
        = (L + 1) * (bigKPre.C * (M + 1)) +
          (L + 1) * (2 * (esLen + 1) * (stepShift.C * (M + 1))) +
          (L + 1) * (bigKMid.C * (M + 1)) +
          (L + 1) * (bigKPost.C * (M + 1)) + (L + 1) * 1 := by ring
      _ ≤ 6 * U := by omega
  have ht9 : finishOut.C * (M + 1) ≤ U := hmul_U _ (by omega)
  omega

private theorem twoSatToPath_ok_works (x rem : List Bool) (N0 M n : ℕ) (φ : CNF)
    (hM_eq : M = 100 * (N0 + 2) ^ 5) (hN0_le_M : N0 ≤ M)
    (hbn : (Computability.encodeNat n).length ≤ N0) (hbn' : n.size ≤ N0)
    (hd : bitDecode (α := CNF) rem = some φ) (hrem_le : rem.length ≤ N0)
    (hok : (∀ c ∈ φ, c.length ≤ 2 ∧ ∀ l ∈ c, l.1 < n) ∧ [] ∉ φ)
    (htInit : Works tInit.code (tInit.C * (M + 1)) (workspace ({ inp := x } : TS).st)
      (some ((), workspace ({ inp := rem, bound := Computability.encodeNat n } : TS).st)))
    (hparse : Works (Partial.iterate stepParse.code)
      ((rem.length + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)))
      (workspace ({ inp := rem, bound := Computability.encodeNat n } : TS).st)
      (some ((), workspace (parseState [] n (occVars φ).length
        (occVars φ) (clauseEdgesFrom 0 φ)).st))) :
    let L := (occVars φ).length
    let es := impEdges φ
    Works twoSatProg
      (tInit.C * (M + 1) +
        ((rem.length + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)) +
          (prepEq.C * (M + 1) +
            ((L + 1) * (eqOuterPrep.C * (M + 1) +
                (L + 1) * (stepEqInner.C * (M + 1)) + eqOuterFin.C * (M + 1) + 1) +
              (prepBigHeader.C * (M + 1) +
                ((L + 1) * (stepV.C * (M + 1)) +
                  (prepBigLoop.C * (M + 1) +
                    ((L + 1) * (bigKPre.C * (M + 1) +
                        2 * ((encodeEdges es).length + 1) * (stepShift.C * (M + 1)) +
                        bigKMid.C * (M + 1) + bigKPost.C * (M + 1) + 1) +
                      finishOut.C * (M + 1)))))))))
      (workspace ({ inp := x } : TS).st)
      (some ((), workspace ({ bound := Computability.encodeNat n
                              oCnt := List.replicate L true
                              varsF := encVars (occVars φ)
                              iCnt := List.replicate L true
                              edges := encodeEdges es
                              base := List.replicate (2 + 4 * L * L) true
                              twoL := List.replicate (2 * L) true
                              kCnt := List.replicate L true
                              out := encodeP 0 1 (4 * L * L + 2) (bigEdges L es) } : TS).st)) := by
  dsimp only
  set L := (occVars φ).length
  set vs := occVars φ
  set cEs := clauseEdgesFrom 0 φ
  set es := impEdges φ
  have hL_le : L ≤ N0 := by
    have := occVars_length_le_bits φ rem hd (fun c hc => (hok.1 c hc).1) hok.2
    omega
  have hvsB : ∀ v ∈ vs, v < n := by
    intro v hv
    simp only [vs, occVars, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨c, hc, l, hl, rfl⟩ := hv
    exact (hok.1 c hc).2 l hl
  have hvs_len : (encVars vs).length ≤ M := by
    have h1 := length_encVars_le vs n hvsB (fun v hv => length_encodeNat_mono (by omega))
    have h2 : L * (2 * N0 + 1) ≤ M := by
      have : L * (2 * N0 + 1) ≤ (N0 + 2) ^ 2 * 2 := by nlinarith
      have : (N0 + 2) ^ 2 ≤ (N0 + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hM_eq]; nlinarith
    have h3 : vs.length * (2 * (Computability.encodeNat n).length + 1) ≤ L * (2 * N0 + 1) :=
      Nat.mul_le_mul_left L (by omega)
    omega
  have hes_len_edges : es.length ≤ L + 2 * L * L :=
    impEdges_length_le φ (fun c hc => (hok.1 c hc).1) hok.2
  have hes_bounds : ∀ e ∈ es, e.1 < 2 * L ∧ e.2 < 2 * L := impEdges_bounds φ
  have henc_es_le : (encodeEdges es).length ≤ M := by
    have h1 := length_encodeEdges_bound es (2 * L) hes_bounds
    have h2 : (L + 2 * L * L) * (4 * L + 2) ≤ M := by
      have h3 : (L + 2 * L * L) ≤ 2 * (N0 + 2) ^ 2 := by nlinarith
      have h4 : 4 * L + 2 ≤ 4 * (N0 + 2) := by omega
      have h5 : (L + 2 * L * L) * (4 * L + 2) ≤ 8 * (N0 + 2) ^ 3 := by
        calc (L + 2 * L * L) * (4 * L + 2)
            ≤ (2 * (N0 + 2) ^ 2) * (4 * (N0 + 2)) := Nat.mul_le_mul h3 h4
          _ = 8 * (N0 + 2) ^ 3 := by ring
      have h6 : (N0 + 2) ^ 3 ≤ (N0 + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hM_eq]; omega
    have h3 : es.length * (2 * (2 * L) + 2) ≤ (L + 2 * L * L) * (4 * L + 2) := by
      rw [show 2 * (2 * L) + 2 = 4 * L + 2 by omega]
      exact Nat.mul_le_mul_right _ hes_len_edges
    omega
  have henc_cEs_le : (encodeEdges cEs).length ≤ M := by
    have : (encodeEdges cEs).length ≤ (encodeEdges es).length := by
      simp [es, impEdges, cEs, encodeEdges_append]
    omega
  have hbig_len : (encodeP 0 1 (4 * L * L + 2) (bigEdges L es)).length ≤ M := by
    rw [encodeP_eq_encodeEdges]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    have hb1 := length_encodeEdges_bound (bigEdges L es) (4 * L * L + 2)
      (bigEdges_bounds L es hes_bounds)
    rw [bigEdges_length_le] at hb1
    have h2 : L * (3 + 2 * es.length) ≤ 5 * (N0 + 2) ^ 3 := by
      have ha : 3 + 2 * es.length ≤ 5 * (N0 + 2) ^ 2 := by nlinarith
      calc L * (3 + 2 * es.length) ≤ (N0 + 2) * (5 * (N0 + 2) ^ 2) :=
            Nat.mul_le_mul (by omega) ha
        _ = 5 * (N0 + 2) ^ 3 := by ring
    have h3 : 2 * (4 * L * L + 2) + 2 ≤ 10 * (N0 + 2) ^ 2 := by nlinarith
    have h4 : (encodeEdges (bigEdges L es)).length ≤ 50 * (N0 + 2) ^ 5 := by
      calc (encodeEdges (bigEdges L es)).length
          ≤ (L * (3 + 2 * es.length)) * (2 * (4 * L * L + 2) + 2) := hb1
        _ ≤ (5 * (N0 + 2) ^ 3) * (10 * (N0 + 2) ^ 2) := Nat.mul_le_mul h2 h3
        _ = 50 * (N0 + 2) ^ 5 := by ring
    have h5 : 4 * L * L + 2 ≤ 4 * (N0 + 2) ^ 2 := by nlinarith
    have h6 : (N0 + 2) ^ 2 ≤ (N0 + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hM_eq]; omega
  -- Stage 3: prepEq
  have hfit_peq : fit (parseState [] n L vs cEs).st M :=
    fit_parseState (by simp) (by omega) (by omega) hvs_len henc_cEs_le
  have hprepEq := prepEq.run _ M hfit_peq
  rw [prepEq_eval] at hprepEq
  simp only [pack] at hprepEq
  -- Stage 4: eqOuter
  have hvs_eq_L : vs.length = L := rfl
  have heqOuter := eqOuter_works M vs n (by omega) (by omega) hvs_len 0
    (Nat.zero_le _) cEs (by simpa [eqEdgesOuter_zero, es, impEdges, cEs] using henc_es_le)
  simp only [List.drop_zero, eqEdgesOuter_zero, Nat.sub_zero] at heqOuter
  have hes_eq : cEs ++ eqEdges vs = es := rfl
  rw [hes_eq] at heqOuter
  -- Stage 5: prepBigHeader
  have hfit_bh := fit_bh_helper M n L vs es (by omega) (by omega) hvs_len henc_es_le
  have hbh := prepBigHeader.run _ M hfit_bh
  rw [prepBigHeader_eval] at hbh
  simp only [pack] at hbh
  -- Stage 6: stepV
  let sV : TS := { bound := Computability.encodeNat n
                   oCnt := List.replicate L true
                   varsF := encVars vs
                   iCnt := List.replicate L true
                   edges := encodeEdges es
                   twoL := List.replicate (2 * L) true }
  have h2L_le_M : 2 * L ≤ M := by
    have : N0 + 2 ≤ (N0 + 2) ^ 5 := Nat.le_self_pow (by omega) _
    rw [hM_eq]; omega
  have hfit_sV : fit sV.st M :=
    fit_sV_helper M n L vs es (by omega) h2L_le_M hvs_len henc_es_le
  have h4LL : 2 + 4 * L * L + 3 ≤ M := by
    have : (N0 + 2) ^ 2 ≤ (N0 + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hM_eq]; nlinarith
  have hstepV := stepV_works M L sV rfl (fun k _ _ => hfit_sV k) L 2 (by omega) h4LL
  -- Stage 7: prepBigLoop
  let sBL : TS := { sV with
    raw := [],
    outRev := List.replicate (2 + 4 * L * L) true ++ [false, true, false] }
  have hfit_bl : fit sBL.st M :=
    fit_sBL_helper M n L vs es (by omega) h2L_le_M hvs_len henc_es_le h4LL
  have hbl := prepBigLoop.run sBL.st M hfit_bl
  rw [prepBigLoop_eval sBL L (4 * L * L + 2) rfl rfl rfl
    (by simp [sBL, Nat.add_comm])] at hbl
  simp only [pack] at hbl
  -- Stage 8: stepBigK
  have hbigK := stepBigK_works M L (4 * L * L + 2) sV es rfl rfl rfl
    (fun j _ _ _ _ _ => hfit_sV j)
    henc_es_le L 0 [] (by omega) (by rw [Nat.zero_add]; omega)
    (by simpa [bigEdgesFrom_zero] using hbig_len)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.nil_append,
    bigEdgesFrom_zero] at hbigK
  -- Stage 9: finishOut
  let sFin : TS := { sV with
    raw := [], base := List.replicate (2 + 4 * L * L) true,
    kCnt := List.replicate L true,
    outRev := (encodeP 0 1 (4 * L * L + 2) (bigEdges L es)).reverse }
  have hfit_fin : fit sFin.st M :=
    fit_sFin_helper M n L vs es (by omega) h2L_le_M hvs_len henc_es_le (by omega) hbig_len
  have hfin := finishOut.run sFin.st M hfit_fin
  rw [finishOut_eval sFin _ rfl rfl] at hfin
  simp only [pack] at hfin
  exact bind_some htInit <| bind_some hparse <| bind_some hprepEq <|
    bind_some heqOuter <| bind_some hbh <| bind_some hstepV <|
    bind_some hbl <| bind_some hbigK hfin

private theorem twoSatToPath_polyTime : IsPolyTime twoSatToPath := by
  let K : ℕ :=
    tInit.C + stepParse.C + prepEq.C + eqOuterPrep.C + stepEqInner.C + eqOuterFin.C +
    prepBigHeader.C + stepV.C + prepBigLoop.C + bigKPre.C + stepShift.C + bigKMid.C +
    bigKPost.C + finishOut.C + 10
  let Mpoly : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + 2) ^ 5
  let Bpoly : Polynomial ℕ := Polynomial.C (20 * K) * (Mpoly + 2) ^ 2
  refine isPolyTime_of_partial_failPath twoSatProg (some .input) (some .out) twoSatToPath Bpoly ?_
  intro x
  set N0 := x.length
  set M := Mpoly.eval N0
  have hM_eq : M = 100 * (N0 + 2) ^ 5 := by
    simp [M, Mpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
  have hB_eq : Bpoly.eval N0 = 20 * K * (M + 2) ^ 2 := by
    simp [Bpoly, M, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
  have hM_parse : 4 * N0 * N0 + 4 * N0 + 10 ≤ M := by
    rw [hM_eq]
    have : (N0 + 2) ^ 2 ≤ (N0 + 2) ^ 5 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hN0_le_M : N0 ≤ M := by omega
  have hinit_st : Function.update (fun _ : Option TK => ([] : List Bool)) (some .input) x =
      workspace ({ inp := x } : TS).st := by
    funext k
    cases k with
    | none => simp [workspace]
    | some k => cases k <;> simp [workspace, TS.st]
  rw [hinit_st]
  have hfit_init : fit ({ inp := x } : TS).st M := by
    intro k
    cases k with
    | input =>
        simp only [TS.st]
        have : N0 + 2 ≤ (N0 + 2) ^ 5 := Nat.le_self_pow (by omega) _
        rw [hM_eq]; omega
    | _ => simp [TS.st]
  have htInit := tInit.run ({ inp := x } : TS).st M hfit_init
  rw [tInit_eval x] at htInit
  rw [twoSatToPath, pairNat_decode]
  cases hu : undelimit x with
  | none =>
      simp only [hu, Option.bind_none] at htInit ⊢
      have hw : Works twoSatProg (tInit.C * (M + 1)) (workspace ({ inp := x } : TS).st) none :=
        bind_none htInit
      refine (hw.mono ?_).weaken le_rfl (fun a T h => ?_)
      · rw [hB_eq]; have : tInit.C ≤ K := by omega
        have : M + 1 ≤ (M + 2) ^ 2 := by nlinarith
        nlinarith
      · cases a with
        | none => rfl
        | some _ => cases h
  | some pr =>
      obtain ⟨p, rem⟩ := pr
      simp only [hu, Option.bind_some, normalizeNat_eq_encode_decode] at htInit ⊢
      have hx_eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have hpr_len : 2 * p.length + 1 + rem.length = N0 := by
        have := congrArg List.length hx_eq
        simp only [List.length_append, length_delimit] at this
        omega
      set n := Computability.decodeNat p
      have hbn : (Computability.encodeNat n).length ≤ N0 := by
        have := length_normalizeNat_le p
        rw [normalizeNat_eq_encode_decode] at this
        dsimp only [n]; omega
      have hbn' : n.size ≤ N0 := by rwa [← BinaryNatEncoding.length_encodeNat]
      have hparse := parseLoop_works N0 n hbn rem 0 [] [] (by omega) (by omega) rfl
        (by simp) (by simp) (by simp)
      dsimp only at hparse
      have hparse_st : parseState rem n 0 [] [] =
          ({ inp := rem, bound := Computability.encodeNat n } : TS) := rfl
      rw [hparse_st] at hparse
      cases hd : bitDecode (α := CNF) rem with
      | none =>
          simp only [hd, Option.map_none] at hparse ⊢
          have hw : Works twoSatProg
              (tInit.C * (M + 1) +
                (rem.length + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)))
              (workspace ({ inp := x } : TS).st) none :=
            bind_some htInit (bind_none hparse)
          refine (hw.mono ?_).weaken le_rfl (fun a T h => ?_)
          · rw [hB_eq]
            have h1 : tInit.C * (M + 1) ≤ K * (M + 2) ^ 2 := by
              calc tInit.C * (M + 1) ≤ K * (M + 2) := Nat.mul_le_mul (by omega) (by omega)
                _ ≤ K * (M + 2) ^ 2 := Nat.mul_le_mul_left K (by nlinarith)
            have h2 : (rem.length + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)) ≤
                K * (M + 2) ^ 2 := by
              calc _ ≤ (M + 2) * (K * (M + 2)) :=
                    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
                _ = K * (M + 2) ^ 2 := by ring
            have h3 : 20 * K * (M + 2) ^ 2 = 20 * (K * (M + 2) ^ 2) := by ring
            rw [h3]; omega
          · cases a with
            | none => rfl
            | some _ => cases h
      | some φ =>
          simp only [hd, Option.map_some] at hparse ⊢
          by_cases hok : (∀ c ∈ φ, c.length ≤ 2 ∧ ∀ l ∈ c, l.1 < n) ∧ [] ∉ φ
          · simp only [eq_true hok, ↓reduceIte] at hparse
            simp only [eq_true hok, ↓reduceIte]
            simp only [Nat.zero_add, List.nil_append] at hparse
            simp only [Option.map_some, pack] at htInit
            have hfull := twoSatToPath_ok_works x rem N0 M n φ hM_eq hN0_le_M hbn hbn' hd
              (by omega) hok htInit hparse
            have hL_le : (occVars φ).length ≤ N0 := by
              have := occVars_length_le_bits φ rem hd (fun c hc => (hok.1 c hc).1) hok.2
              omega
            have hes_le : (encodeEdges (impEdges φ)).length ≤
                ((occVars φ).length + 2 * (occVars φ).length * (occVars φ).length) *
                  (4 * (occVars φ).length + 2) := by
              have h1 := length_encodeEdges_bound (impEdges φ) (2 * (occVars φ).length)
                (impEdges_bounds φ)
              have h2 := impEdges_length_le φ (fun c hc => (hok.1 c hc).1) hok.2
              have h3 : 2 * (2 * (occVars φ).length) + 2 = 4 * (occVars φ).length + 2 := by omega
              rw [h3] at h1
              exact h1.trans (Nat.mul_le_mul_right _ h2)
            refine (hfull.mono ?_).weaken le_rfl (fun a T h => ?_)
            · rw [hB_eq]
              exact twoSatToPath_ok_time K N0 M (occVars φ).length rem.length
                (encodeEdges (impEdges φ)).length rfl hM_eq hM_parse hL_le (by omega) hes_le
            · cases a with
              | none => cases h
              | some u =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                  rfl
          · simp only [eq_false hok, ↓reduceIte] at hparse
            simp only [eq_false hok, ↓reduceIte]
            have hw : Works twoSatProg
                (tInit.C * (M + 1) +
                  (rem.length + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)))
                (workspace ({ inp := x } : TS).st) none :=
              bind_some htInit (bind_none hparse)
            refine (hw.mono ?_).weaken le_rfl (fun a T h => ?_)
            · rw [hB_eq]
              have h1 : tInit.C * (M + 1) ≤ K * (M + 2) ^ 2 := by
                calc tInit.C * (M + 1) ≤ K * (M + 2) := Nat.mul_le_mul (by omega) (by omega)
                  _ ≤ K * (M + 2) ^ 2 := Nat.mul_le_mul_left K (by nlinarith)
              have h2 : (rem.length + 1) * (stepParse.C * (4 * N0 * N0 + 4 * N0 + 10 + 1)) ≤
                  K * (M + 2) ^ 2 := by
                calc _ ≤ (M + 2) * (K * (M + 2)) :=
                      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
                  _ = K * (M + 2) ^ 2 := by ring
              have h3 : 20 * K * (M + 2) ^ 2 = 20 * (K * (M + 2) ^ 2) := by ring
              rw [h3]; omega
            · cases a with
              | none => rfl
              | some _ => cases h

end TwoSatToPath

/-- **2-SAT is in P.** The 2-SAT decision problem lies in the complexity class P.

Source: M. Davis, G. Logemann, and D. Loveland, "A machine program for
theorem-proving", Communications of the ACM 5 (1962), 394-397; B. Aspvall, M. F. Plass,
and R. E. Tarjan, "A linear-time algorithm for testing the truth of certain quantified
Boolean formulas", Information Processing Letters 8 (1979), 121-123. -/
public theorem two_sat_in_p :
    twoSatDec ∈ MetaMathlibExt.ComplexityTheory.P := by
  have hcompl : Cslib.Complexity.Path.pathDecᶜ ∈ MetaMathlibExt.ComplexityTheory.P :=
    MetaMathlibExt.ComplexityTheory.compl_mem_P Cslib.Complexity.Path.pathDec_mem_P
  have hcomp : (fun x => Cslib.Complexity.Path.pathDecᶜ (twoSatToPath x)) ∈
      MetaMathlibExt.ComplexityTheory.P :=
    MetaMathlibExt.ComplexityTheory.comp_mem_P hcompl TwoSatToPath.twoSatToPath_polyTime
  have heq : twoSatDec = fun x => Cslib.Complexity.Path.pathDecᶜ (twoSatToPath x) :=
    funext twoSatDec_eq_not_pathDec
  rwa [heq]

end MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP
