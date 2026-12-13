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
import CSLibExt.Computability.Complexity.Host
import Mathlib.Data.Fintype.Sigma
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun
import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.Karp.TokThen
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# UNSAT is coNP-complete

UNSAT, the set of unsatisfiable CNF formulas, is `coNP`-complete: it is in `coNP` (its
complement reduces in polynomial time to `Cslib.CookLevin.satDec ∈ NP`), and every `coNP` language
polynomial-time many-one reduces to it via the Cook–Levin theorem applied to complements and a
linear-time token-stream emitter from `satDec` to `unsatDecᶜ`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

open Classical in
/-- **UNSAT as a decision problem.** The UNSAT decision problem accepts a bitstring $x$ exactly
when $x$ decodes, under the canonical bitstring encoding, to a pair $(n, \varphi)$ of a natural
number $n$ and a CNF formula $\varphi$ such that every variable occurring in $\varphi$ is less
than $n$ and, for every assignment $a$ of booleans to the variables $0, \dots, n - 1$, the
assignment that agrees with $a$ below $n$ and sends every variable $v \ge n$ to false does not
satisfy $\varphi$. -/
noncomputable def unsatDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × Cslib.Logic.LegacyPL.CNF) x with
  | some i => decide ((∀ clause ∈ i.2, ∀ l ∈ clause, l.1 < i.1) ∧
      ∀ assign : Fin i.1 → Bool,
        ¬ Cslib.Logic.LegacyPL.CNF.Satisfies
          (fun v => if h : v < i.1 then assign ⟨v, h⟩ else false) i.2)
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete

end

/-! ### Private multi-stack machine combinators for parsing `(ℕ × CNF)` into `satDec` -/

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.Machine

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
        (.push o (fun _ => false) (.goto fun _ => .inr true))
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
private theorem clearToFalse_run (xs : List Bool) (S : Store K) (h : S o = xs) (v : Bool) :
    ∃ T w, Run (machineProg p o) (xs.length + 1) ⟨some (.inr false), v, S⟩
      ⟨some (.inr true), w, T⟩ ∧ T o = [false] := by
  induction xs generalizing S v with
  | nil =>
    refine ⟨update S o [false], false, Run.single ?_, by simp⟩
    simp [machineProg, TM2.stepAux, h]
  | cons a xs ih =>
    have hstep : TM2.step (machineProg p o) ⟨some (.inr false), v, S⟩ =
        some ⟨some (.inr false), false, update S o xs⟩ := by
      simp [TM2.step, machineProg, TM2.stepAux, h]
    obtain ⟨T, w, r, ht⟩ := ih (update S o xs) (by simp) false
    exact ⟨T, w, (Run.head hstep r).of_eq (by simp [Nat.add_comm]), ht⟩

omit [Fintype K] in
theorem isPolyTime_of_partial_failFalse [Finite K] (f : List Bool → List Bool)
    (B : Polynomial Nat)
    (hr : ∀ x, p.Runs (B.eval x.length) (update (fun _ => []) i x)
      (fun a T => (if a.isSome then T o else [false]) = f x)) :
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
    obtain ⟨U, w, r', hu⟩ := clearToFalse_run p o _ T rfl v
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

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.Machine

/-! ### Polynomial-time reduction from `unsatDecᶜ` to `Cslib.CookLevin.satDec` -/

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.UnsatToSat

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.Machine
open MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.Machine.Code
open MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.Machine.Code.Partial
open Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding
open Polynomial

inductive UK
  | input | bound | raw | inClause | clause | lit | name | testName | testBound
  | clBody | clRev | clCount | body | count | out
  deriving DecidableEq

instance : Fintype UK := Fintype.ofList
  [.input, .bound, .raw, .inClause, .clause, .lit, .name, .testName, .testBound,
   .clBody, .clRev, .clCount, .body, .count, .out]
  (fun k => by cases k <;> decide)

local infixr:55 " ⇢ " => Op.bind
noncomputable def useq {A : Type} (p : Op UK Unit) (q : Op UK A) :=
  Op.bind p (fun _ => q)
local infixr:55 " ▷▷ " => useq

def ureq (b : Bool) : Op UK Unit :=
  if b then Op.pure () else Op.fail

noncomputable def uInit : Op UK Unit :=
  Op.split .input .raw ▷▷ Op.norm .raw .bound

noncomputable def uStep : Op UK Bool :=
  Op.empty .inClause ⇢ fun outside =>
  if outside then
    Op.empty .input ⇢ fun done =>
    if done then Op.pure false
    else Op.split .input .clause ▷▷ Op.push .inClause true ▷▷ Op.pure true
  else
    Op.empty .clause ⇢ fun endCl =>
    if endCl then
      Op.singleton .inClause ⇢ fun _ =>
      Op.move .clCount .body ▷▷ Op.push .body false ▷▷
      Op.move .clBody .clRev ▷▷ Op.move .clRev .body ▷▷
      Op.push .count true ▷▷ Op.pure true
    else
      Op.split .clause .lit ▷▷ Op.split .lit .raw ▷▷ Op.singleton .lit ⇢ fun b =>
      Op.norm .raw .name ▷▷ Op.copy .bound .testBound ▷▷ Op.copy .name .testName ▷▷
      Op.lt .testName .testBound ⇢ fun below =>
      ureq below ▷▷ Op.frameOut .name .clBody ▷▷ Op.push .clBody b ▷▷
      Op.push .clCount true ▷▷ Op.pure true

noncomputable def uFinish : Op UK Unit :=
  Op.move .body .out ▷▷ Op.push .out false ▷▷ Op.move .count .out

def ust (x n ic c clB clC body count : List Bool) : Store UK
  | .input => x
  | .bound => n
  | .inClause => ic
  | .clause => c
  | .clBody => clB
  | .clCount => clC
  | .body => body
  | .count => count
  | _ => []

def okLit (n : ℕ) (l : ℕ × Bool) : Bool := decide (l.1 < n)
def okClause (n : ℕ) (c : CNFClause) : Bool := c.all (okLit n)

private theorem decodeNatRaw (x : List Bool) : bitDecode x = some (Computability.decodeNat x) :=
  rfl

private theorem pairParts {x : List Bool} {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β] :
    bitDecode (α := α × β) x = (undelimit x).bind (fun (p, r) =>
      (bitDecode (α := α) p).bind (fun a => (bitDecode (α := β) r).map (a, ·))) := by
  change (match undelimit x with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  cases h : undelimit x with
  | none => rfl
  | some v =>
    obtain ⟨p, r⟩ := v
    cases hp : bitDecode (α := α) p <;> cases hr : bitDecode (α := β) r <;> simp [hp, hr]

theorem pairNat' {x : List Bool} {α : Type} [BitstringEncoding α] :
    bitDecode (α := ℕ × α) x = (undelimit x).bind (fun (p, r) =>
      (bitDecode (α := α) r).map (Computability.decodeNat p, ·)) := by
  simp only [pairParts, decodeNatRaw, Option.bind_some]

theorem uInit_eval (x : List Bool) :
    uInit.eval (ust x [] [] [] [] [] [] []) =
      (undelimit x).map (fun (p, r) => ((), ust r (normalizeNat p) [] [] [] [] [] [])) := by
  cases h : undelimit x with
  | none => simp [uInit, useq, Op.eval_bind, Op.split, ust, h]
  | some v =>
      obtain ⟨p, r⟩ := v
      simp only [uInit, useq, Op.split, put2, Op.norm, Op.eval_bind, ust, List.append_nil, h,
        Option.map_some, Option.bind_some, Function.update_idem, Function.update_self, ne_eq,
        reduceCtorEq, not_false_eq_true, Function.update_of_ne, Option.some.injEq, Prod.mk.injEq,
        true_and]
      funext k; cases k <;> rfl

theorem uFinish_eval (n : List Bool) (φ : CNF) :
    ∃ T, uFinish.eval (ust [] n [] [] [] [] (φ.flatMap encodeClause).reverse
        (List.replicate φ.length true)) =
      some ((), T) ∧ T .out = encodeCNF φ := by
  simp [uFinish, useq, Op.move, Op.eval_bind, Op.push, ust, put2, encodeCNF]

def parseRest (x n body count : List Bool) : Option (Unit × Store UK) :=
  ((bitDecode (α := CNF) x).filter (List.all · (okClause (TM2Recursive.bitsVal n)))).map fun φ =>
    ((), ust [] n [] [] [] [] ((φ.flatMap encodeClause).reverse ++ body)
      (List.replicate φ.length true ++ count))

def parseInClause (x n c : List Bool) (acc : CNFClause) (body count : List Bool) :
    Option (Unit × Store UK) :=
  ((bitDecode (α := CNFClause) c).filter (okClause (TM2Recursive.bitsVal n))).bind fun rest =>
    parseRest x n ((encodeClause (acc ++ rest)).reverse ++ body) (true :: count)

theorem uStep_outside_eval (x n body count : List Bool) :
    uStep.eval (ust x n [] [] [] [] body count) =
      (if x.isEmpty then some (false, ust x n [] [] [] [] body count)
       else (undelimit x).map fun (p, r) =>
         (true, ust r n [true] p [] [] body count)) := by
  by_cases hx : x = []
  · subst hx; simp [uStep, useq, Op.eval_bind, Op.empty, Op.pure, ust]
  have hx' : x.isEmpty = false := List.isEmpty_eq_false_iff.mpr hx
  simp only [hx', Bool.false_eq_true, ↓reduceIte]
  cases h : undelimit x with
  | none => simp [uStep, useq, Op.eval_bind, Op.empty, Op.split, ust, hx', h]
  | some v =>
      obtain ⟨p, r⟩ := v
      simp only [uStep, useq, Op.eval_bind, Op.empty, Op.split, Op.push, Op.pure, ust, put2,
        List.isEmpty_nil, ↓reduceIte, hx', Bool.false_eq_true, h, Option.map_some, Option.bind_some,
        List.append_nil, Option.some.injEq, Prod.mk.injEq, true_and]
      funext k; cases k <;> rfl

theorem uStep_endClause_eval (x n : List Bool) (acc : CNFClause) (body count : List Bool) :
    uStep.eval (ust x n [true] [] (acc.flatMap encodeLit).reverse
        (List.replicate acc.length true) body count) =
      some (true, ust x n [] [] [] [] ((encodeClause acc).reverse ++ body) (true :: count)) := by
  simp only [uStep, useq, Op.eval_bind, Op.empty, Op.singleton, Op.move, Op.push, Op.pure, ust,
    put2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
    show bitDecode (α := Bool) [true] = some true from rfl, Option.map_some, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq, true_and]
  funext k; cases k <;> simp [ust, encodeClause, List.append_assoc]

theorem uStep_lit_eval (x n : List Bool) {c : List Bool} (hc : c ≠ [])
    (acc : CNFClause) (body count : List Bool) :
    uStep.eval (ust x n [true] c (acc.flatMap encodeLit).reverse
        (List.replicate acc.length true) body count) =
      (undelimit c).bind fun (p, r) =>
        (bitDecode (α := ℕ × Bool) p).bind fun l =>
          if l.1 < TM2Recursive.bitsVal n then
            some (true, ust x n [true] r (((acc ++ [l]).flatMap encodeLit).reverse)
              (List.replicate (acc ++ [l]).length true) body count)
          else none := by
  have hc' : c.isEmpty = false := List.isEmpty_eq_false_iff.mpr hc
  cases h : undelimit c with
  | none =>
      simp [uStep, useq, Op.eval_bind, Op.empty, Op.split, ust, hc', h]
  | some v =>
      obtain ⟨p, r⟩ := v
      simp only [Option.bind_some]
      rw [pairNat']
      cases h' : undelimit p with
      | none =>
          simp [uStep, useq, Op.eval_bind, Op.empty, Op.split, ust, put2, hc', h, h']
      | some v =>
          obtain ⟨q, s⟩ := v
          cases h'' : bitDecode (α := Bool) s with
          | none =>
              simp [uStep, useq, Op.eval_bind, Op.empty, Op.split, Op.singleton, ust, put2,
                hc', h, h', h'']
          | some b =>
              by_cases hb : Computability.decodeNat q < TM2Recursive.bitsVal n
              all_goals simp only [uStep, useq, Op.eval_bind, Op.empty, Op.split, Op.singleton,
                Op.norm, normalizeNat_eq_encode_decode, Op.copy, Op.lt, ureq, Op.pure, Op.fail,
                Op.frameOut, Op.push, ust, put2, hc', Bool.false_eq_true, ↓reduceIte,
                List.isEmpty_cons, h, h', h'', Option.map_some, Option.bind_some, Option.bind_none,
                List.append_nil, Function.update_self, Function.update_idem, Function.update_of_ne,
                ne_eq, reduceCtorEq, not_false_eq_true, decide_eq_true_eq,
                TM2Recursive.bitsVal_encodeNat, hb, Option.some.injEq, Prod.mk.injEq, true_and]
              funext k; cases k <;> simp [ust, encodeLit, encodeNatPrefix, List.flatMap_append,
                List.reverse_append, List.reverse_cons, List.replicate_succ]

theorem ufits {x n ic c clB clC body count : List Bool} {B : ℕ}
    (hx : x.length ≤ B) (hn : n.length ≤ B) (hic : ic.length ≤ B) (hc : c.length ≤ B)
    (hclB : clB.length ≤ B) (hclC : clC.length ≤ B) (hb : body.length ≤ B)
    (hcnt : count.length ≤ B) :
    fit (ust x n ic c clB clC body count) B := by
  intro k; cases k <;> simp_all [ust]

theorem uloop_run (x n ic c : List Bool) (acc : CNFClause) (body count : List Bool)
    (N B : ℕ)
    (hx : x.length ≤ N) (hn : n.length ≤ N) (hc : c.length ≤ N) (hN : N ≤ B)
    (hstate : (ic = [] ∧ c = [] ∧ acc = []) ∨ ic = [true])
    (haccB : (acc.flatMap encodeLit).length + (c.length + x.length) * (uStep.C * (N + 1) + 1) ≤ B)
    (haccC : acc.length + c.length ≤ N)
    (hbody : body.length + (acc.flatMap encodeLit).length + acc.length + 1 +
      (2 * x.length + 2 * c.length + ic.length) * (uStep.C * (N + 1) + 1) ≤ B)
    (hcnt : count.length + x.length + ic.length ≤ B) :
    Works (iterate uStep.code)
      ((2 * x.length + 2 * c.length + ic.length + 1) * (uStep.C * (B + 1)))
      (workspace (ust x n ic c (acc.flatMap encodeLit).reverse
        (List.replicate acc.length true) body count))
      (pack (if ic = [] then parseRest x n body count
             else parseInClause x n c acc body count)) := by
  have hfit0 : fit (ust x n ic c (acc.flatMap encodeLit).reverse
      (List.replicate acc.length true) body count) B := by
    apply ufits (hx.trans hN) (hn.trans hN) _ (hc.trans hN) _ _ _ _
    · rcases hstate with ⟨rfl, _, _⟩ | rfl <;> simp; omega
    · simp only [List.length_reverse]; omega
    · simp only [List.length_replicate]; omega
    · omega
    · omega
  have hstep := uStep.run _ B hfit0
  rcases hstate with ⟨rfl, rfl, rfl⟩ | rfl
  · simp only [↓reduceIte, List.flatMap_nil, List.reverse_nil, List.length_nil,
      List.replicate_zero] at hstep ⊢
    rw [uStep_outside_eval] at hstep
    cases x with
    | nil =>
        have hp : parseRest [] n body count = some ((), ust [] n [] [] [] [] body count) := by
          simp [parseRest, show bitDecode (α := CNF) [] = some [] from rfl]
        rw [hp]
        simpa [pack] using repeat_stop (by simpa [pack] using hstep)
    | cons z xs =>
        have hpos : 1 ≤ 2 * (z :: xs).length + 2 * 0 + 0 + 1 := by omega
        have hB := Nat.mul_le_mul_right (uStep.C * (B + 1)) hpos
        rw [Nat.one_mul] at hB
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hu : undelimit (z :: xs) with
        | none =>
            simp only [hu, Option.map_none, pack] at hstep
            have hpr : parseRest (z :: xs) n body count = none := by
              simp [parseRest, decode_list_none_of_undelimit_none (by simp) hu]
            rw [hpr]
            exact (repeat_fail hstep).mono hB
        | some v =>
            obtain ⟨p, r⟩ := v
            have he := (undelimit_eq_some_iff _ _ _).mp hu
            have hl := congrArg List.length he
            simp only [List.length_append, length_delimit] at hl
            simp only [hu, Option.map_some, pack] at hstep
            have hdec1 : 2 * r.length + 2 * p.length + ([true] : List Bool).length <
                2 * (z :: xs).length + 2 * ([] : List Bool).length + ([] : List Bool).length := by
              have h1 : ([true] : List Bool).length = 1 := rfl
              simp only [h1, List.length_nil]
              omega
            have hrec := uloop_run r n [true] p [] body count N B
              (by omega) hn (by omega) hN (Or.inr rfl)
              (by
                simp only [List.flatMap_nil, List.length_nil, zero_add] at haccB ⊢
                have hm := Nat.mul_le_mul_right (uStep.C * (N + 1) + 1)
                  (show p.length + r.length ≤ (z :: xs).length by omega)
                omega)
              (by simp only [List.length_nil, zero_add]; omega)
              (by
                have h1 : ([true] : List Bool).length = 1 := rfl
                simp only [List.flatMap_nil, List.length_nil, h1, Nat.mul_zero,
                  Nat.add_zero] at hbody ⊢
                have hm := Nat.mul_le_mul_right (uStep.C * (N + 1) + 1)
                  (show 2 * r.length + 2 * p.length + 1 ≤ 2 * (z :: xs).length by omega)
                omega)
              (by
                have h1 : ([true] : List Bool).length = 1 := rfl
                simp only [List.length_nil, h1, Nat.add_zero] at hcnt ⊢
                omega)
            simp only [List.cons_ne_self, ↓reduceIte, List.flatMap_nil, List.reverse_nil,
              List.length_nil, List.replicate_zero] at hrec
            have hpeq : parseRest (z :: xs) n body count = parseInClause r n p [] body count := by
              unfold parseInClause
              unfold parseRest
              rw [he, decode_list_delimit]
              cases hp : bitDecode (α := CNFClause) p with
              | none => simp
              | some cl =>
                  cases hok : okClause (TM2Recursive.bitsVal n) cl with
                  | false =>
                      cases hr : bitDecode (α := CNF) r with
                      | none => simp [hok, Option.filter]
                      | some cs => simp [hok, Option.filter]
                  | true =>
                      cases hr : bitDecode (α := CNF) r with
                      | none => simp [hok, Option.filter]
                      | some cs =>
                          cases hcs : cs.all (okClause (TM2Recursive.bitsVal n)) with
                          | false => simp [hok, hcs, Option.filter]
                          | true =>
                              have hrep : List.replicate cs.length true ++ true :: count =
                                  List.replicate (cs.length + 1) true ++ count := by
                                rw [List.replicate_succ', List.append_assoc]; rfl
                              simp [hok, hcs, Option.filter, List.append_assoc, hrep]
            rw [hpeq]
            apply (repeat_more hstep hrec).mono
            have h1 : ([true] : List Bool).length = 1 := rfl
            simp only [h1, Nat.mul_zero, Nat.add_zero]
            have hadd : uStep.C * (B + 1) +
                (2 * r.length + 2 * p.length + 1 + 1) * (uStep.C * (B + 1)) =
                (2 * r.length + 2 * p.length + 1 + 1 + 1) * (uStep.C * (B + 1)) := by ring
            rw [hadd]
            exact Nat.mul_le_mul_right (uStep.C * (B + 1)) (by omega)
  · simp only [List.cons_ne_self, ↓reduceIte] at hstep ⊢
    cases c with
    | nil =>
        rw [uStep_endClause_eval] at hstep
        simp only [pack, Option.map_some] at hstep
        have hrec := uloop_run x n [] [] [] ((encodeClause acc).reverse ++ body) (true :: count)
          N B hx hn (by simp) hN (Or.inl ⟨rfl, rfl, rfl⟩)
          (by simp only [List.flatMap_nil, List.length_nil, zero_add] at haccB ⊢; omega)
          (by simp)
          (by
            simp only [List.flatMap_nil, List.length_nil, List.length_append, List.length_reverse,
              encodeClause, List.length_cons, List.length_replicate, Nat.mul_zero,
              Nat.add_zero] at hbody ⊢
            have hmul : (2 * x.length + 1) * (uStep.C * (N + 1) + 1) =
                2 * x.length * (uStep.C * (N + 1) + 1) + (uStep.C * (N + 1) + 1) := by ring
            rw [hmul] at hbody
            omega)
          (by simp only [List.length_cons, List.length_nil] at hcnt ⊢; omega)
        simp only [↓reduceIte, List.flatMap_nil, List.reverse_nil, List.length_nil,
          List.replicate_zero] at hrec
        have hpeq : parseInClause x n [] acc body count =
            parseRest x n ((encodeClause acc).reverse ++ body) (true :: count) := by
          simp [parseInClause, okClause, show bitDecode (α := CNFClause) [] = some [] from rfl,
            Option.filter]
        rw [hpeq]
        apply (repeat_more hstep hrec).mono
        simp only [List.length_nil, List.length_cons, Nat.mul_zero, Nat.add_zero]
        have hadd : uStep.C * (B + 1) + (2 * x.length + 1) * (uStep.C * (B + 1)) =
            (2 * x.length + 1 + 1) * (uStep.C * (B + 1)) := by ring
        exact le_of_eq hadd
    | cons z cs =>
        rw [uStep_lit_eval _ _ (by simp)] at hstep
        have hpos : 1 ≤ 2 * x.length + 2 * (z :: cs).length + 1 + 1 := by omega
        have hB := Nat.mul_le_mul_right (uStep.C * (B + 1)) hpos
        rw [Nat.one_mul] at hB
        cases hu : undelimit (z :: cs) with
        | none =>
            simp only [hu, Option.bind_none, pack, Option.map_none] at hstep
            have hpeq : parseInClause x n (z :: cs) acc body count = none := by
              simp [parseInClause, decode_list_none_of_undelimit_none (by simp) hu]
            rw [hpeq]
            exact (repeat_fail hstep).mono hB
        | some v =>
            obtain ⟨p, r⟩ := v
            have he := (undelimit_eq_some_iff _ _ _).mp hu
            have hl := congrArg List.length he
            simp only [List.length_append, length_delimit] at hl
            simp only [hu, Option.bind_some] at hstep
            cases hlit : bitDecode (α := ℕ × Bool) p with
            | none =>
                simp only [hlit, Option.bind_none, pack, Option.map_none] at hstep
                have hpeq : parseInClause x n (z :: cs) acc body count = none := by
                  simp [parseInClause, he, decode_list_delimit, hlit]
                rw [hpeq]
                exact (repeat_fail hstep).mono hB
            | some l =>
                simp only [hlit, Option.bind_some] at hstep
                by_cases hlt : l.1 < TM2Recursive.bitsVal n
                · simp only [hlt, ↓reduceIte, pack, Option.map_some] at hstep
                  have hsize := uStep.size (ust x n [true] (z :: cs) [] [] [] []) N _ _
                    (ufits hx hn (by simp; omega) hc (by simp) (by simp) (by simp) (by simp))
                    (by
                      have hs0 := uStep_lit_eval x n (c := z :: cs) (by simp) [] [] []
                      simpa [hu, hlit, hlt] using hs0)
                    UK.clBody
                  have hlit_len : (encodeLit l).length ≤ uStep.C * (N + 1) := by
                    simpa [ust] using hsize
                  have hdec3 : 2 * x.length + 2 * r.length + ([true] : List Bool).length <
                      2 * x.length + 2 * (z :: cs).length + ([true] : List Bool).length := by
                    omega
                  have hrec := uloop_run x n [true] r (acc ++ [l]) body count N B
                    hx hn (by omega) hN (Or.inr rfl)
                    (by
                      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                        List.append_nil, List.length_append]
                      have hm : ((r.length + x.length) + 1) * (uStep.C * (N + 1) + 1) ≤
                          ((z :: cs).length + x.length) * (uStep.C * (N + 1) + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hm
                      omega)
                    (by simp only [List.length_append, List.length_singleton]; omega)
                    (by
                      have h1 : ([true] : List Bool).length = 1 := rfl
                      have h2 : ([l] : CNFClause).length = 1 := rfl
                      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                        List.append_nil, List.length_append, h1, h2] at hbody ⊢
                      have hm :
                          ((2 * x.length + 2 * r.length + 1) + 1) * (uStep.C * (N + 1) + 1) ≤
                          (2 * x.length + 2 * (z :: cs).length + 1) * (uStep.C * (N + 1) + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hm
                      omega)
                    hcnt
                  simp only [List.cons_ne_self, ↓reduceIte] at hrec
                  have hpeq : parseInClause x n (z :: cs) acc body count =
                      parseInClause x n r (acc ++ [l]) body count := by
                    unfold parseInClause
                    rw [he, decode_list_delimit, hlit]
                    simp only [Option.bind_some]
                    cases hr : bitDecode (α := CNFClause) r with
                    | none => simp
                    | some rs =>
                        simp only [Option.map_some, Option.filter, okClause, List.all_cons, okLit,
                          decide_eq_true hlt, Bool.true_and, List.append_assoc,
                          List.singleton_append]
                        by_cases hrs : rs.all (okLit (TM2Recursive.bitsVal n)) = true <;> simp [hrs]
                  rw [hpeq]
                  apply (repeat_more hstep hrec).mono
                  have h1 : ([true] : List Bool).length = 1 := rfl
                  simp only [h1]
                  have hadd : uStep.C * (B + 1) +
                      (2 * x.length + 2 * r.length + 1 + 1) * (uStep.C * (B + 1)) =
                      (2 * x.length + 2 * r.length + 1 + 1 + 1) * (uStep.C * (B + 1)) := by ring
                  rw [hadd]
                  exact Nat.mul_le_mul_right (uStep.C * (B + 1)) (by omega)
                · simp only [hlt, ↓reduceIte, pack, Option.map_none] at hstep
                  have hpeq : parseInClause x n (z :: cs) acc body count = none := by
                    unfold parseInClause
                    rw [he, decode_list_delimit, hlit]
                    simp only [Option.bind_some]
                    cases hr : bitDecode (α := CNFClause) r with
                    | none => simp
                    | some rs =>
                        simp [okClause, okLit, hlt, Option.filter]
                  rw [hpeq]
                  exact (repeat_fail hstep).mono hB
termination_by 2 * x.length + 2 * c.length + ic.length
decreasing_by
  · subst_vars; exact hdec1
  · simp_wf; subst_vars; simp only [List.length_cons, List.length_nil]; omega
  · subst_vars; exact hdec3

noncomputable def uCode : Machine.P (Option UK) Unit :=
  Partial.bind uInit.code (fun _ => Partial.bind (iterate uStep.code) (fun _ => uFinish.code))

def unsatToSat (x : List Bool) : List Bool :=
  match bitDecode (α := ℕ × CNF) x with
  | none => [false]
  | some (n, φ) => if φ.all (okClause n) then encodeCNF φ else [false]

theorem isPolyTime_unsatToSat : IsPolyTime unsatToSat := by
  classical
  let D := growth (iterate uStep.code) (some UK.input) (some UK.out)
  let N : Polynomial ℕ := C 2 * (X + 1)
  let B := (C 3 * N + 2) * (C uStep.C * (N + 1) + 2)
  let T := (C 2 * X + 1) * (C uStep.C * (B + 1))
  let F := C uFinish.C * (N + C D * T + 1)
  apply isPolyTime_of_partial_failFalse uCode (some UK.input) (some UK.out) unsatToSat
    (C uInit.C * (X + 1) + T + F)
  intro x
  have hstart : Function.update (fun _ : Option UK => []) (some UK.input) x =
      workspace (ust x [] [] [] [] [] [] []) := by
    funext j; rcases j with _ | j <;> first | rfl | cases j <;> rfl
  rw [hstart]
  let n := N.eval x.length
  let b := B.eval x.length
  let t := T.eval x.length
  have hn : n = 2 * (x.length + 1) := by simp [n, N]
  have hb : b = (3 * n + 2) * (uStep.C * (n + 1) + 2) := by simp [b, B, n]
  have ht : t = (2 * x.length + 1) * (uStep.C * (b + 1)) := by simp [t, T, b]
  have hneed : (C uInit.C * (X + 1) + T + F).eval x.length =
      uInit.C * (x.length + 1) + t + uFinish.C * (n + D * t + 1) := by
    simp only [F, n, t, eval_add, eval_mul, eval_C, eval_X, eval_one]
  rw [hneed]
  have h0 := uInit.run (ust x [] [] [] [] [] [] []) x.length (fun k => by cases k <;> simp [ust])
  rw [uInit_eval] at h0
  unfold uCode
  have toEq : unsatToSat x =
      ((undelimit x).bind fun (p, r) =>
        Option.map encodeCNF
          ((bitDecode (α := CNF) r).filter (·.all (okClause (Computability.decodeNat p))))).getD
        [false] := by
    unfold unsatToSat
    rw [pairNat']
    cases h : undelimit x with
    | none => rfl
    | some q =>
        obtain ⟨p, r⟩ := q
        cases hr : bitDecode (α := CNF) r with
        | none => simp [hr]
        | some φ =>
            cases hφ : φ.all (okClause (Computability.decodeNat p)) <;>
              simp [hr, hφ, Option.filter, -List.all_eq_true]
  rw [toEq]
  cases hu : undelimit x with
  | none =>
      simp only [hu, Option.map_none, pack] at h0
      have h := bind_none (q := fun _ => Partial.bind (iterate uStep.code) (fun _ => uFinish.code))
        h0
      exact h.weaken (by omega) (fun a U he => by cases a <;> simp_all)
  | some q =>
      obtain ⟨p, r⟩ := q
      simp only [hu, Option.map_some, pack] at h0
      let m := normalizeNat p
      have hem : TM2Recursive.bitsVal m = Computability.decodeNat p := by
        simp [m, normalizeNat_eq_encode_decode, TM2Recursive.bitsVal_encodeNat]
      have hl := congrArg List.length ((undelimit_eq_some_iff _ _ _).mp hu)
      simp only [List.length_append, length_delimit] at hl
      have hrn : r.length ≤ n := by omega
      have hmn : m.length ≤ n := by have := length_normalizeNat_le p; dsimp [m]; omega
      have hnb : n ≤ b := by
        rw [hb]
        have h1 : n ≤ 3 * n + 2 := by omega
        exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hfit : fit (workspace (ust r m [] [] [] [] [] [])) n := by
        intro j; rcases j with _ | j
        · simp [workspace]
        · cases j <;> simp_all [ust, workspace]
      have h1 := uloop_run r m [] [] [] [] [] n b hrn hmn (by simp) hnb
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (by
          simp only [List.flatMap_nil, List.length_nil, zero_add]
          rw [hb]
          have h1 : r.length ≤ 3 * n + 2 := by omega
          have h2 : uStep.C * (n + 1) + 1 ≤ uStep.C * (n + 1) + 2 := by omega
          exact Nat.mul_le_mul h1 h2)
        (by simp)
        (by
          simp only [List.flatMap_nil, List.length_nil, zero_add, Nat.mul_zero, add_zero]
          rw [hb]
          have h1 : 2 * r.length + 1 ≤ 3 * n + 2 := by omega
          have h2 : 1 + 2 * r.length * (uStep.C * (n + 1) + 1) ≤
              (2 * r.length + 1) * (uStep.C * (n + 1) + 2) := by
            have := Nat.mul_le_mul_left (2 * r.length)
              (show uStep.C * (n + 1) + 1 ≤ uStep.C * (n + 1) + 2 by omega)
            simp only [Nat.add_mul, Nat.one_mul]; omega
          exact h2.trans (Nat.mul_le_mul_right _ h1))
        (by
          simp only [List.length_nil, zero_add, add_zero]
          rw [hb]
          exact (show r.length ≤ 3 * n + 2 by omega).trans
            (Nat.le_mul_of_pos_right _ (by omega)))
      simp only [↓reduceIte, List.flatMap_nil, List.reverse_nil, List.length_nil,
        List.replicate_zero, Nat.mul_zero, Nat.add_zero] at h1
      have hle : (2 * r.length + 1) * (uStep.C * (b + 1)) ≤ t := by
        rw [ht]; exact Nat.mul_le_mul_right _ (by omega)
      replace h1 := h1.mono hle
      simp only [parseRest, hem, List.append_nil] at h1
      simp only [Option.bind_some]
      cases hd : (bitDecode (α := CNF) r).filter (·.all (okClause (Computability.decodeNat p))) with
      | none =>
          simp only [hd, Option.map_none, pack] at h1
          have h := bind_some
            (q := fun _ => Partial.bind (iterate uStep.code) (fun _ => uFinish.code)) h0
            (bind_none (q := fun _ => uFinish.code) h1)
          exact h.weaken (by omega) (fun a U he => by cases a <;> simp_all)
      | some φ =>
          simp only [hd, Option.map_some, pack] at h1
          let S := ust [] m [] [] [] [] (φ.flatMap encodeClause).reverse
            (List.replicate φ.length true)
          have hf := fit_after (iterate uStep.code) (some UK.input) (some UK.out) h1 hfit
          have hf' : fit S (n + D * t) := fun k => hf (some k)
          have h2 := uFinish.run S _ hf'
          obtain ⟨U, hU, hout⟩ := uFinish_eval m φ
          change uFinish.eval S = _ at hU
          rw [hU] at h2
          have h := bind_some
            (q := fun _ => Partial.bind (iterate uStep.code) (fun _ => uFinish.code)) h0
            (bind_some (q := fun _ => uFinish.code) h1 h2)
          apply h.weaken (by omega)
          intro a V he
          cases a with
          | none => cases he
          | some a =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
              exact hout

theorem unsat_mem_coNP : unsatDec ∈ MetaMathlibExt.ComplexityTheory.coNP := by
  classical
  change unsatDecᶜ ∈ MetaMathlibExt.ComplexityTheory.NP
  refine MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1
    ⟨unsatToSat, isPolyTime_unsatToSat, fun x => ?_⟩
  have hsat_empty : satDec [false] = true := by
    have h1 : [false] = encodeCNF [] := rfl
    rw [h1, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by intro c hc; cases hc⟩
  change (!unsatDec x) = satDec (unsatToSat x)
  unfold unsatDec unsatToSat
  cases hd : bitDecode (α := ℕ × CNF) x with
  | none => simp [hsat_empty]
  | some i =>
      obtain ⟨n, φ⟩ := i
      dsimp only
      have hall_iff : φ.all (okClause n) = true ↔ ∀ c ∈ φ, ∀ l ∈ c, l.1 < n := by
        simp [okClause, okLit]
      by_cases hok : φ.all (okClause n) = true
      · have hwf : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n := hall_iff.mp hok
        simp only [hok, ↓reduceIte]
        rw [Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not,
          Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF, cnfSat_iff_exists_satisfies]
        rw [and_iff_right hwf]
        simp only [not_forall, Classical.not_not]
        constructor
        · rintro ⟨assign, ha⟩
          exact ⟨_, ha⟩
        · rintro ⟨a, ha⟩
          refine ⟨fun v => a v.1, ?_⟩
          intro c hc
          obtain ⟨l, hl, hls⟩ := ha c hc
          refine ⟨l, hl, ?_⟩
          have hlt := hwf c hc l hl
          simpa [CNFLiteral.Satisfies, hlt] using hls
      · have hnw : ¬ (∀ c ∈ φ, ∀ l ∈ c, l.1 < n) := mt hall_iff.mpr hok
        simp only [hok, Bool.false_eq_true, ↓reduceIte, hsat_empty]
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        exact fun h => hnw h.1

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.UnsatToSat

/-! ### Polynomial-time reduction from `satDec` to `unsatDecᶜ` via `TokThen` -/

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.SatToUnsat

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.SatVerifier Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

inductive EK | T | O | U deriving DecidableEq

instance : Fintype EK := Fintype.ofList [.T, .O, .U] (fun k => by cases k <;> decide)

@[reducible] def EΓ : EK → Type
  | .T => Sym
  | .O => Bool
  | .U => Bool

instance (k : EK) : Fintype (EΓ k) := by cases k <;> infer_instance

inductive ELab | walk | pref | done deriving DecidableEq

instance : Fintype ELab := Fintype.ofList [.walk, .pref, .done] (fun l => by cases l <;> decide)

def d0 (bs : List Bool) : List Bool := bs.flatMap (fun b => [true, b])

theorem delimit_eq_d0 (bs : List Bool) : delimit bs = d0 bs ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, d0, ih]

theorem d0_append (a b : List Bool) : d0 (a ++ b) = d0 a ++ d0 b :=
  List.flatMap_append

theorem d0_flatMap {α : Type} (l : List α) (f : α → List Bool) :
    d0 (l.flatMap f) = l.flatMap (fun x => d0 (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [d0_append, ih]

theorem d0_d0_d0 (bs : List Bool) :
    d0 (d0 (d0 bs)) = bs.flatMap (fun b => [true, true, true, true, true, true, true, b]) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have h1 : d0 (b :: bs) = [true, b] ++ d0 bs := rfl
      rw [h1, d0_append, d0_append, ih]
      simp [d0]

theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun a => delimit (bitEncode a)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      change delimit (bitEncode a) ++ bitEncode t = _
      rw [ih]; rfl

def symBits : Sym → List Bool
  | .bit b => [true, true, true, true, true, true, true, b]
  | .lit p => [true, true, true, false, true, true, true, p, true, false]
  | .cl => [false]
  | _ => []

theorem flatMap_symBits_litToks (l : ℕ × Bool) :
    (litToks l).flatMap symBits = d0 (delimit (bitEncode l)) := by
  have hbit : bitEncode l = d0 (Computability.encodeNat l.1) ++ [false, l.2] := by
    change delimit (Computability.encodeNat l.1) ++ [l.2] = _
    rw [delimit_eq_d0, List.append_assoc]; rfl
  rw [hbit, delimit_eq_d0, d0_append, d0_append, d0_append, d0_d0_d0]
  have hconst : d0 (d0 [false, l.2]) ++ d0 [false] =
      [true, true, true, false, true, true, true, l.2, true, false] := by
    simp [d0]
  rw [List.append_assoc, hconst]
  simp [litToks, List.flatMap_map, symBits]

theorem flatMap_symBits_clauseToks (c : CNFClause) :
    (clauseToks c).flatMap symBits = delimit (bitEncode c) := by
  rw [bitEncode_list, delimit_eq_d0, d0_flatMap]
  simp only [clauseToks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, symBits, List.flatMap_assoc]
  congr 1
  exact List.flatMap_congr fun l _ => flatMap_symBits_litToks l

theorem flatMap_symBits_toks (φ : CNF) :
    (toks φ).flatMap symBits = bitEncode φ := by
  rw [bitEncode_list]
  simp only [toks, List.flatMap_assoc]
  exact List.flatMap_congr fun c _ => flatMap_symBits_clauseToks c

def prefBits : ℕ → List Bool
  | 0 => [true, true, false]
  | k + 1 => [true, false] ++ prefBits k

theorem delimit_two_pow (k : ℕ) :
    delimit (Computability.encodeNat (2 ^ k)) = prefBits k := by
  rw [Emit3.encodeNat_two_pow, delimit_eq_d0, d0_append]
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, prefBits]
      change [true, false] ++ (d0 (List.replicate k false) ++ d0 [true] ++ [false]) = _
      rw [ih]

theorem bitEncode_pair_two_pow (φ : CNF) :
    bitEncode ((2 ^ (toks φ).length : ℕ), φ) = prefBits (toks φ).length ++ bitEncode φ := by
  change delimit (Computability.encodeNat (2 ^ (toks φ).length)) ++ bitEncode φ = _
  rw [delimit_two_pow]

def pushBitsO : List Bool → TM2.Stmt EΓ ELab Bool → TM2.Stmt EΓ ELab Bool
  | [], q => q
  | b :: bs, q => .push .O (fun _ => b) (pushBitsO bs q)

theorem stepAux_pushBitsO (bs : List Bool) (q : TM2.Stmt EΓ ELab Bool) (v : Bool)
    (S : ∀ k, List (EΓ k)) :
    TM2.stepAux (pushBitsO bs q) v S =
      TM2.stepAux q v (Function.update S .O (bs.reverse ++ S .O)) := by
  induction bs generalizing S with
  | nil => simp [pushBitsO]
  | cons b bs ih =>
      simp only [pushBitsO, TM2.stepAux, ih, Function.update_idem, Function.update_self,
        List.reverse_cons, List.append_assoc, List.singleton_append]

def emitProg : ELab → TM2.Stmt EΓ ELab Bool
  | .walk =>
      .peek .T (fun _ o => o.isSome) <| .branch id
        (.peek .T (fun _ o => o == some .cl) <| .branch id
          (.pop .T (fun v _ => v) <| .push .U (fun _ => true) <|
            pushBitsO (symBits .cl).reverse (.goto fun _ => .walk))
          (.peek .T (fun _ o => o == some (.lit true)) <| .branch id
            (.pop .T (fun v _ => v) <| .push .U (fun _ => true) <|
              pushBitsO (symBits (.lit true)).reverse (.goto fun _ => .walk))
            (.peek .T (fun _ o => o == some (.lit false)) <| .branch id
              (.pop .T (fun v _ => v) <| .push .U (fun _ => true) <|
                pushBitsO (symBits (.lit false)).reverse (.goto fun _ => .walk))
              (.peek .T (fun _ o => o == some (.bit true)) <| .branch id
                (.pop .T (fun v _ => v) <| .push .U (fun _ => true) <|
                  pushBitsO (symBits (.bit true)).reverse (.goto fun _ => .walk))
                (.peek .T (fun _ o => o == some (.bit false)) <| .branch id
                  (.pop .T (fun v _ => v) <| .push .U (fun _ => true) <|
                    pushBitsO (symBits (.bit false)).reverse (.goto fun _ => .walk))
                  (.pop .T (fun v _ => v) <| .push .U (fun _ => true) <|
                    .goto fun _ => .walk))))))
        (pushBitsO [false, true, true] (.goto fun _ => .pref))
  | .pref =>
      .peek .U (fun _ o => o.isSome) <| .branch id
        (.pop .U (fun v _ => v) <|
          pushBitsO [false, true] (.goto fun _ => .pref))
        (.goto fun _ => .done)
  | .done => .halt

def est (t : List Sym) (o u : List Bool) : ∀ k, List (EΓ k)
  | .T => t
  | .O => o
  | .U => u

private theorem est_updT (t t' : List Sym) (o u : List Bool) :
    Function.update (est t o u) .T t' = est t' o u := by
  funext k; cases k <;> rfl

private theorem est_updO (t : List Sym) (o o' u : List Bool) :
    Function.update (est t o u) .O o' = est t o' u := by
  funext k; cases k <;> rfl

private theorem est_updU (t : List Sym) (o u u' : List Bool) :
    Function.update (est t o u) .U u' = est t o u' := by
  funext k; cases k <;> rfl

theorem walk_step_cons (s : Sym) (ts : List Sym) (o u : List Bool) (v : Bool) :
    ∃ w, TM2.step emitProg ⟨some .walk, v, est (s :: ts) o u⟩ =
      some ⟨some .walk, w, est ts (symBits s ++ o) (true :: u)⟩ := by
  cases s with
  | cl =>
      refine ⟨true, ?_⟩
      simp [TM2.step, emitProg, TM2.stepAux, stepAux_pushBitsO, est, est_updT, est_updO, est_updU,
        symBits]
  | lit p =>
      cases p
      · refine ⟨true, ?_⟩
        simp [TM2.step, emitProg, TM2.stepAux, stepAux_pushBitsO, est, est_updT, est_updO, est_updU,
          symBits]
      · refine ⟨true, ?_⟩
        simp [TM2.step, emitProg, TM2.stepAux, stepAux_pushBitsO, est, est_updT, est_updO, est_updU,
          symBits]
  | bit b =>
      cases b
      · refine ⟨true, ?_⟩
        simp [TM2.step, emitProg, TM2.stepAux, stepAux_pushBitsO, est, est_updT, est_updO, est_updU,
          symBits]
      · refine ⟨true, ?_⟩
        simp [TM2.step, emitProg, TM2.stepAux, stepAux_pushBitsO, est, est_updT, est_updO, est_updU,
          symBits]
  | val b =>
      refine ⟨false, ?_⟩
      simp [TM2.step, emitProg, TM2.stepAux, est, est_updT, est_updU, symBits]
  | dead =>
      refine ⟨false, ?_⟩
      simp [TM2.step, emitProg, TM2.stepAux, est, est_updT, est_updU, symBits]

theorem walk_run (ts : List Sym) (o u : List Bool) (v : Bool) :
    ∃ w, Run emitProg (ts.length + 1) ⟨some .walk, v, est ts o u⟩
      ⟨some .pref, w, est [] ([true, true, false] ++ ts.reverse.flatMap symBits ++ o)
        (List.replicate ts.length true ++ u)⟩ := by
  induction ts generalizing o u v with
  | nil =>
      refine ⟨false, Run.single ?_⟩
      simp [emitProg, TM2.stepAux, stepAux_pushBitsO, est, est_updO]
  | cons s ts ih =>
      obtain ⟨w1, h1⟩ := walk_step_cons s ts o u v
      obtain ⟨w2, h2⟩ := ih (symBits s ++ o) (true :: u) w1
      have hrep : List.replicate ts.length true ++ true :: u =
          List.replicate (ts.length + 1) true ++ u := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      refine ⟨w2, ?_⟩
      have hr := Run.head h1 h2
      simpa only [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc, hrep, Nat.add_comm 1] using hr

def repTF : ℕ → List Bool
  | 0 => []
  | k + 1 => [true, false] ++ repTF k

theorem prefBits_eq (k : ℕ) : prefBits k = repTF k ++ [true, true, false] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefBits, repTF, ih]

theorem repTF_append (k : ℕ) : repTF k ++ [true, false] = [true, false] ++ repTF k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repTF, ih]

theorem pref_run (k : ℕ) (o : List Bool) (v : Bool) :
    ∃ w, Run emitProg (k + 1) ⟨some .pref, v, est [] o (List.replicate k true)⟩
      ⟨some .done, w, est [] (repTF k ++ o) []⟩ := by
  induction k generalizing o v with
  | zero =>
      refine ⟨false, Run.single ?_⟩
      simp [emitProg, TM2.stepAux, est, repTF]
  | succ k ih =>
      have hstep : TM2.step emitProg
          ⟨some .pref, v, est [] o (true :: List.replicate k true)⟩ =
          some ⟨some .pref, true, est [] ([true, false] ++ o) (List.replicate k true)⟩ := by
        simp [TM2.step, emitProg, TM2.stepAux, stepAux_pushBitsO, est, est_updU, est_updO]
      obtain ⟨w, hrest⟩ := ih ([true, false] ++ o) true
      refine ⟨w, ?_⟩
      have hr := Run.head hstep hrest
      have happ : repTF k ++ ([true, false] ++ o) = repTF (k + 1) ++ o := by
        rw [← List.append_assoc, repTF_append, List.append_assoc]; rfl
      simpa only [List.replicate_succ, happ, Nat.add_comm 1] using hr

def unsatBit : List Bool := bitEncode ((0 : ℕ), ([[]] : CNF))

abbrev unsatEmitter : Emitter where
  K := EK
  Γ := EΓ
  L := ELab
  prog := emitProg
  start := .walk
  done := .done
  start_ne_done := by decide
  prog_done := rfl
  cT := .T
  cO := .O
  cT_ne_cO := by decide
  iT := Equiv.refl _
  eO := Equiv.refl _
  g φ := bitEncode ((2 ^ (toks φ).length : ℕ), φ)
  noOut := unsatBit
  B n := 2 * n + 2
  B_mono a b h := by dsimp only; omega
  run φ v St hT hO h0 := by
    have hSt : St = est (toks φ).reverse [] [] := by
      funext k; cases k with
      | T => simpa [est] using hT
      | O => simpa [est] using hO
      | U => simpa [est] using h0 .U (by decide) (by decide)
    rw [hSt]
    obtain ⟨w1, hr1⟩ := walk_run (toks φ).reverse [] [] v
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
      flatMap_symBits_toks] at hr1
    obtain ⟨w2, hr2⟩ := pref_run (toks φ).length ([true, true, false] ++ bitEncode φ) w1
    refine ⟨w2, est [] (repTF (toks φ).length ++ ([true, true, false] ++ bitEncode φ)) [],
      (hr1.trans hr2).le (by omega), ?_⟩
    simp [est, bitEncode_pair_two_pow, prefBits_eq, List.append_assoc]

theorem isPolyTime_satToUnsat : IsPolyTime (TokThen.out unsatEmitter) := by
  exact TokThen.isPolyTime_out unsatEmitter [.T, .O, .U] (by decide)
    (fun k => by cases k <;> decide)
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 5)
    (fun n => by simp; omega)

private theorem le_length_flatMap {α β : Type} {f : α → List β} {a : α} {l : List α}
    (h : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := ih hmem; omega

theorem var_lt_two_pow_toks (φ : CNF) {c : CNFClause} (hc : c ∈ φ) {l : ℕ × Bool}
    (hl : l ∈ c) : l.1 < 2 ^ (toks φ).length := by
  have h1 : l.1 < 2 ^ l.1.size := Nat.size_le.mp le_rfl
  have h2 : l.1.size = (Computability.encodeNat l.1).length :=
    (MetaMathlibExt.BinaryNatEncoding.length_encodeNat l.1).symm
  have h3 : (Computability.encodeNat l.1).length ≤ (litToks l).length := by
    simp [litToks]
  have h4 : (litToks l).length ≤ (clauseToks c).length := by
    have := le_length_flatMap (f := litToks) hl
    simp only [clauseToks, List.length_append, List.length_singleton]
    omega
  have h5 : (clauseToks c).length ≤ (toks φ).length :=
    le_length_flatMap (f := clauseToks) hc
  exact lt_of_lt_of_le h1 (by rw [h2]; exact Nat.pow_le_pow_right (by omega) (by omega))

theorem unsatDec_unsatBit :
    MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.unsatDec unsatBit = true := by
  unfold MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.unsatDec unsatBit
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨(by intro c hc l hl; simp only [List.mem_singleton] at hc; subst hc; cases hl),
    fun assign h => ?_⟩
  obtain ⟨l, hl, _⟩ := h [] (by simp)
  cases hl

theorem satDec_eq_not_unsatDec (x : List Bool) :
    satDec x = (!MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.unsatDec
      (TokThen.out unsatEmitter x)) := by
  classical
  unfold TokThen.out unsatEmitter
  cases hd : decodeCNF x with
  | none =>
      have hnsat : satDec x = false := by
        cases hs : satDec x with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨w, _, hw⟩ := (Cslib.CookLevin.satVerifier_verifies x).mp hs
            simp [Cslib.CookLevin.satVerifier_none hd] at hw
      simp [hnsat, unsatDec_unsatBit]
  | some φ =>
      have hx : x = encodeCNF φ := (Cslib.CookLevin.decodeCNF_eq_some_iff x φ).mp hd
      subst hx
      unfold MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.unsatDec
      rw [bitDecode_bitEncode]
      dsimp only
      have hwf : ∀ clause ∈ φ, ∀ l ∈ clause, l.1 < 2 ^ (toks φ).length :=
        fun c hc l hl => var_lt_two_pow_toks φ hc hl
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not,
        Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF, cnfSat_iff_exists_satisfies]
      rw [and_iff_right hwf]
      simp only [not_forall, Classical.not_not]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨fun v => a v.1, ?_⟩
        intro c hc
        obtain ⟨l, hl, hls⟩ := ha c hc
        refine ⟨l, hl, ?_⟩
        have hlt := hwf c hc l hl
        simpa [CNFLiteral.Satisfies, hlt] using hls
      · rintro ⟨assign, ha⟩
        exact ⟨_, ha⟩

theorem unsat_coNPHard :
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.coNP →
        Cslib.CookLevin.PolyManyOneRed L
          MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.unsatDec := by
  intro L hL
  obtain ⟨f, hf, hLf⟩ := MetaMathlibExt.cook_levin_SAT_np_complete.2 Lᶜ hL
  refine ⟨TokThen.out unsatEmitter ∘ f, hf.comp isPolyTime_satToUnsat, fun x => ?_⟩
  have h1 : (!L x) = satDec (f x) := hLf x
  rw [Function.comp_apply, ← Bool.not_not (L x), h1, satDec_eq_not_unsatDec, Bool.not_not]

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete.SatToUnsat

/-! ### Main theorem: UNSAT is coNP-complete -/

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete

/-- **UNSAT is coNP-complete.** The UNSAT decision problem lies in coNP, and every decision
problem in coNP has a polynomial-time many-one reduction to it.

Source: S. A. Cook, "The complexity of theorem-proving
procedures", Proceedings of the Third Annual ACM Symposium on Theory of Computing (STOC
1971), 151-158; L. A. Levin, "Universal search problems", Problems of Information
Transmission 9 (1973), 265-266. -/
public theorem unsat_conp_complete :
    unsatDec ∈ MetaMathlibExt.ComplexityTheory.coNP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.coNP →
          Cslib.CookLevin.PolyManyOneRed L unsatDec :=
  ⟨UnsatToSat.unsat_mem_coNP, SatToUnsat.unsat_coNPHard⟩

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete

