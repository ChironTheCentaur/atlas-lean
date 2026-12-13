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
import Mathlib.Tactic

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Serialized circuit gates.** A serialized gate is a pair $(k, r)$ of a natural number $k$, the
kind of the gate, and a list $r$ of natural numbers, its references.

These pairs are read through the shared (kind, references) encoding of gates of flat Boolean
circuits. -/
abbrev GLGate := ℕ × List ℕ

/-- **Gate values of a serialized circuit.** For a list $C = (g_0, \dots, g_{m-1})$ of serialized
gates and a list $a = (a_0, \dots, a_{n-1})$ of Booleans, the gate values of $C$ on $a$ are the
list of gate values of the flat Boolean circuit on $n$ inputs whose $j$-th gate is decoded from the
(kind, references) pair $g_j$, evaluated on the assignment that gives input $i$ the value $a_i$.

A pair $(0, [i])$ with $i \ge n$ decodes to the constant false, so an input index out of range
reads as false. -/
def glCircuitEval (C : List GLGate) (assign : List Bool) : List Bool :=
  circuitEval (C.map (acGateOfPair (n := assign.length)))
    (fun i => assign.getD i.val false)

/-- **Outputs of a serialized circuit.** For a list $C$ of serialized gates, a list $a$ of Booleans
and a natural number $k$, the outputs of $C$ on $a$ are the last $k$ entries of the gate values of
$C$ on $a$, or all of them when $C$ has fewer than $k$ gates. -/
def glCircuitOutputs (C : List GLGate) (assign : List Bool) (k : ℕ) : List Bool :=
  let vals := glCircuitEval C assign
  vals.drop (vals.length - k)

/-- **Inversion success probability of a circuit.** For a list $C$ of serialized gates and a map
$\pi$ from $n$-bit strings to $n$-bit strings, the inversion success probability of $C$ against
$\pi$ is the rational number $N / 2^n$, where $N$ is the number of $n$-bit strings $x$ such that
the outputs of $C$ on input $\pi(x)$, taken as its last $n$ gate values, are exactly $x$. -/
noncomputable def invertSucc {n : ℕ} (C : List GLGate)
    (π : (Fin n → Bool) → (Fin n → Bool)) : ℚ :=
  (Set.ncard {x | glCircuitOutputs C (List.ofFn (π x)) n = List.ofFn x} : ℚ) /
    (2 : ℚ) ^ n

/-- **Inner product modulo 2.** For $n$-bit strings $x$ and $r$, their inner product modulo 2 is
true if and only if the number of indices $i < n$ with $x_i$ and $r_i$ both true is odd, that is,
$\langle x, r \rangle = \sum_{i < n} x_i r_i \bmod 2$. -/
def xorDot {n : ℕ} (x r : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i => x i && r i)).card % 2 = 1)

/-- **Concatenation of two bitstrings.** For $n$-bit strings $y$ and $r$, their concatenation is the
$2n$-bit string whose bit $i$ is $y_i$ for $i < n$ and $r_{i - n}$ for $n \le i < 2n$. -/
def glPair {n : ℕ} (y r : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => if h : i.val < n then y ⟨i.val, h⟩
    else r ⟨i.val - n, by
      have hi := i.isLt
      omega⟩

/-- **Prediction success probability for the inner-product bit.** For a list $C$ of serialized
gates and a map $\pi$ from $n$-bit strings to $n$-bit strings, the prediction success probability
of $C$ against $\pi$ is the rational number $N / 2^{2n}$, where $N$ is the number of pairs
$(x, r)$ of $n$-bit strings such that $C$ has at least one gate and the value of its last gate on
the concatenation of $\pi(x)$ and $r$, a $2n$-bit input, equals the inner product of $x$ and $r$
modulo 2. -/
noncomputable def predictSucc {n : ℕ} (C : List GLGate)
    (π : (Fin n → Bool) → (Fin n → Bool)) : ℚ :=
  (Set.ncard {p : (Fin n → Bool) × (Fin n → Bool) |
    (glCircuitEval C (List.ofFn (glPair (π p.1) p.2))).getLast? =
      some (xorDot p.1 p.2)} : ℚ) / (2 : ℚ) ^ (2 * n)

/-! ### Part 1: Serialized circuit combinators -/

private theorem length_circuitEval {n : ℕ} (C : List (ACGate n)) (a : Fin n → Bool) :
    (circuitEval C a).length = C.length := by
  have h : ∀ (init : List Bool) (L : List (ACGate n)),
      (L.foldl (fun vs g => vs ++ [gateValue vs a g]) init).length = init.length + L.length := by
    intro init L
    induction L generalizing init with
    | nil => simp
    | cons g t ih =>
        simp only [List.foldl_cons, List.length_cons]
        rw [ih, List.length_append, List.length_singleton]
        omega
  simpa [circuitEval] using h [] C

private theorem length_glCircuitEval (C : List GLGate) (a : List Bool) :
    (glCircuitEval C a).length = C.length := by
  simp [glCircuitEval, length_circuitEval]

private theorem glCircuitEval_append (C1 C2 : List GLGate) (a : List Bool) :
    glCircuitEval (C1 ++ C2) a =
      C2.foldl (fun vs g =>
          vs ++ [serialGateEval vs (fun i : Fin a.length => a.getD i.val false) g])
        (glCircuitEval C1 a) := by
  simp only [glCircuitEval, circuitEval, List.map_append, List.foldl_append]
  have hstep : ∀ (init : List Bool) (L : List GLGate),
      (L.map (acGateOfPair (n := a.length))).foldl
          (fun vs g => vs ++ [gateValue vs (fun i : Fin a.length => a.getD i.val false) g]) init =
        L.foldl
          (fun vs g => vs ++ [serialGateEval vs (fun i : Fin a.length => a.getD i.val false) g])
          init := by
    intro init L
    induction L generalizing init with
    | nil => rfl
    | cons g t ih =>
        simp only [List.map_cons, List.foldl_cons]
        rw [← gateValue_ofPair]
        exact ih _
  exact hstep _ C2

private theorem glCircuitEval_snoc (C : List GLGate) (g : GLGate) (a : List Bool) :
    glCircuitEval (C ++ [g]) a =
      glCircuitEval C a ++
        [serialGateEval (glCircuitEval C a) (fun i : Fin a.length => a.getD i.val false) g] := by
  simp [glCircuitEval_append]

private def remapGate (off : ℕ) (inGate : ℕ → GLGate) : GLGate → GLGate
  | (0, [i]) => inGate i
  | (1, [b]) => (1, [b])
  | (2, [a]) => (2, [off + a])
  | (3, l) => (3, l.map (off + ·))
  | (4, l) => (4, l.map (off + ·))
  | _ => (1, [0])

private def embedCircuit (off : ℕ) (inGate : ℕ → GLGate) (D : List GLGate) : List GLGate :=
  D.map (remapGate off inGate)

private theorem length_embedCircuit (off : ℕ) (inGate : ℕ → GLGate) (D : List GLGate) :
    (embedCircuit off inGate D).length = D.length := by
  simp [embedCircuit]

private theorem glCircuitEval_embed (pref D : List GLGate) (a sub : List Bool)
    (inGate : ℕ → GLGate)
    (hin : ∀ i, ∀ vs : List Bool, pref.length ≤ vs.length →
      (∀ k < pref.length, vs.getD k false = (glCircuitEval pref a).getD k false) →
      serialGateEval vs (fun j : Fin a.length => a.getD j.val false) (inGate i) =
        if i < sub.length then sub.getD i false else false) :
    glCircuitEval (pref ++ embedCircuit pref.length inGate D) a =
      glCircuitEval pref a ++ glCircuitEval D sub := by
  induction D using List.reverseRecOn with
  | nil => simp [embedCircuit, glCircuitEval, circuitEval]
  | append_singleton D g ih =>
      have hlenP : (glCircuitEval pref a).length = pref.length := length_glCircuitEval pref a
      have hmap : pref ++ embedCircuit pref.length inGate (D ++ [g]) =
          (pref ++ embedCircuit pref.length inGate D) ++ [remapGate pref.length inGate g] := by
        simp [embedCircuit, List.map_append, List.append_assoc]
      rw [hmap, glCircuitEval_snoc, ih, glCircuitEval_snoc, List.append_assoc]
      congr 2
      have hget : ∀ k, (glCircuitEval pref a ++ glCircuitEval D sub).getD (pref.length + k) false =
          (glCircuitEval D sub).getD k false := by
        intro k
        by_cases hk : k < (glCircuitEval D sub).length
        · rw [List.getD_eq_getElem _ _ (by simp [hlenP]; omega),
            List.getD_eq_getElem _ _ hk, List.getElem_append_right (by omega)]
          simp [hlenP]
        · rw [List.getD_eq_default _ _ (by simp [hlenP]; omega),
            List.getD_eq_default _ _ (by omega)]
      have hpref_agree : ∀ k < pref.length,
          (glCircuitEval pref a ++ glCircuitEval D sub).getD k false =
            (glCircuitEval pref a).getD k false := by
        intro k hk
        rw [List.getD_eq_getElem _ _ (by simp [hlenP]; omega),
          List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
      rcases g with ⟨k, refs⟩
      match k, refs with
      | 0, [i] =>
          simp only [remapGate]
          rw [hin i _ (by simp [hlenP]) hpref_agree]
          simp only [serialGateEval]
          split_ifs with h <;> rfl
      | 1, [b] => simp [remapGate, serialGateEval]
      | 2, [idx] => simp only [remapGate, serialGateEval, hget]
      | 3, l => simp only [remapGate, serialGateEval, List.all_map, Function.comp_def, hget]
      | 4, l => simp only [remapGate, serialGateEval, List.any_map, Function.comp_def, hget]
      | 0, [] | 0, _ :: _ :: _ | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, _ :: _ :: _
      | _ + 5, _ => simp [remapGate, serialGateEval]

/-! ### Part 2: Exact polynomial-size majority circuit -/

private def majRowBase (off m t : ℕ) : ℕ :=
  off + (2 * t) * (m + 1)

private def majAndBase (off m t : ℕ) : ℕ :=
  off + (2 * t + 1) * (m + 1)

private def majInitRow (m : ℕ) : List GLGate :=
  List.ofFn (fun c : Fin (m + 1) => if c.val = 0 then (1, [1]) else (1, [0]))

private def majStepAnd (off m t w : ℕ) : List GLGate :=
  List.ofFn (fun c : Fin (m + 1) =>
    if c.val = 0 then (1, [1]) else (3, [w, majRowBase off m t + (c.val - 1)]))

private def majStepOr (off m t : ℕ) : List GLGate :=
  List.ofFn (fun c : Fin (m + 1) =>
    if c.val = 0 then (1, [1]) else (4, [majRowBase off m t + c.val, majAndBase off m t + c.val]))

private def majSteps (off m : ℕ) : ℕ → List ℕ → List GLGate
  | _, [] => []
  | t, w :: ws => majStepAnd off m t w ++ majStepOr off m t ++ majSteps off m (t + 1) ws

private def majGates (off : ℕ) (ws : List ℕ) : List GLGate :=
  majInitRow ws.length ++ majSteps off ws.length 0 ws

private def majOut (off m : ℕ) : ℕ :=
  majRowBase off m m + (m / 2 + 1)

private theorem length_majSteps (off m t : ℕ) (ws : List ℕ) :
    (majSteps off m t ws).length = 2 * ws.length * (m + 1) := by
  induction ws generalizing t with
  | nil => simp [majSteps]
  | cons w ws ih =>
      simp only [majSteps, List.length_append, majStepAnd, majStepOr, List.length_ofFn,
        ih, List.length_cons]
      ring

private theorem length_majGates (off : ℕ) (ws : List ℕ) :
    (majGates off ws).length = (2 * ws.length + 1) * (ws.length + 1) := by
  simp only [majGates, List.length_append, majInitRow, List.length_ofFn, length_majSteps]
  ring

private theorem glCircuitEval_append_ofFn_getD (pref : List GLGate) {k : ℕ}
    (f : Fin k → GLGate) (a : List Bool) (c : Fin k)
    (hstep : ∀ i : Fin k, ∀ vs : List Bool,
      vs.length = pref.length + i.val →
      (∀ j < pref.length, vs.getD j false = (glCircuitEval pref a).getD j false) →
      serialGateEval vs (fun j : Fin a.length => a.getD j.val false) (f i) =
        serialGateEval (glCircuitEval pref a)
          (fun j : Fin a.length => a.getD j.val false) (f i)) :
    (glCircuitEval (pref ++ List.ofFn f) a).getD (pref.length + c.val) false =
      serialGateEval (glCircuitEval pref a)
        (fun j : Fin a.length => a.getD j.val false) (f c) := by
  have hmain : ∀ (r : ℕ) (hr : r ≤ k),
      glCircuitEval (pref ++ (List.ofFn f).take r) a =
        glCircuitEval pref a ++
          List.ofFn (fun i : Fin r =>
            serialGateEval (glCircuitEval pref a)
              (fun j : Fin a.length => a.getD j.val false) (f ⟨i.val, by omega⟩)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
        have htake : (List.ofFn f).take (r + 1) =
            (List.ofFn f).take r ++ [f ⟨r, hr⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake, ← List.append_assoc, glCircuitEval_snoc, ih (by omega)]
        have hlen : (glCircuitEval pref a ++
            List.ofFn (fun i : Fin r =>
              serialGateEval (glCircuitEval pref a)
                (fun j : Fin a.length => a.getD j.val false) (f ⟨i.val, by omega⟩))).length =
            pref.length + r := by
          simp [length_glCircuitEval]
        have hagree : ∀ j < pref.length,
            (glCircuitEval pref a ++
              List.ofFn (fun i : Fin r =>
                serialGateEval (glCircuitEval pref a)
                  (fun j : Fin a.length => a.getD j.val false) (f ⟨i.val, by omega⟩))).getD j
              false = (glCircuitEval pref a).getD j false := by
          intro j hj
          have hlp : (glCircuitEval pref a).length = pref.length := length_glCircuitEval pref a
          rw [List.getD_eq_getElem _ _ (by simp [hlp]; omega),
            List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
        rw [hstep ⟨r, hr⟩ _ hlen hagree, List.append_assoc]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn,
            List.getElem_singleton]
          split_ifs with hlt
          · rfl
          · have heq : i = r := by
              simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
              omega
            subst heq
            rfl
  have hall := hmain k (le_refl k)
  rw [List.take_of_length_le (by simp)] at hall
  rw [hall]
  have hlp : (glCircuitEval pref a).length = pref.length := length_glCircuitEval pref a
  rw [List.getD_eq_getElem _ _ (by simp [hlp]),
    List.getElem_append_right (by omega)]
  simp [hlp]

private theorem glCircuitEval_append_prefix_getD (pref rest : List GLGate) (a : List Bool)
    {j : ℕ} (hj : j < pref.length) :
    (glCircuitEval (pref ++ rest) a).getD j false = (glCircuitEval pref a).getD j false := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton rest g ih =>
      rw [← List.append_assoc, glCircuitEval_snoc]
      have hlen : (glCircuitEval (pref ++ rest) a).length = pref.length + rest.length := by
        simp [length_glCircuitEval]
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
      exact ih

private theorem majGates_eval (pref : List GLGate) (ws : List ℕ) (a : List Bool)
    (hws : ∀ w ∈ ws, w < pref.length) (hm : 1 ≤ ws.length) :
    (glCircuitEval (pref ++ majGates pref.length ws) a).getD
        (majOut pref.length ws.length) false =
      decide (ws.length / 2 + 1 ≤
        (ws.map (fun w => (glCircuitEval pref a).getD w false)).count true) := by
  set off := pref.length
  set m := ws.length
  have hinit : ∀ c : Fin (m + 1),
      (glCircuitEval (pref ++ majInitRow m) a).getD (majRowBase off m 0 + c.val) false =
        decide (c.val ≤ 0) := by
    intro c
    have hbase : majRowBase off m 0 = pref.length := by simp [majRowBase, off]
    rw [hbase]
    have hstep : ∀ i : Fin (m + 1), ∀ vs : List Bool,
        vs.length = pref.length + i.val →
        (∀ j < pref.length, vs.getD j false = (glCircuitEval pref a).getD j false) →
        serialGateEval vs (fun j : Fin a.length => a.getD j.val false)
            (if i.val = 0 then (1, [1]) else (1, [0])) =
          serialGateEval (glCircuitEval pref a)
            (fun j : Fin a.length => a.getD j.val false)
            (if i.val = 0 then (1, [1]) else (1, [0])) := by
      intro i vs _ _
      split_ifs <;> rfl
    rw [majInitRow, glCircuitEval_append_ofFn_getD pref _ a c hstep]
    split_ifs with hc
    · simp [hc, serialGateEval]
    · have : ¬(c.val ≤ 0) := by omega
      simp [this, serialGateEval]
  have hloop : ∀ (t : ℕ) (rem : List ℕ) (cur : List GLGate),
      cur.length = majRowBase off m t + (m + 1) →
      (∀ j < pref.length,
        (glCircuitEval cur a).getD j false = (glCircuitEval pref a).getD j false) →
      (∀ w ∈ rem, w < pref.length) →
      (∀ c : Fin (m + 1),
        (glCircuitEval cur a).getD (majRowBase off m t + c.val) false =
          decide (c.val ≤
            ((ws.take t).map (fun w => (glCircuitEval pref a).getD w false)).count true)) →
      rem = ws.drop t →
      ∀ c : Fin (m + 1),
        (glCircuitEval (cur ++ majSteps off m t rem) a).getD
            (majRowBase off m (t + rem.length) + c.val) false =
          decide (c.val ≤
            ((ws.take (t + rem.length)).map
              (fun w => (glCircuitEval pref a).getD w false)).count true) := by
    intro t rem
    induction rem generalizing t with
    | nil =>
        intro cur _ _ _ hrow _ c
        simpa [majSteps] using hrow c
    | cons w rem ih =>
        intro cur hcurLen hpref hrem hrow hdrop c
        have hw : w < pref.length := hrem w (List.mem_cons_self ..)
        have ht_lt : t < ws.length := by
          by_contra hge
          have hnil : ws.drop t = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil] at hdrop
          exact List.cons_ne_nil _ _ hdrop
        have hwt : ws[t] = w := by
          have := congrArg List.head? hdrop
          simp [List.head?_drop, ht_lt] at this
          exact this.symm
        set cur1 := cur ++ majStepAnd off m t w
        set cur2 := cur1 ++ majStepOr off m t
        have hcurLen_and : cur.length = majAndBase off m t := by
          simp only [hcurLen, majRowBase, majAndBase]; ring
        have hcur1Len : cur1.length = majRowBase off m (t + 1) := by
          simp only [cur1, List.length_append, hcurLen_and, majStepAnd, List.length_ofFn,
            majAndBase, majRowBase]
          ring
        have hcur2Len : cur2.length = majRowBase off m (t + 1) + (m + 1) := by
          simp only [cur2, List.length_append, hcur1Len, majStepOr, List.length_ofFn]
        have hand : ∀ d : Fin (m + 1), d.val ≠ 0 →
            (glCircuitEval cur1 a).getD (majAndBase off m t + d.val) false =
              ((glCircuitEval pref a).getD w false &&
                decide (d.val - 1 ≤
                  ((ws.take t).map
                    (fun w => (glCircuitEval pref a).getD w false)).count true)) := by
          intro d hd
          rw [← hcurLen_and]
          have hstep : ∀ i : Fin (m + 1), ∀ vs : List Bool,
              vs.length = cur.length + i.val →
              (∀ j < cur.length, vs.getD j false = (glCircuitEval cur a).getD j false) →
              serialGateEval vs (fun j : Fin a.length => a.getD j.val false)
                  (if i.val = 0 then (1, [1]) else (3, [w, majRowBase off m t + (i.val - 1)])) =
                serialGateEval (glCircuitEval cur a)
                  (fun j : Fin a.length => a.getD j.val false)
                  (if i.val = 0 then (1, [1]) else (3, [w, majRowBase off m t + (i.val - 1)])) := by
            intro i vs _ hag
            split_ifs with hi
            · rfl
            · have h1 : w < cur.length := by
                have : pref.length ≤ majRowBase off m t := by simp [majRowBase, off]
                omega
              have h2 : majRowBase off m t + (i.val - 1) < cur.length := by omega
              simp only [serialGateEval, List.all_cons, List.all_nil, hag w h1, hag _ h2]
          dsimp only [cur1]
          rw [majStepAnd, glCircuitEval_append_ofFn_getD cur _ a d hstep]
          simp only [hd, ↓reduceIte, serialGateEval, List.all_cons, List.all_nil, Bool.and_true]
          rw [hpref w hw]
          have hd' : d.val - 1 < m + 1 := by omega
          have hrowd := hrow ⟨d.val - 1, hd'⟩
          simpa using congrArg ((glCircuitEval pref a).getD w false && ·) hrowd
        have hcur1_pref : ∀ j < cur.length,
            (glCircuitEval cur1 a).getD j false = (glCircuitEval cur a).getD j false :=
          fun j hj => glCircuitEval_append_prefix_getD cur _ a hj
        have hrow2 : ∀ d : Fin (m + 1),
            (glCircuitEval cur2 a).getD (majRowBase off m (t + 1) + d.val) false =
              decide (d.val ≤
                ((ws.take (t + 1)).map
                  (fun w => (glCircuitEval pref a).getD w false)).count true) := by
          intro d
          rw [← hcur1Len]
          have hstep : ∀ i : Fin (m + 1), ∀ vs : List Bool,
              vs.length = cur1.length + i.val →
              (∀ j < cur1.length, vs.getD j false = (glCircuitEval cur1 a).getD j false) →
              serialGateEval vs (fun j : Fin a.length => a.getD j.val false)
                  (if i.val = 0 then (1, [1])
                    else (4, [majRowBase off m t + i.val, majAndBase off m t + i.val])) =
                serialGateEval (glCircuitEval cur1 a)
                  (fun j : Fin a.length => a.getD j.val false)
                  (if i.val = 0 then (1, [1])
                    else (4, [majRowBase off m t + i.val, majAndBase off m t + i.val])) := by
            intro i vs _ hag
            split_ifs with hi
            · rfl
            · have hi_lt : i.val < m + 1 := i.isLt
              have h1 : majRowBase off m t + i.val < cur1.length := by
                simp only [hcur1Len, majRowBase]; nlinarith
              have h2 : majAndBase off m t + i.val < cur1.length := by
                simp only [hcur1Len, majRowBase, majAndBase]; nlinarith
              simp only [serialGateEval, List.any_cons, List.any_nil, hag _ h1, hag _ h2]
          dsimp only [cur2]
          rw [majStepOr, glCircuitEval_append_ofFn_getD cur1 _ a d hstep]
          have htake : ws.take (t + 1) = ws.take t ++ [w] := by
            rw [List.take_succ_eq_append_getElem ht_lt, hwt]
          rw [htake, List.map_append, List.count_append, List.map_singleton]
          set cnt := ((ws.take t).map (fun w => (glCircuitEval pref a).getD w false)).count true
          set b := (glCircuitEval pref a).getD w false
          split_ifs with hd
          · simp [hd, serialGateEval]
          · simp only [serialGateEval, List.any_cons, List.any_nil, Bool.or_false]
            have h1lt : majRowBase off m t + d.val < cur.length := by omega
            rw [hcur1_pref _ h1lt, hrow d, hand d hd]
            cases hb : b
            · simp
            · simp only [Bool.true_and, List.count_cons_self]
              apply Bool.eq_iff_iff.mpr; simp; omega
        have hcur2_pref : ∀ j < pref.length,
            (glCircuitEval cur2 a).getD j false = (glCircuitEval pref a).getD j false := by
          intro j hj
          have hj1 : j < cur.length := by
            have : pref.length ≤ majRowBase off m t := by simp [majRowBase, off]
            omega
          have hj2 : j < cur1.length := by
            simp only [hcur1Len, majRowBase, off]; omega
          rw [glCircuitEval_append_prefix_getD cur1 _ a hj2, hcur1_pref j hj1, hpref j hj]
        have hdrop' : rem = ws.drop (t + 1) := by
          rw [List.drop_eq_getElem_cons ht_lt] at hdrop
          exact (List.cons.inj hdrop).2
        have hrem' : ∀ u ∈ rem, u < pref.length :=
          fun u hu => hrem u (List.mem_cons_of_mem w hu)
        have hrec := ih (t + 1) cur2 hcur2Len hcur2_pref hrem' hrow2 hdrop' c
        have hassoc : cur ++ majSteps off m t (w :: rem) = cur2 ++ majSteps off m (t + 1) rem := by
          simp [majSteps, cur2, cur1, List.append_assoc]
        have hidx : t + (w :: rem).length = t + 1 + rem.length := by simp; omega
        rw [hassoc, hidx]
        exact hrec
  have hcur0Len : (pref ++ majInitRow m).length = majRowBase off m 0 + (m + 1) := by
    simp [majRowBase, majInitRow, off]
  have hcur0Pref : ∀ j < pref.length,
      (glCircuitEval (pref ++ majInitRow m) a).getD j false =
        (glCircuitEval pref a).getD j false :=
    fun j hj => glCircuitEval_append_prefix_getD pref _ a hj
  have hres := hloop 0 ws (pref ++ majInitRow m) hcur0Len hcur0Pref hws
    (by intro c; simpa using hinit c) (by simp) ⟨m / 2 + 1, by omega⟩
  have hmaj : pref ++ majGates off ws = (pref ++ majInitRow m) ++ majSteps off m 0 ws := by
    simp [majGates, List.append_assoc, m]
  simpa [hmaj, majOut, m, off] using hres

/-! ### Part 3: Inner-product algebra, pairwise independence, and Chebyshev averaging -/

private def xorVec {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

private def xorBasis {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

private def subXorBool {k : ℕ} (σ : Fin k → Bool) (S : Finset (Fin k)) : Bool :=
  decide ((S.filter (fun j => σ j = true)).card % 2 = 1)

private def subSum {k n : ℕ} (v : Fin k → (Fin n → Bool)) (S : Finset (Fin k)) : Fin n → Bool :=
  fun i => subXorBool (fun j => v j i) S

private theorem xorVec_comm {n : ℕ} (u v : Fin n → Bool) : xorVec u v = xorVec v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

private theorem xorVec_assoc {n : ℕ} (u v w : Fin n → Bool) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

private theorem xorVec_self {n : ℕ} (u : Fin n → Bool) :
    xorVec u u = fun _ => false := by
  funext i; exact Bool.xor_self (u i)

private theorem xorVec_false_right {n : ℕ} (u : Fin n → Bool) :
    xorVec u (fun _ => false) = u := by
  funext i; exact Bool.xor_false (u i)

private theorem xorVec_cancel_right {n : ℕ} (u c : Fin n → Bool) :
    xorVec (xorVec u c) c = u := by
  rw [xorVec_assoc, xorVec_self, xorVec_false_right]

private theorem xorDot_xorVec_right {n : ℕ} (x u v : Fin n → Bool) :
    xorDot x (xorVec u v) = xor (xorDot x u) (xorDot x v) := by
  unfold xorDot
  set A := Finset.univ.filter (fun i : Fin n => x i && u i)
  set B := Finset.univ.filter (fun i : Fin n => x i && v i)
  have hsymm : Finset.univ.filter (fun i : Fin n => x i && xorVec u v i) =
      symmDiff A B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, A, B]
    simp only [xorVec]
    cases x i <;> cases u i <;> cases v i <;> decide
  rw [hsymm]
  have hcard : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have h1 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint]
      exact Finset.disjoint_left.mpr fun a h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have h2 := Finset.card_sdiff_add_card_inter A B
    have h3 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h3
    omega
  have hmod : (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by omega
  rw [hmod]
  have hA : A.card % 2 = 0 ∨ A.card % 2 = 1 := by omega
  have hB : B.card % 2 = 0 ∨ B.card % 2 = 1 := by omega
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [Nat.add_mod, hA, hB]

private theorem xorDot_xorBasis {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    xorDot x (xorBasis i) = x i := by
  unfold xorDot
  cases hxi : x i
  · have hemp : Finset.univ.filter (fun j : Fin n => x j && xorBasis i j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        xorBasis, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨h1, rfl⟩
      simp [hxi] at h1
    rw [hemp]
    rfl
  · have hsing : Finset.univ.filter (fun j : Fin n => x j && xorBasis i j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        xorBasis, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hj => ⟨hj ▸ hxi, hj⟩⟩
    rw [hsing]
    rfl

private theorem subXorBool_empty {k : ℕ} (σ : Fin k → Bool) :
    subXorBool σ ∅ = false := by
  simp [subXorBool]

private theorem subXorBool_insert {k : ℕ} (σ : Fin k → Bool) {j : Fin k} {S : Finset (Fin k)}
    (hj : j ∉ S) :
    subXorBool σ (insert j S) = xor (σ j) (subXorBool σ S) := by
  simp only [subXorBool, Finset.filter_insert]
  cases hσ : σ j
  · simp
  · simp only [↓reduceIte, Bool.true_xor]
    rw [Finset.card_insert_of_notMem (by simp [hj])]
    have : ((S.filter (fun a => σ a = true)).card % 2 = 0) ∨
        ((S.filter (fun a => σ a = true)).card % 2 = 1) := by omega
    rcases this with h | h <;> simp [Nat.add_mod, h]

private theorem subSum_empty {k n : ℕ} (v : Fin k → (Fin n → Bool)) :
    subSum v ∅ = fun _ => false := by
  funext i; exact subXorBool_empty _

private theorem subSum_insert {k n : ℕ} (v : Fin k → (Fin n → Bool)) {j : Fin k}
    {S : Finset (Fin k)} (hj : j ∉ S) :
    subSum v (insert j S) = xorVec (v j) (subSum v S) := by
  funext i; exact subXorBool_insert (fun a => v a i) hj

private theorem xorDot_subSum {k n : ℕ} (x : Fin n → Bool) (v : Fin k → (Fin n → Bool))
    (S : Finset (Fin k)) :
    xorDot x (subSum v S) = subXorBool (fun j => xorDot x (v j)) S := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp [subSum_empty, subXorBool_empty, xorDot]
  | insert j S hj ih =>
      rw [subSum_insert v hj, xorDot_xorVec_right, ih, subXorBool_insert _ hj]

private theorem subSum_congr_on {k n : ℕ} {v w : Fin k → (Fin n → Bool)} {S : Finset (Fin k)}
    (h : ∀ j ∈ S, v j = w j) : subSum v S = subSum w S := by
  funext i
  simp only [subSum, subXorBool]
  have hfilt : S.filter (fun j => v j i = true) = S.filter (fun j => w j i = true) :=
    Finset.filter_congr (fun j hj => by rw [h j hj])
  rw [hfilt]

private theorem sum_xorVec_shift {n : ℕ} (c : Fin n → Bool) (f : (Fin n → Bool) → ℚ) :
    ∑ u : Fin n → Bool, f (xorVec u c) = ∑ r : Fin n → Bool, f r := by
  refine Fintype.sum_equiv
    { toFun := fun u => xorVec u c
      invFun := fun r => xorVec r c
      left_inv := fun u => xorVec_cancel_right u c
      right_inv := fun r => xorVec_cancel_right r c }
    _ _ (fun _ => rfl)

private theorem sum_subSum_uniform {k n : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty)
    (f : (Fin n → Bool) → ℚ) :
    ∑ v : Fin k → (Fin n → Bool), f (subSum v S) =
      (2 : ℚ) ^ ((k - 1) * n) * ∑ r : Fin n → Bool, f r := by
  classical
  obtain ⟨j₀, hj₀⟩ := hS
  let e := Equiv.piSplitAt j₀ (fun _ : Fin k => Fin n → Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  have hinner : ∀ rest : {j : Fin k // j ≠ j₀} → (Fin n → Bool),
      ∑ u : Fin n → Bool, f (subSum (e.symm (u, rest)) S) = ∑ r : Fin n → Bool, f r := by
    intro rest
    have hsplit : S = insert j₀ (S.erase j₀) := (Finset.insert_erase hj₀).symm
    let w0 : Fin k → (Fin n → Bool) := e.symm (fun _ => false, rest)
    have hsub : ∀ u : Fin n → Bool,
        subSum (e.symm (u, rest)) S = xorVec u (subSum w0 (S.erase j₀)) := by
      intro u
      conv_lhs => rw [hsplit]
      rw [subSum_insert _ (Finset.notMem_erase j₀ S)]
      have hj : e.symm (u, rest) j₀ = u := by simp [e]
      rw [hj]
      congr 1
      refine subSum_congr_on ?_
      intro j hje
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hje
      simp [e, w0, Equiv.piSplitAt_symm_apply, hne]
    simp_rw [hsub]
    exact sum_xorVec_shift _ f
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have hcard : Fintype.card ({j : Fin k // j ≠ j₀} → (Fin n → Bool)) = 2 ^ ((k - 1) * n) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ← pow_mul]
    ring_nf
  rw [hcard]
  push_cast
  rfl

private theorem sum_subSum_pair_indep {k n : ℕ} {S T : Finset (Fin k)}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ≠ T)
    (f : (Fin n → Bool) → (Fin n → Bool) → ℚ) :
    ∑ v : Fin k → (Fin n → Bool), f (subSum v S) (subSum v T) =
      (2 : ℚ) ^ ((k - 2) * n) * (∑ r₁ : Fin n → Bool, ∑ r₂ : Fin n → Bool, f r₁ r₂) := by
  classical
  have haux : ∀ {A B : Finset (Fin k)} {j₁ j₂ : Fin k},
      j₁ ∈ A → j₁ ∉ B → j₂ ∈ B →
      ∀ g : (Fin n → Bool) → (Fin n → Bool) → ℚ,
      ∑ v : Fin k → (Fin n → Bool), g (subSum v A) (subSum v B) =
        (2 : ℚ) ^ ((k - 2) * n) * (∑ r₁ : Fin n → Bool, ∑ r₂ : Fin n → Bool, g r₁ r₂) := by
    intro A B j₁ j₂ hj₁A hj₁B hj₂B g
    have hne12 : j₂ ≠ j₁ := fun h => hj₁B (h ▸ hj₂B)
    let e1 := Equiv.piSplitAt j₁ (fun _ : Fin k => Fin n → Bool)
    rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type_right]
    have hstep1 : ∀ rest : {j : Fin k // j ≠ j₁} → (Fin n → Bool),
        ∑ u : Fin n → Bool, g (subSum (e1.symm (u, rest)) A) (subSum (e1.symm (u, rest)) B) =
          ∑ r₁ : Fin n → Bool, g r₁ (subSum (e1.symm (fun _ => false, rest)) B) := by
      intro rest
      let w0 : Fin k → (Fin n → Bool) := e1.symm (fun _ => false, rest)
      have hB : ∀ u, subSum (e1.symm (u, rest)) B = subSum w0 B := by
        intro u
        refine subSum_congr_on ?_
        intro j hjB
        have hne : j ≠ j₁ := fun h => hj₁B (h ▸ hjB)
        simp [e1, w0, Equiv.piSplitAt_symm_apply, hne]
      have hA : ∀ u, subSum (e1.symm (u, rest)) A = xorVec u (subSum w0 (A.erase j₁)) := by
        intro u
        conv_lhs => rw [← Finset.insert_erase hj₁A]
        rw [subSum_insert _ (Finset.notMem_erase j₁ A)]
        have hj : e1.symm (u, rest) j₁ = u := by simp [e1]
        rw [hj]
        congr 1
        refine subSum_congr_on ?_
        intro j hjA
        have hne : j ≠ j₁ := Finset.ne_of_mem_erase hjA
        simp [e1, w0, Equiv.piSplitAt_symm_apply, hne]
      simp_rw [hB, hA]
      exact sum_xorVec_shift _ (fun r₁ => g r₁ (subSum w0 B))
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hstep2 : ∀ r₁ : Fin n → Bool,
        ∑ rest : {j : Fin k // j ≠ j₁} → (Fin n → Bool),
          g r₁ (subSum (e1.symm (fun _ => false, rest)) B) =
          (2 : ℚ) ^ ((k - 2) * n) * ∑ r₂ : Fin n → Bool, g r₁ r₂ := by
      intro r₁
      let j₂' : {j : Fin k // j ≠ j₁} := ⟨j₂, hne12⟩
      let e2 := Equiv.piSplitAt j₂' (fun _ : {j : Fin k // j ≠ j₁} => Fin n → Bool)
      rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type_right]
      have hinner2 : ∀ rest2 : {x : {j : Fin k // j ≠ j₁} // x ≠ j₂'} → (Fin n → Bool),
          ∑ u : Fin n → Bool,
            g r₁ (subSum (e1.symm (fun _ => false, e2.symm (u, rest2))) B) =
            ∑ r₂ : Fin n → Bool, g r₁ r₂ := by
        intro rest2
        let w00 : Fin k → (Fin n → Bool) :=
          e1.symm (fun _ => false, e2.symm (fun _ => false, rest2))
        have hB2 : ∀ u, subSum (e1.symm (fun _ => false, e2.symm (u, rest2))) B =
            xorVec u (subSum w00 (B.erase j₂)) := by
          intro u
          conv_lhs => rw [← Finset.insert_erase hj₂B]
          rw [subSum_insert _ (Finset.notMem_erase j₂ B)]
          have hj : e1.symm (fun _ => false, e2.symm (u, rest2)) j₂ = u := by
            simp [e1, e2, j₂', hne12, Equiv.piSplitAt_symm_apply]
          rw [hj]
          congr 1
          refine subSum_congr_on ?_
          intro j hjB
          have hne1 : j ≠ j₁ := fun h => hj₁B (h ▸ Finset.mem_of_mem_erase hjB)
          have hne2 : j ≠ j₂ := Finset.ne_of_mem_erase hjB
          have hne2' : (⟨j, hne1⟩ : {a : Fin k // a ≠ j₁}) ≠ j₂' := by
            intro h; exact hne2 (congrArg Subtype.val h)
          simp [e1, e2, w00, hne1, hne2', Equiv.piSplitAt_symm_apply]
        simp_rw [hB2]
        exact sum_xorVec_shift _ (fun r₂ => g r₁ r₂)
      simp_rw [hinner2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      have hcard : Fintype.card
          ({x : {j : Fin k // j ≠ j₁} // x ≠ j₂'} → (Fin n → Bool)) = 2 ^ ((k - 2) * n) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique, Fintype.card_unique, ← pow_mul]
        have hk2 : 2 ≤ k := by
          have := Finset.card_le_univ ({j₁, j₂} : Finset (Fin k))
          rw [Finset.card_pair hne12.symm, Fintype.card_fin] at this
          exact this
        congr 1
        rw [Nat.sub_sub, mul_comm]
      rw [hcard]
      push_cast
      rfl
    simp_rw [hstep2, ← Finset.mul_sum]
  by_cases h1 : (S \ T).Nonempty
  · obtain ⟨j₁, hj₁⟩ := h1
    obtain ⟨j₂, hj₂⟩ := hT
    exact haux (Finset.mem_sdiff.mp hj₁).1 (Finset.mem_sdiff.mp hj₁).2 hj₂ f
  · have hsub : S ⊆ T :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h1)
    have h2 : (T \ S).Nonempty := by
      by_contra hem
      have hsub2 : T ⊆ S :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hem)
      exact hST (Finset.Subset.antisymm hsub hsub2)
    obtain ⟨j₁, hj₁⟩ := h2
    obtain ⟨j₂, hj₂⟩ := hS
    have hres := haux (Finset.mem_sdiff.mp hj₁).1 (Finset.mem_sdiff.mp hj₁).2 hj₂
      (fun b a => f a b)
    rw [Finset.sum_comm] at hres
    exact hres

private noncomputable def neSubsets (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S : Finset (Fin k) => S.Nonempty)

private theorem card_neSubsets (k : ℕ) : (neSubsets k).card = 2 ^ k - 1 := by
  classical
  have h : neSubsets k = Finset.univ.erase (∅ : Finset (Fin k)) := by
    ext S
    simp [neSubsets, Finset.nonempty_iff_ne_empty]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

private noncomputable def glPredictBit {n : ℕ} (C' : List GLGate) (y r : Fin n → Bool) : Bool :=
  (glCircuitEval C' (List.ofFn (glPair y r))).getLast?.getD false

private noncomputable def glVote {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool)
    (y : Fin n → Bool) (i : Fin n) (S : Finset (Fin k)) : Bool :=
  xor (glPredictBit C' y (xorVec (subSum v S) (xorBasis i))) (subXorBool σ S)

private noncomputable def glCand {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool)
    (y : Fin n → Bool) : Fin n → Bool :=
  fun i => decide ((neSubsets k).card / 2 + 1 ≤
    ((neSubsets k).filter (fun S => glVote C' v σ y i S = true)).card)

private theorem glVote_true_sig {k n : ℕ} (C' : List GLGate)
    (π : (Fin n → Bool) → (Fin n → Bool))
    (v : Fin k → (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) (S : Finset (Fin k)) :
    (glVote C' v (fun j => xorDot x (v j)) (π x) i S = x i) ↔
      (glPredictBit C' (π x) (xorVec (subSum v S) (xorBasis i)) =
        xorDot x (xorVec (subSum v S) (xorBasis i))) := by
  simp only [glVote, xorDot_xorVec_right, xorDot_subSum, xorDot_xorBasis]
  cases glPredictBit C' (π x) (xorVec (subSum v S) (xorBasis i)) <;>
    cases subXorBool (fun j => xorDot x (v j)) S <;>
    cases x i <;> decide

private theorem chebyshev_bit_fail_bound {k n : ℕ} (hk : 1 ≤ k)
    (C' : List GLGate) (π : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) (i : Fin n) (ε : ℚ) (hε : 0 < ε)
    (hgood : (1 / 2 + ε / 2) * (2 : ℚ) ^ n ≤
      ((Finset.univ.filter (fun r : Fin n → Bool =>
        glPredictBit C' (π x) r = xorDot x r)).card : ℚ)) :
    let m : ℕ := (neSubsets k).card
    ((Finset.univ.filter (fun v : Fin k → (Fin n → Bool) =>
      glCand C' v (fun j => xorDot x (v j)) (π x) i ≠ x i)).card : ℚ) *
        ((m : ℚ) * ε / 2) ^ 2 ≤
      (m : ℚ) * (2 : ℚ) ^ (k * n) / 4 := by
  classical
  intro m
  set NE := neSubsets k
  set N2 : ℚ := (2 : ℚ) ^ n
  have hN2pos : (0 : ℚ) < N2 := by positivity
  let g : (Fin n → Bool) → ℚ := fun r =>
    if glPredictBit C' (π x) (xorVec r (xorBasis i)) =
        xorDot x (xorVec r (xorBasis i)) then 1 else 0
  have hsum_g : ∑ r : Fin n → Bool, g r =
      ((Finset.univ.filter (fun r : Fin n → Bool =>
        glPredictBit C' (π x) r = xorDot x r)).card : ℚ) := by
    have hshift := sum_xorVec_shift (xorBasis i)
      (fun r => if glPredictBit C' (π x) r = xorDot x r then (1 : ℚ) else 0)
    simpa [g, Finset.sum_boole] using hshift
  set px : ℚ := (∑ r : Fin n → Bool, g r) / N2
  have hpx_lo : 1 / 2 + ε / 2 ≤ px := by
    rw [le_div_iff₀ hN2pos, hsum_g]
    exact hgood
  have hpx_nonneg : 0 ≤ px := by
    rw [div_nonneg_iff]
    left
    refine ⟨?_, le_of_lt hN2pos⟩
    rw [hsum_g]; positivity
  have hpx_le_one : px ≤ 1 := by
    rw [div_le_one hN2pos, hsum_g]
    have hle : (Finset.univ.filter (fun r : Fin n → Bool =>
        glPredictBit C' (π x) r = xorDot x r)).card ≤ 2 ^ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ n := by simp
    dsimp only [N2]
    exact_mod_cast hle
  let h : (Fin n → Bool) → ℚ := fun r => g r - px
  have hsum_h : ∑ r : Fin n → Bool, h r = 0 := by
    have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have hN2ne : N2 ≠ 0 := ne_of_gt hN2pos
    simp only [px, N2]
    field_simp [hN2ne]
    push_cast
    ring
  have hsum_h2 : ∑ r : Fin n → Bool, (h r) ^ 2 ≤ N2 / 4 := by
    have hg2 : ∀ r, (g r) ^ 2 = g r := by
      intro r; simp only [g]; split_ifs <;> norm_num
    have hexp : ∑ r : Fin n → Bool, (h r) ^ 2 = N2 * (px * (1 - px)) := by
      have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
      have hsg : ∑ r : Fin n → Bool, g r = N2 * px := by
        have hN2ne : N2 ≠ 0 := ne_of_gt hN2pos
        simp only [px]; field_simp [hN2ne]
      calc ∑ r : Fin n → Bool, (g r - px) ^ 2
          = ∑ r : Fin n → Bool, ((g r) ^ 2 - 2 * px * g r + px ^ 2) := by
              congr 1; funext r; ring
        _ = (∑ r : Fin n → Bool, g r) - 2 * px * (∑ r : Fin n → Bool, g r) +
              (2 : ℚ) ^ n * px ^ 2 := by
              simp_rw [hg2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, hcard, nsmul_eq_mul]
              push_cast; rfl
        _ = N2 * (px * (1 - px)) := by rw [hsg]; simp only [N2]; ring
    rw [hexp]
    have hq : px * (1 - px) ≤ 1 / 4 := by nlinarith [sq_nonneg (px - 1 / 2)]
    nlinarith
  have hvar : ∑ v : Fin k → (Fin n → Bool), (∑ S ∈ NE, h (subSum v S)) ^ 2 ≤
      (m : ℚ) * (2 : ℚ) ^ (k * n) / 4 := by
    have hexpand : ∑ v : Fin k → (Fin n → Bool), (∑ S ∈ NE, h (subSum v S)) ^ 2 =
        ∑ S ∈ NE, ∑ T ∈ NE, ∑ v : Fin k → (Fin n → Bool), h (subSum v S) * h (subSum v T) := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      congr 1; funext S
      rw [Finset.sum_comm]
    rw [hexpand]
    have hdiag : ∀ S ∈ NE,
        ∑ T ∈ NE, ∑ v : Fin k → (Fin n → Bool), h (subSum v S) * h (subSum v T) ≤
          (2 : ℚ) ^ (k * n) / 4 := by
      intro S hS
      have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS).2
      have hterm : ∀ T ∈ NE,
          ∑ v : Fin k → (Fin n → Bool), h (subSum v S) * h (subSum v T) =
            if T = S then (2 : ℚ) ^ ((k - 1) * n) * ∑ r : Fin n → Bool, (h r) ^ 2 else 0 := by
        intro T hT
        by_cases hTS : T = S
        · subst hTS
          simp only [↓reduceIte, ← sq]
          exact sum_subSum_uniform hS_ne (fun r => (h r) ^ 2)
        · simp only [hTS, ↓reduceIte]
          have hT_ne : T.Nonempty := (Finset.mem_filter.mp hT).2
          rw [sum_subSum_pair_indep hS_ne hT_ne (Ne.symm hTS) (fun a b => h a * h b)]
          simp [← Finset.mul_sum, hsum_h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' NE S]
      simp only [hS, ↓reduceIte]
      have hpow : (2 : ℚ) ^ ((k - 1) * n) * N2 = (2 : ℚ) ^ (k * n) := by
        simp only [N2, ← pow_add]
        congr 1
        have : (k - 1) * n + n = k * n := by
          cases k with
          | zero => omega
          | succ k' => simp [Nat.add_mul]
        exact this
      calc (2 : ℚ) ^ ((k - 1) * n) * ∑ r : Fin n → Bool, (h r) ^ 2
          ≤ (2 : ℚ) ^ ((k - 1) * n) * (N2 / 4) := by
              gcongr
        _ = (2 : ℚ) ^ (k * n) / 4 := by rw [← mul_div_assoc, hpow]
    calc ∑ S ∈ NE, ∑ T ∈ NE, ∑ v : Fin k → (Fin n → Bool), h (subSum v S) * h (subSum v T)
        ≤ ∑ _S ∈ NE, ((2 : ℚ) ^ (k * n) / 4) := Finset.sum_le_sum hdiag
      _ = (m : ℚ) * (2 : ℚ) ^ (k * n) / 4 := by
          simp only [Finset.sum_const, nsmul_eq_mul, m, NE]
          ring
  set Bad := Finset.univ.filter (fun v : Fin k → (Fin n → Bool) =>
    glCand C' v (fun j => xorDot x (v j)) (π x) i ≠ x i)
  have hbad_lb : ∀ v ∈ Bad,
      ((m : ℚ) * ε / 2) ^ 2 ≤ (∑ S ∈ NE, h (subSum v S)) ^ 2 := by
    intro v hv
    have hfail : glCand C' v (fun j => xorDot x (v j)) (π x) i ≠ x i :=
      (Finset.mem_filter.mp hv).2
    have hgood_cnt : (NE.filter (fun S =>
        glPredictBit C' (π x) (xorVec (subSum v S) (xorBasis i)) =
          xorDot x (xorVec (subSum v S) (xorBasis i)))).card ≤ m / 2 := by
      have hfeq : NE.filter (fun S =>
          glPredictBit C' (π x) (xorVec (subSum v S) (xorBasis i)) =
            xorDot x (xorVec (subSum v S) (xorBasis i))) =
          NE.filter (fun S => glVote C' v (fun j => xorDot x (v j)) (π x) i S = x i) := by
        refine Finset.filter_congr ?_
        intro S _
        exact (glVote_true_sig C' π v x i S).symm
      rw [hfeq]
      cases hxi : x i
      · simp only [glCand, hxi, ne_eq, decide_eq_false_iff_not, not_not] at hfail
        have hcomp : (NE.filter (fun S =>
              glVote C' v (fun j => xorDot x (v j)) (π x) i S = false)).card +
            (NE.filter (fun S =>
              glVote C' v (fun j => xorDot x (v j)) (π x) i S = true)).card = m := by
          have hdisj : Disjoint
              (NE.filter (fun S => glVote C' v (fun j => xorDot x (v j)) (π x) i S = false))
              (NE.filter (fun S => glVote C' v (fun j => xorDot x (v j)) (π x) i S = true)) := by
            rw [Finset.disjoint_left]
            intro S h1 h2
            simp only [Finset.mem_filter] at h1 h2
            rw [h1.2] at h2
            exact Bool.false_ne_true h2.2
          have hunion :
              (NE.filter (fun S => glVote C' v (fun j => xorDot x (v j)) (π x) i S = false)) ∪
              (NE.filter (fun S =>
                glVote C' v (fun j => xorDot x (v j)) (π x) i S = true)) = NE := by
            ext S
            simp only [Finset.mem_union, Finset.mem_filter]
            cases glVote C' v (fun j => xorDot x (v j)) (π x) i S <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        dsimp only [m, NE] at hcomp ⊢
        omega
      · simp only [glCand, hxi, ne_eq, decide_eq_true_eq, not_le] at hfail
        dsimp only [m, NE]
        omega
    have hsum_g_le : ∑ S ∈ NE, g (subSum v S) ≤ (m : ℚ) / 2 := by
      have hboole : ∑ S ∈ NE, g (subSum v S) =
          ((NE.filter (fun S =>
            glPredictBit C' (π x) (xorVec (subSum v S) (xorBasis i)) =
              xorDot x (xorVec (subSum v S) (xorBasis i)))).card : ℚ) := by
        simp [g, Finset.sum_boole]
      rw [hboole]
      have hdiv : ((m / 2 : ℕ) : ℚ) ≤ (m : ℚ) / 2 := by
        have h2 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
        have h2q : (2 : ℚ) * ((m / 2 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2
        linarith
      exact le_trans (by exact_mod_cast hgood_cnt) hdiv
    have hdiff : (m : ℚ) * ε / 2 ≤ -(∑ S ∈ NE, h (subSum v S)) := by
      have hsh : ∑ S ∈ NE, h (subSum v S) = (∑ S ∈ NE, g (subSum v S)) - (m : ℚ) * px := by
        simp only [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, m, NE]
      rw [hsh]
      have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
      nlinarith
    have hnn : 0 ≤ (m : ℚ) * ε / 2 := by positivity
    nlinarith
  calc (Bad.card : ℚ) * ((m : ℚ) * ε / 2) ^ 2
      = ∑ _v ∈ Bad, ((m : ℚ) * ε / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ Bad, (∑ S ∈ NE, h (subSum v S)) ^ 2 := Finset.sum_le_sum hbad_lb
    _ ≤ ∑ v : Fin k → (Fin n → Bool), (∑ S ∈ NE, h (subSum v S)) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg (fun v => sq_nonneg _)
    _ ≤ (m : ℚ) * (2 : ℚ) ^ (k * n) / 4 := hvar

private theorem exists_good_params {k n : ℕ} (hk : 1 ≤ k) (_hn : 1 ≤ n)
    (C' : List GLGate) (π : (Fin n → Bool) → (Fin n → Bool))
    (ε : ℚ) (hε : 0 < ε)
    (hpred : 1 / 2 + ε ≤ predictSucc C' π)
    (hm_ge : 2 * (n : ℚ) ≤ ((neSubsets k).card : ℚ) * ε ^ 2) :
    ∃ (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool),
      ε / (2 * (2 : ℚ) ^ k) ≤
        ((Finset.univ.filter (fun x : Fin n → Bool =>
          glCand C' v σ (π x) = x)).card : ℚ) / (2 : ℚ) ^ n := by
  classical
  have hCne : C' ≠ [] := by
    intro hnil
    subst hnil
    have h0 : predictSucc [] π = 0 := by
      simp [predictSucc, glCircuitEval, circuitEval]
    linarith
  have hlast_eq : ∀ x r,
      ((glCircuitEval C' (List.ofFn (glPair (π x) r))).getLast? = some (xorDot x r)) ↔
        (glPredictBit C' (π x) r = xorDot x r) := by
    intro x r
    have hne : glCircuitEval C' (List.ofFn (glPair (π x) r)) ≠ [] := by
      intro he
      have hlen := length_glCircuitEval C' (List.ofFn (glPair (π x) r))
      rw [he, List.length_nil] at hlen
      exact hCne (List.eq_nil_of_length_eq_zero hlen.symm)
    obtain ⟨b, hb⟩ : ∃ b, (glCircuitEval C' (List.ofFn (glPair (π x) r))).getLast? = some b :=
      Option.ne_none_iff_exists'.mp (by simpa [List.getLast?_eq_none_iff] using hne)
    simp [glPredictBit, hb]
  -- Step 1: Good x set G has |G| / 2^n ≥ ε
  let pCnt (x : Fin n → Bool) : ℕ :=
    (Finset.univ.filter (fun r : Fin n → Bool => glPredictBit C' (π x) r = xorDot x r)).card
  let G : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool =>
      (1 / 2 + ε / 2) * (2 : ℚ) ^ n ≤ (pCnt x : ℚ))
  have hsum_pCnt : (∑ x : Fin n → Bool, (pCnt x : ℚ)) =
      predictSucc C' π * (2 : ℚ) ^ (2 * n) := by
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ (2 * n) := by positivity
    simp only [predictSucc]
    rw [div_mul_cancel₀ _ (ne_of_gt hpos2)]
    rw [Set.ncard_eq_toFinset_card']
    have htoFin : ({p : (Fin n → Bool) × (Fin n → Bool) |
        (glCircuitEval C' (List.ofFn (glPair (π p.1) p.2))).getLast? =
          some (xorDot p.1 p.2)}).toFinset =
        Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) =>
          glPredictBit C' (π p.1) p.2 = xorDot p.1 p.2) := by
      ext p; simp [hlast_eq]
    rw [htoFin, ← Finset.sum_boole]
    have hpair : ∑ p : (Fin n → Bool) × (Fin n → Bool),
        (if glPredictBit C' (π p.1) p.2 = xorDot p.1 p.2 then (1 : ℚ) else 0) =
        ∑ x : Fin n → Bool, ∑ r : Fin n → Bool,
          (if glPredictBit C' (π x) r = xorDot x r then (1 : ℚ) else 0) :=
      Fintype.sum_prod_type _
    rw [hpair]
    congr 1; funext x
    simp [pCnt, Finset.sum_boole]
  have hG_lb : ε * (2 : ℚ) ^ n ≤ (G.card : ℚ) := by
    have hle_x : ∀ x : Fin n → Bool,
        (pCnt x : ℚ) ≤
          if x ∈ G then (2 : ℚ) ^ n else (1 / 2 + ε / 2) * (2 : ℚ) ^ n := by
      intro x
      by_cases hx : x ∈ G
      · simp only [hx, ↓reduceIte]
        have hle : pCnt x ≤ 2 ^ n := by
          calc pCnt x ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
            _ = 2 ^ n := by simp
        exact_mod_cast hle
      · simp only [hx, ↓reduceIte]
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
        exact le_of_lt hx
    have hsum_le : ∑ x : Fin n → Bool, (pCnt x : ℚ) ≤
        (G.card : ℚ) * (2 : ℚ) ^ n +
          ((2 : ℚ) ^ n - (G.card : ℚ)) * ((1 / 2 + ε / 2) * (2 : ℚ) ^ n) := by
      calc ∑ x : Fin n → Bool, (pCnt x : ℚ)
          ≤ ∑ x : Fin n → Bool,
              (if x ∈ G then (2 : ℚ) ^ n else (1 / 2 + ε / 2) * (2 : ℚ) ^ n) :=
              Finset.sum_le_sum (fun x _ => hle_x x)
        _ = (G.card : ℚ) * (2 : ℚ) ^ n +
              ((Finset.univ \ G).card : ℚ) * ((1 / 2 + ε / 2) * (2 : ℚ) ^ n) := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
              have h1 : Finset.univ.filter (fun x => x ∈ G) = G := by ext x; simp
              have h2 : Finset.univ.filter (fun x => x ∉ G) = Finset.univ \ G := by ext x; simp
              rw [h1, h2]
        _ = (G.card : ℚ) * (2 : ℚ) ^ n +
              ((2 : ℚ) ^ n - (G.card : ℚ)) * ((1 / 2 + ε / 2) * (2 : ℚ) ^ n) := by
              have hsub : (Finset.univ \ G).card + G.card = 2 ^ n := by
                have h1 := Finset.card_sdiff_add_card_inter
                  (Finset.univ : Finset (Fin n → Bool)) G
                rw [Finset.univ_inter] at h1
                simpa using h1
              have hsubq : ((Finset.univ \ G).card : ℚ) = (2 : ℚ) ^ n - (G.card : ℚ) := by
                have : ((Finset.univ \ G).card : ℚ) + (G.card : ℚ) = (2 : ℚ) ^ n := by
                  exact_mod_cast hsub
                linarith
              rw [hsubq]
    have hpow2 : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ n * (2 : ℚ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hlow : (1 / 2 + ε) * ((2 : ℚ) ^ n * (2 : ℚ) ^ n) ≤ ∑ x : Fin n → Bool, (pCnt x : ℚ) := by
      rw [hsum_pCnt, hpow2]
      have hnn : (0 : ℚ) ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ n := by positivity
      nlinarith
    have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hG_nn : (0 : ℚ) ≤ (G.card : ℚ) := by positivity
    nlinarith
  -- Step 2: For every x ∈ G, at least (1/2) * 2^(k*n) choices of v invert x under true σ(x)
  set m := (neSubsets k).card
  have hm_pos : (0 : ℚ) < (m : ℚ) := by
    have : 1 ≤ m := by
      simp only [m, card_neSubsets]
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    exact_mod_cast this
  have hx_good : ∀ x ∈ G,
      (2 : ℚ) ^ (k * n) / 2 ≤
        ((Finset.univ.filter (fun v : Fin k → (Fin n → Bool) =>
          glCand C' v (fun j => xorDot x (v j)) (π x) = x)).card : ℚ) := by
    intro x hx
    have hxg : (1 / 2 + ε / 2) * (2 : ℚ) ^ n ≤ (pCnt x : ℚ) := (Finset.mem_filter.mp hx).2
    let BadAll : Finset (Fin k → (Fin n → Bool)) :=
      Finset.univ.filter (fun v => glCand C' v (fun j => xorDot x (v j)) (π x) ≠ x)
    let BadI (i : Fin n) : Finset (Fin k → (Fin n → Bool)) :=
      Finset.univ.filter (fun v => glCand C' v (fun j => xorDot x (v j)) (π x) i ≠ x i)
    have hsub : BadAll ⊆ Finset.univ.biUnion BadI := by
      intro v hv
      simp only [BadAll, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hex : ∃ i : Fin n, glCand C' v (fun j => xorDot x (v j)) (π x) i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩⟩
    have hunion : (BadAll.card : ℚ) ≤ ∑ i : Fin n, ((BadI i).card : ℚ) := by
      have h1 : BadAll.card ≤ (Finset.univ.biUnion BadI).card := Finset.card_le_card hsub
      have h2 : (Finset.univ.biUnion BadI).card ≤ ∑ i : Fin n, (BadI i).card :=
        Finset.card_biUnion_le
      exact_mod_cast le_trans h1 h2
    have hbi : ∀ i : Fin n, ((BadI i).card : ℚ) ≤ (2 : ℚ) ^ (k * n) / ((m : ℚ) * ε ^ 2) := by
      intro i
      have hcheb : ((BadI i).card : ℚ) * ((m : ℚ) * ε / 2) ^ 2 ≤
          (m : ℚ) * (2 : ℚ) ^ (k * n) / 4 :=
        chebyshev_bit_fail_bound hk C' π x i ε hε hxg
      have hden_pos : (0 : ℚ) < (m : ℚ) * ε ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      have hfac : ((m : ℚ) * ε / 2) ^ 2 = (m : ℚ) * ((m : ℚ) * ε ^ 2) / 4 := by ring
      rw [hfac] at hcheb
      nlinarith
    have hbad_le : (BadAll.card : ℚ) ≤ (2 : ℚ) ^ (k * n) / 2 := by
      have hsum : ∑ i : Fin n, ((BadI i).card : ℚ) ≤
          (n : ℚ) * ((2 : ℚ) ^ (k * n) / ((m : ℚ) * ε ^ 2)) := by
        calc ∑ i : Fin n, ((BadI i).card : ℚ)
            ≤ ∑ _i : Fin n, ((2 : ℚ) ^ (k * n) / ((m : ℚ) * ε ^ 2)) :=
              Finset.sum_le_sum (fun i _ => hbi i)
          _ = (n : ℚ) * ((2 : ℚ) ^ (k * n) / ((m : ℚ) * ε ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hden_pos : (0 : ℚ) < (m : ℚ) * ε ^ 2 := by positivity
      have hfrac : (n : ℚ) / ((m : ℚ) * ε ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        linarith
      calc (BadAll.card : ℚ)
          ≤ (n : ℚ) * ((2 : ℚ) ^ (k * n) / ((m : ℚ) * ε ^ 2)) := le_trans hunion hsum
        _ = ((n : ℚ) / ((m : ℚ) * ε ^ 2)) * (2 : ℚ) ^ (k * n) := by ring
        _ ≤ (1 / 2) * (2 : ℚ) ^ (k * n) := by gcongr
        _ = (2 : ℚ) ^ (k * n) / 2 := by ring
    have hcomp : BadAll.card + (Finset.univ.filter (fun v : Fin k → (Fin n → Bool) =>
        glCand C' v (fun j => xorDot x (v j)) (π x) = x)).card = 2 ^ (k * n) := by
      set GoodV := Finset.univ.filter (fun v : Fin k → (Fin n → Bool) =>
        glCand C' v (fun j => xorDot x (v j)) (π x) = x)
      have hdisj : Disjoint BadAll GoodV := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [BadAll, GoodV, Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      have hunionV : BadAll ∪ GoodV = Finset.univ := by
        ext v
        simp only [BadAll, GoodV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact ne_or_eq _ _
      rw [← Finset.card_union_of_disjoint hdisj, hunionV, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm]
    have hcompq : (BadAll.card : ℚ) + ((Finset.univ.filter (fun v : Fin k → (Fin n → Bool) =>
        glCand C' v (fun j => xorDot x (v j)) (π x) = x)).card : ℚ) = (2 : ℚ) ^ (k * n) := by
      exact_mod_cast hcomp
    linarith
  -- Step 3: Average over all (v, σ) pairs
  let hit (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool) : ℚ :=
    ((Finset.univ.filter (fun x : Fin n → Bool => glCand C' v σ (π x) = x)).card : ℚ)
  have hsum_all : (G.card : ℚ) * ((2 : ℚ) ^ (k * n) / 2) ≤
      ∑ p : (Fin k → (Fin n → Bool)) × (Fin k → Bool), hit p.1 p.2 := by
    calc (G.card : ℚ) * ((2 : ℚ) ^ (k * n) / 2)
        = ∑ _x ∈ G, ((2 : ℚ) ^ (k * n) / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ G, ((Finset.univ.filter (fun v : Fin k → (Fin n → Bool) =>
            glCand C' v (fun j => xorDot x (v j)) (π x) = x)).card : ℚ) :=
            Finset.sum_le_sum hx_good
      _ = ∑ x ∈ G, ∑ v : Fin k → (Fin n → Bool),
            (if glCand C' v (fun j => xorDot x (v j)) (π x) = x then (1 : ℚ) else 0) := by
            congr 1; funext x; simp [Finset.sum_boole]
      _ ≤ ∑ x ∈ G, ∑ v : Fin k → (Fin n → Bool), ∑ σ : Fin k → Bool,
            (if glCand C' v σ (π x) = x then (1 : ℚ) else 0) := by
            refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun v _ => ?_))
            exact Finset.single_le_sum
              (f := fun σ => if glCand C' v σ (π x) = x then (1 : ℚ) else 0)
              (fun σ _ => by split_ifs <;> norm_num) (Finset.mem_univ (fun j => xorDot x (v j)))
      _ ≤ ∑ x : Fin n → Bool, ∑ v : Fin k → (Fin n → Bool), ∑ σ : Fin k → Bool,
            (if glCand C' v σ (π x) = x then (1 : ℚ) else 0) := by
            refine Finset.sum_le_univ_sum_of_nonneg (fun x =>
              Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun σ _ => by
                split_ifs <;> norm_num)))
      _ = ∑ p : (Fin k → (Fin n → Bool)) × (Fin k → Bool), hit p.1 p.2 := by
            rw [Fintype.sum_prod_type]
            trans (∑ v : Fin k → (Fin n → Bool), ∑ σ : Fin k → Bool, ∑ x : Fin n → Bool,
                (if glCand C' v σ (π x) = x then (1 : ℚ) else 0))
            · rw [Finset.sum_comm]
              congr 1; funext v
              rw [Finset.sum_comm]
            · congr 1; funext v; congr 1; funext σ
              simp [hit, Finset.sum_boole]
  have hex_max : ∃ p : (Fin k → (Fin n → Bool)) × (Fin k → Bool),
      (G.card : ℚ) * ((2 : ℚ) ^ (k * n) / 2) ≤
        ((2 : ℚ) ^ (k * n) * (2 : ℚ) ^ k) * hit p.1 p.2 := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ p : (Fin k → (Fin n → Bool)) × (Fin k → Bool),
        ((2 : ℚ) ^ (k * n) * (2 : ℚ) ^ k) * hit p.1 p.2 <
        ∑ _p : (Fin k → (Fin n → Bool)) × (Fin k → Bool),
          (G.card : ℚ) * ((2 : ℚ) ^ (k * n) / 2) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hnone p)
    have hcard : (Finset.univ : Finset ((Fin k → (Fin n → Bool)) × (Fin k → Bool))).card =
        2 ^ (k * n) * 2 ^ k := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm n k]
    rw [← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul] at hlt
    push_cast at hlt
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (k * n) * (2 : ℚ) ^ k := by positivity
    nlinarith
  obtain ⟨⟨v, σ⟩, hvs⟩ := hex_max
  refine ⟨v, σ, ?_⟩
  have hpos_kn : (0 : ℚ) < (2 : ℚ) ^ (k * n) := by positivity
  have hpos_k : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hpos_n : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos_n]
  have h1 : (G.card : ℚ) ≤ 2 * (2 : ℚ) ^ k * hit v σ := by nlinarith
  have h2 : ε * (2 : ℚ) ^ n ≤ 2 * (2 : ℚ) ^ k * hit v σ := le_trans hG_lb h1
  linarith

/-! ### Part 4: Non-uniform Goldreich–Levin inverter circuit -/

private def glInputGate {n : ℕ} (r : Fin n → Bool) (idx : ℕ) : GLGate :=
  if idx < n then (0, [idx])
  else if h : idx - n < n then (1, [if r ⟨idx - n, h⟩ then 1 else 0])
  else (1, [0])

private theorem glCircuitEval_embed_predict {n : ℕ} (pref C' : List GLGate)
    (y r : Fin n → Bool) :
    glCircuitEval (pref ++ embedCircuit pref.length (glInputGate r) C') (List.ofFn y) =
      glCircuitEval pref (List.ofFn y) ++ glCircuitEval C' (List.ofFn (glPair y r)) := by
  refine glCircuitEval_embed pref C' (List.ofFn y) (List.ofFn (glPair y r)) (glInputGate r) ?_
  intro idx vs _ _
  simp only [glInputGate, List.length_ofFn]
  by_cases h1 : idx < n
  · have hlt : idx < 2 * n := by omega
    simp only [h1, hlt, ↓reduceIte, serialGateEval, List.length_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [h1]), List.getD_eq_getElem _ _ (by simp [hlt]),
      List.getElem_ofFn, List.getElem_ofFn]
    simp [glPair, h1]
  · by_cases h2 : idx - n < n
    · have hlt : idx < 2 * n := by omega
      simp only [h1, h2, hlt, ↓reduceIte]
      have hget : (List.ofFn (glPair y r)).getD idx false = r ⟨idx - n, h2⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
        simp [glPair, h1]
      rw [hget]
      cases hb : r ⟨idx - n, h2⟩ <;> simp [hb, serialGateEval]
    · have hge : ¬(idx < 2 * n) := by omega
      simp [h1, h2, hge, serialGateEval]

private noncomputable def neSubsetsList (k : ℕ) : List (Finset (Fin k)) :=
  (neSubsets k).toList

private theorem length_neSubsetsList (k : ℕ) :
    (neSubsetsList k).length = (neSubsets k).card := by
  simp [neSubsetsList]

private noncomputable def glBitVotesGates {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool) (i : Fin n)
    (off : ℕ) : List (Finset (Fin k)) → List GLGate × List ℕ
  | [] => ([], [])
  | S :: rest =>
      let r := xorVec (subSum v S) (xorBasis i)
      let emb := embedCircuit off (glInputGate r) C'
      let outIdx := off + C'.length - 1
      let flipGate : GLGate :=
        if C'.length = 0 then (1, [if subXorBool σ S then 1 else 0])
        else if subXorBool σ S then (2, [outIdx]) else (4, [outIdx])
      let wIdx := off + C'.length
      let sub := glBitVotesGates C' v σ i (off + C'.length + 1) rest
      (emb ++ [flipGate] ++ sub.1, wIdx :: sub.2)

private theorem glBitVotesGates_length {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool) (i : Fin n)
    (off : ℕ) (Ss : List (Finset (Fin k))) :
    (glBitVotesGates C' v σ i off Ss).1.length = Ss.length * (C'.length + 1) ∧
    (glBitVotesGates C' v σ i off Ss).2.length = Ss.length := by
  induction Ss generalizing off with
  | nil => simp [glBitVotesGates]
  | cons S rest ih =>
      obtain ⟨h1, h2⟩ := ih (off + C'.length + 1)
      simp only [glBitVotesGates, List.length_append, length_embedCircuit,
        List.length_cons, List.length_nil, h1, h2]
      exact ⟨by ring, trivial⟩

private theorem glBitVotesGates_eval {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool) (i : Fin n)
    (pref : List GLGate) (Ss : List (Finset (Fin k))) (y : Fin n → Bool) :
    (∀ w ∈ (glBitVotesGates C' v σ i pref.length Ss).2,
      w < (pref ++ (glBitVotesGates C' v σ i pref.length Ss).1).length) ∧
    (glBitVotesGates C' v σ i pref.length Ss).2.map
        (fun w => (glCircuitEval (pref ++ (glBitVotesGates C' v σ i pref.length Ss).1)
          (List.ofFn y)).getD w false) =
      Ss.map (fun S => glVote C' v σ y i S) := by
  induction Ss generalizing pref with
  | nil => simp [glBitVotesGates]
  | cons S rest ih =>
      set r := xorVec (subSum v S) (xorBasis i)
      set emb := embedCircuit pref.length (glInputGate r) C'
      set outIdx := pref.length + C'.length - 1
      set flipGate : GLGate :=
        if C'.length = 0 then (1, [if subXorBool σ S then 1 else 0])
        else if subXorBool σ S then (2, [outIdx]) else (4, [outIdx])
      set pref1 := pref ++ emb ++ [flipGate]
      have hlen1 : pref1.length = pref.length + C'.length + 1 := by
        simp only [pref1, emb, List.length_append, length_embedCircuit, List.length_singleton]
      have hrec := ih pref1
      rw [hlen1] at hrec
      have heq_circ : pref ++ (glBitVotesGates C' v σ i pref.length (S :: rest)).1 =
          pref1 ++ (glBitVotesGates C' v σ i (pref.length + C'.length + 1) rest).1 := by
        simp [glBitVotesGates, pref1, emb, r, outIdx, flipGate, List.append_assoc]
      have heq_w : (glBitVotesGates C' v σ i pref.length (S :: rest)).2 =
          (pref.length + C'.length) ::
            (glBitVotesGates C' v σ i (pref.length + C'.length + 1) rest).2 := rfl
      have hw0_val : (glCircuitEval pref1 (List.ofFn y)).getD (pref.length + C'.length) false =
          glVote C' v σ y i S := by
        have hp1 : pref1 = (pref ++ emb) ++ [flipGate] := rfl
        rw [hp1, glCircuitEval_snoc, glCircuitEval_embed_predict]
        have hlenPE : (glCircuitEval pref (List.ofFn y) ++
            glCircuitEval C' (List.ofFn (glPair y r))).length = pref.length + C'.length := by
          simp [length_glCircuitEval]
        have hlt_pe : ∀ b : Bool, pref.length + C'.length <
            ((glCircuitEval pref (List.ofFn y) ++ glCircuitEval C' (List.ofFn (glPair y r))) ++
              [b]).length := by
          intro b; rw [List.length_append, hlenPE, List.length_singleton]; omega
        rw [List.getD_eq_getElem _ _ (hlt_pe _), List.getElem_append_right (by omega)]
        simp only [hlenPE, Nat.sub_self, List.getElem_singleton]
        by_cases hC0 : C'.length = 0
        · have hCnil : C' = [] := List.eq_nil_of_length_eq_zero hC0
          subst hCnil
          simp only [flipGate, List.length_nil, ↓reduceIte, glVote, glPredictBit, glCircuitEval,
            circuitEval, List.map_nil, List.foldl_nil, List.getLast?_nil, Option.getD_none,
            Bool.false_xor]
          cases subXorBool σ S <;> simp [serialGateEval]
        · have hget_last : (glCircuitEval pref (List.ofFn y) ++
              glCircuitEval C' (List.ofFn (glPair y r))).getD outIdx false =
              glPredictBit C' y r := by
            have hlenP : (glCircuitEval pref (List.ofFn y)).length = pref.length :=
              length_glCircuitEval _ _
            have hlenC : (glCircuitEval C' (List.ofFn (glPair y r))).length = C'.length :=
              length_glCircuitEval _ _
            rw [List.getD_eq_getElem _ _ (by simp [hlenP, hlenC, outIdx]; omega),
              List.getElem_append_right (by simp [hlenP, outIdx]; omega)]
            have hidx : outIdx - (glCircuitEval pref (List.ofFn y)).length =
                (glCircuitEval C' (List.ofFn (glPair y r))).length - 1 := by
              simp [outIdx, hlenP, hlenC]; omega
            have hlt : (glCircuitEval C' (List.ofFn (glPair y r))).length - 1 <
                (glCircuitEval C' (List.ofFn (glPair y r))).length := by
              rw [hlenC]; omega
            have hget_c :
                (glCircuitEval C' (List.ofFn (glPair y r)))[
                    outIdx - (glCircuitEval pref (List.ofFn y)).length]'(by omega) =
                  (glCircuitEval C' (List.ofFn (glPair y r)))[
                    (glCircuitEval C' (List.ofFn (glPair y r))).length - 1]'hlt := by
              congr 1
            rw [hget_c, glPredictBit, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
            rfl
          simp only [flipGate, hC0, ↓reduceIte, glVote]
          cases hb : subXorBool σ S
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, serialGateEval,
              List.any_cons, List.any_nil, Bool.or_false, hget_last]
            rfl
          · simp only [↓reduceIte, Bool.xor_true, serialGateEval, hget_last]
            rfl
      constructor
      · intro w hw
        rw [heq_w, List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [heq_circ]
          simp only [List.length_append, hlen1]
          omega
        · rw [heq_circ]
          exact hrec.1 w hw
      · rw [heq_w, List.map_cons, heq_circ]
        congr 1
        · rw [glCircuitEval_append_prefix_getD pref1 _ _ (by rw [hlen1]; omega)]
          exact hw0_val
        · exact hrec.2

private noncomputable def glInverterLoop {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool)
    (off : ℕ) : List (Fin n) → List GLGate × List ℕ
  | [] => ([], [])
  | i :: is =>
      let Ss := neSubsetsList k
      let votes := glBitVotesGates C' v σ i off Ss
      let off1 := off + votes.1.length
      let maj := majGates off1 votes.2
      let wMaj := majOut off1 votes.2.length
      let off2 := off1 + maj.length
      let rest := glInverterLoop C' v σ off2 is
      (votes.1 ++ maj ++ rest.1, wMaj :: rest.2)

private theorem glInverterLoop_length {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool)
    (off : ℕ) (is : List (Fin n)) :
    let m := (neSubsets k).card
    (glInverterLoop C' v σ off is).1.length =
      is.length * (m * (C'.length + 1) + (2 * m + 1) * (m + 1)) ∧
    (glInverterLoop C' v σ off is).2.length = is.length := by
  intro m
  induction is generalizing off with
  | nil => simp [glInverterLoop]
  | cons i is ih =>
      have hv := glBitVotesGates_length C' v σ i off (neSubsetsList k)
      have hm : (neSubsetsList k).length = m := length_neSubsetsList k
      set votes := glBitVotesGates C' v σ i off (neSubsetsList k)
      set off1 := off + votes.1.length
      set maj := majGates off1 votes.2
      set off2 := off1 + maj.length
      obtain ⟨h1, h2⟩ := ih off2
      change (votes.1 ++ maj ++ (glInverterLoop C' v σ off2 is).1).length =
          (i :: is).length * (m * (C'.length + 1) + (2 * m + 1) * (m + 1)) ∧
        (majOut off1 votes.2.length :: (glInverterLoop C' v σ off2 is).2).length = (i :: is).length
      simp only [List.length_append, List.length_cons, h1, h2, maj, length_majGates,
        votes, hv.1, hv.2, hm]
      exact ⟨by ring, trivial⟩

private theorem glInverterLoop_eval {k n : ℕ} (hk : 1 ≤ k) (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool)
    (pref : List GLGate) (is : List (Fin n)) (y : Fin n → Bool) :
    (∀ w ∈ (glInverterLoop C' v σ pref.length is).2,
      w < (pref ++ (glInverterLoop C' v σ pref.length is).1).length) ∧
    (glInverterLoop C' v σ pref.length is).2.map
        (fun w => (glCircuitEval (pref ++ (glInverterLoop C' v σ pref.length is).1)
          (List.ofFn y)).getD w false) =
      is.map (fun i => glCand C' v σ y i) := by
  induction is generalizing pref with
  | nil => simp [glInverterLoop]
  | cons i is ih =>
      set Ss := neSubsetsList k
      set votes := glBitVotesGates C' v σ i pref.length Ss
      set pref1 := pref ++ votes.1
      set maj := majGates pref1.length votes.2
      set pref2 := pref1 ++ maj
      have hv := glBitVotesGates_eval C' v σ i pref Ss y
      have hlen1 : pref1.length = pref.length + votes.1.length := List.length_append
      have hm1 : 1 ≤ votes.2.length := by
        rw [(glBitVotesGates_length C' v σ i pref.length Ss).2,
          length_neSubsetsList, card_neSubsets]
        have : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
      have hmaj_lt : majOut pref1.length votes.2.length < pref2.length := by
        have hdiv : votes.2.length / 2 + 1 < votes.2.length + 1 := by omega
        simp only [pref2, List.length_append, maj, length_majGates, majOut, majRowBase]
        nlinarith
      have hmaj_eval : (glCircuitEval pref2 (List.ofFn y)).getD
          (majOut pref1.length votes.2.length) false = glCand C' v σ y i := by
        have hme := majGates_eval pref1 votes.2 (List.ofFn y) hv.1 hm1
        rw [hme, hv.2]
        have hlenS : votes.2.length = (neSubsets k).card := by
          rw [(glBitVotesGates_length C' v σ i pref.length Ss).2, length_neSubsetsList]
        rw [hlenS]
        simp only [glCand]
        congr 2
        have hnodup : Ss.Nodup := Finset.nodup_toList _
        have h1 : (Ss.map (fun S => glVote C' v σ y i S)).count true =
            (Ss.filter (fun S => glVote C' v σ y i S = true)).length := by
          clear hnodup
          induction Ss with
          | nil => simp
          | cons a t iht =>
              simp only [List.map_cons, List.count_cons, List.filter_cons]
              cases glVote C' v σ y i a <;> simp [iht]
        rw [h1, ← List.toFinset_card_of_nodup (hnodup.filter _)]
        congr 1
        ext S
        simp [Ss, neSubsetsList]
      have hrec := ih pref2
      have hlen2 : pref2.length = pref.length + votes.1.length + maj.length := by
        simp only [pref2, pref1, List.length_append]
      have heq_circ : pref ++ (glInverterLoop C' v σ pref.length (i :: is)).1 =
          pref2 ++ (glInverterLoop C' v σ pref2.length is).1 := by
        change pref ++ (votes.1 ++ majGates (pref.length + votes.1.length) votes.2 ++
            (glInverterLoop C' v σ
              (pref.length + votes.1.length +
                (majGates (pref.length + votes.1.length) votes.2).length) is).1) =
          pref2 ++ (glInverterLoop C' v σ pref2.length is).1
        rw [← hlen1]
        change pref ++
            (votes.1 ++ maj ++ (glInverterLoop C' v σ (pref1.length + maj.length) is).1) =
          pref2 ++ (glInverterLoop C' v σ pref2.length is).1
        have hlen2' : pref1.length + maj.length = pref2.length := by simp [pref2]
        rw [hlen2']
        simp only [pref2, pref1, List.append_assoc]
      have heq_w : (glInverterLoop C' v σ pref.length (i :: is)).2 =
          majOut pref1.length votes.2.length :: (glInverterLoop C' v σ pref2.length is).2 := by
        change majOut (pref.length + votes.1.length) votes.2.length ::
            (glInverterLoop C' v σ
              (pref.length + votes.1.length +
                (majGates (pref.length + votes.1.length) votes.2).length) is).2 =
          majOut pref1.length votes.2.length :: (glInverterLoop C' v σ pref2.length is).2
        rw [← hlen1]
        have hlen2' : pref1.length + maj.length = pref2.length := by simp [pref2]
        change majOut pref1.length votes.2.length ::
            (glInverterLoop C' v σ (pref1.length + maj.length) is).2 = _
        rw [hlen2']
      constructor
      · intro w hw
        rw [heq_w, List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [heq_circ]
          exact lt_of_lt_of_le hmaj_lt (by simp only [List.length_append]; omega)
        · rw [heq_circ]
          exact hrec.1 w hw
      · rw [heq_w, List.map_cons, heq_circ]
        congr 1
        · rw [glCircuitEval_append_prefix_getD pref2 _ _ hmaj_lt]
          exact hmaj_eval
        · exact hrec.2

private noncomputable def glInverter {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool) : List GLGate :=
  let loop := glInverterLoop C' v σ 0 (List.finRange n)
  loop.1 ++ loop.2.map (fun w => (4, [w]))

private theorem glInverter_length {k n : ℕ} (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool) :
    let m := (neSubsets k).card
    (glInverter C' v σ).length =
      n * (m * (C'.length + 1) + (2 * m + 1) * (m + 1)) + n := by
  intro m
  have hl := glInverterLoop_length C' v σ 0 (List.finRange n)
  dsimp only at hl
  simp only [glInverter, List.length_append, List.length_map, hl.1, hl.2, List.length_finRange, m]

private theorem glInverter_outputs {k n : ℕ} (hk : 1 ≤ k) (C' : List GLGate)
    (v : Fin k → (Fin n → Bool)) (σ : Fin k → Bool) (y : Fin n → Bool) :
    glCircuitOutputs (glInverter C' v σ) (List.ofFn y) n = List.ofFn (glCand C' v σ y) := by
  set loop := glInverterLoop C' v σ 0 (List.finRange n)
  have hev := glInverterLoop_eval hk C' v σ [] (List.finRange n) y
  simp only [List.length_nil, List.nil_append] at hev
  have hlen2 : loop.2.length = n := by
    simpa [loop] using (glInverterLoop_length C' v σ 0 (List.finRange n)).2
  have hcopy : glCircuitEval (loop.1 ++ loop.2.map (fun w => (4, [w]))) (List.ofFn y) =
      glCircuitEval loop.1 (List.ofFn y) ++
        loop.2.map (fun w => (glCircuitEval loop.1 (List.ofFn y)).getD w false) := by
    have haux : ∀ (ws : List ℕ), (∀ w ∈ ws, w < loop.1.length) →
        glCircuitEval (loop.1 ++ ws.map (fun w => (4, [w]))) (List.ofFn y) =
          glCircuitEval loop.1 (List.ofFn y) ++
            ws.map (fun w => (glCircuitEval loop.1 (List.ofFn y)).getD w false) := by
      intro ws hws
      induction ws using List.reverseRecOn with
      | nil => simp
      | append_singleton ws w ih =>
          rw [List.map_append, List.map_singleton, ← List.append_assoc, glCircuitEval_snoc]
          have hws' : ∀ u ∈ ws, u < loop.1.length :=
            fun u hu => hws u (List.mem_append_left _ hu)
          rw [ih hws', List.map_append, List.map_singleton, List.append_assoc]
          congr 2
          have hw : w < loop.1.length := hws w (List.mem_append_right _ (List.mem_singleton_self w))
          have hlenL : (glCircuitEval loop.1 (List.ofFn y)).length = loop.1.length :=
            length_glCircuitEval _ _
          simp only [serialGateEval, List.any_cons, List.any_nil, Bool.or_false]
          rw [List.getD_eq_getElem _ _ (by simp [hlenL]; omega),
            List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
    exact haux loop.2 hev.1
  simp only [glCircuitOutputs, glInverter]
  rw [hcopy, hev.2]
  have hdrop : (glCircuitEval loop.1 (List.ofFn y) ++
      (List.finRange n).map (fun i => glCand C' v σ y i)).length - n =
      (glCircuitEval loop.1 (List.ofFn y)).length := by
    simp
  rw [hdrop, List.drop_left]
  rw [List.ofFn_eq_map]

/-- **Goldreich-Levin: hardcore predicate from one-way permutations.** Let $\pi$ be a family of
bijections $\pi_n$ of the set of $n$-bit strings, one for each natural number $n$. Suppose that
$\pi$ is computable by polynomial-size circuits: there is a polynomial $q$ with natural number
coefficients such that for every $n$ some list of at most $q(n)$ serialized gates has, on every
$n$-bit string $x$, outputs (its last $n$ gate values) equal to $\pi_n(x)$. Suppose also that $\pi$
is one-way: for every polynomial $p$ with natural number coefficients and every family $(C_n)$ of
lists of serialized gates with at most $p(n)$ gates in $C_n$ for all $n$, the inversion success
probability of $C_n$ against $\pi_n$ is a negligible function of $n$. Then for every polynomial
$p$ with natural number coefficients and every family $(C'_n)$ of lists of serialized gates with
at most $p(n)$ gates in $C'_n$ for all $n$, the function $n \mapsto \max(0, s_n - 1/2)$ is
negligible, where $s_n$ is the prediction success probability of $C'_n$ against $\pi_n$ for the
inner product modulo 2.

Source: O.
Goldreich and L. A. Levin, "A hard-core predicate for all one-way functions",
Proceedings of the Twenty-First Annual ACM Symposium on Theory of Computing (STOC 1989),
25-32. -/
public theorem goldreich_levin :
    ∀ (π : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool)),
    (∀ n, Function.Bijective (π n)) →
    (∃ pπ : Polynomial ℕ, ∀ n, ∃ Cπ : List GLGate, Cπ.length ≤ pπ.eval n ∧
      ∀ x, glCircuitOutputs Cπ (List.ofFn x) n = List.ofFn (π n x)) →
    (∀ (C : (n : ℕ) → List GLGate) (p : Polynomial ℕ),
      (∀ n, (C n).length ≤ p.eval n) →
        Negligible (fun n => invertSucc (C n) (π n))) →
    ∀ (C' : (n : ℕ) → List GLGate) (p : Polynomial ℕ),
      (∀ n, (C' n).length ≤ p.eval n) →
        Negligible (fun n => max 0 (predictSucc (C' n) (π n) - 1 / 2)) := by
  classical
  intro π _hbij _hpoly hOWF C' p hp
  by_contra hnot
  simp only [Negligible, not_forall, not_exists, not_le] at hnot
  obtain ⟨c, hc⟩ := hnot
  -- Parameter schedule k(n) = clog 2 (2 * n * n^(2c) + 1)
  let kOf (n : ℕ) : ℕ := Nat.clog 2 (2 * n * n ^ (2 * c) + 1)
  -- For each n ≥ 1, pick (v_n, σ_n) if good else default
  let invOf (n : ℕ) : List GLGate :=
    if hn : 1 ≤ n then
      if hex : ∃ (v : Fin (kOf n) → (Fin n → Bool)) (σ : Fin (kOf n) → Bool),
          (1 / (n : ℚ) ^ c) / (2 * (2 : ℚ) ^ (kOf n)) ≤
            ((Finset.univ.filter (fun x : Fin n → Bool =>
              glCand (C' n) v σ (π n x) = x)).card : ℚ) / (2 : ℚ) ^ n then
        glInverter (C' n) hex.choose hex.choose_spec.choose
      else
        glInverter (k := kOf n) (n := n) (C' n) (fun _ _ => false) (fun _ => false)
    else []
  -- Size polynomial q(n)
  let Mpoly : Polynomial ℕ := Polynomial.C 6 * Polynomial.X ^ (2 * c + 1)
  let q : Polynomial ℕ :=
    Polynomial.X * (Mpoly * (p + 1) + (Polynomial.C 2 * Mpoly + 1) * (Mpoly + 1)) + Polynomial.X
  have hinv_len : ∀ n, (invOf n).length ≤ q.eval n := by
    intro n
    by_cases hn : 1 ≤ n
    · have hk_le : 2 ^ kOf n ≤ 6 * n ^ (2 * c + 1) := by
        have hge2 : 2 ≤ 2 * n * n ^ (2 * c) + 1 := by
          have : 1 ≤ n ^ (2 * c) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have hclog : 2 ^ kOf n < 2 * (2 * n * n ^ (2 * c) + 1) := by
          have hpos : 0 < kOf n := Nat.clog_pos (by norm_num) (by omega)
          have hlt : 2 ^ (kOf n - 1) < 2 * n * n ^ (2 * c) + 1 :=
            Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2 * n * n ^ (2 * c) + 1)
          have : 2 ^ kOf n = 2 * 2 ^ (kOf n - 1) := by
            cases hk' : kOf n with
            | zero => omega
            | succ k'' => simp [pow_succ, mul_comm]
          omega
        have hpow : n * n ^ (2 * c) = n ^ (2 * c + 1) := by
          rw [pow_succ, mul_comm]
        have h1 : 1 ≤ n ^ (2 * c + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hm_le : (neSubsets (kOf n)).card ≤ Mpoly.eval n := by
        rw [card_neSubsets]
        simp only [Mpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        omega
      have hlen_any : ∀ (v : Fin (kOf n) → (Fin n → Bool)) (σ : Fin (kOf n) → Bool),
          (glInverter (C' n) v σ).length ≤ q.eval n := by
        intro v σ
        rw [glInverter_length]
        set m := (neSubsets (kOf n)).card
        set M := Mpoly.eval n
        have hqeval : q.eval n = n * (M * (p.eval n + 1) + (2 * M + 1) * (M + 1)) + n := by
          simp only [q, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_one]
        rw [hqeval]
        have hpn := hp n
        gcongr
      simp only [invOf, hn, ↓reduceDIte]
      split_ifs with hex
      · exact hlen_any _ _
      · exact hlen_any _ _
    · simp only [invOf, hn, ↓reduceDIte, List.length_nil]
      exact Nat.zero_le _
  -- Apply one-wayness at exponent 3 * c + 2
  have hneg := hOWF invOf q hinv_len (3 * c + 2)
  obtain ⟨N, hN⟩ := hneg
  obtain ⟨n, hn_ge, hn_gt⟩ := hc (max N 13)
  have hnN : N ≤ n := le_trans (le_max_left N 13) hn_ge
  have hn13 : 13 ≤ n := le_trans (le_max_right N 13) hn_ge
  have hn1 : 1 ≤ n := by omega
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hε_pos : (0 : ℚ) < 1 / (n : ℚ) ^ c := by positivity
  have hpred : 1 / 2 + 1 / (n : ℚ) ^ c ≤ predictSucc (C' n) (π n) := by
    have : 1 / (n : ℚ) ^ c < predictSucc (C' n) (π n) - 1 / 2 := by
      have hmax : max 0 (predictSucc (C' n) (π n) - 1 / 2) =
          predictSucc (C' n) (π n) - 1 / 2 := by
        rcases max_cases (0 : ℚ) (predictSucc (C' n) (π n) - 1 / 2) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · exact h
      rwa [hmax] at hn_gt
    linarith
  have hk1 : 1 ≤ kOf n := by
    have : 1 < 2 * n * n ^ (2 * c) + 1 := by
      have : 1 ≤ n ^ (2 * c) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact Nat.clog_pos (by norm_num) this
  have hm_ge_nat : 2 * n * n ^ (2 * c) ≤ (neSubsets (kOf n)).card := by
    rw [card_neSubsets]
    have hle : 2 * n * n ^ (2 * c) + 1 ≤ 2 ^ kOf n :=
      Nat.le_pow_clog (b := 2) (by norm_num) (2 * n * n ^ (2 * c) + 1)
    omega
  have hm_ge : 2 * (n : ℚ) ≤ ((neSubsets (kOf n)).card : ℚ) * (1 / (n : ℚ) ^ c) ^ 2 := by
    have hpow_ne : ((n : ℚ) ^ c) ^ 2 ≠ 0 := by positivity
    have h1 : (2 * (n : ℚ)) * ((n : ℚ) ^ c) ^ 2 ≤ ((neSubsets (kOf n)).card : ℚ) := by
      have : (2 * n * n ^ (2 * c) : ℚ) ≤ ((neSubsets (kOf n)).card : ℚ) := by
        exact_mod_cast hm_ge_nat
      have hsq : ((n : ℚ) ^ c) ^ 2 = (n : ℚ) ^ (2 * c) := by rw [← pow_mul, mul_comm]
      rw [hsq]
      linarith
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h1
  have hex := exists_good_params hk1 hn1 (C' n) (π n) (1 / (n : ℚ) ^ c) hε_pos hpred hm_ge
  have hinv_ge : (1 / (n : ℚ) ^ c) / (2 * (2 : ℚ) ^ (kOf n)) ≤ invertSucc (invOf n) (π n) := by
    have hdef : ∃ (v : Fin (kOf n) → (Fin n → Bool)) (σ : Fin (kOf n) → Bool),
        invOf n = glInverter (C' n) v σ ∧
        (1 / (n : ℚ) ^ c) / (2 * (2 : ℚ) ^ (kOf n)) ≤
          ((Finset.univ.filter (fun x : Fin n → Bool =>
            glCand (C' n) v σ (π n x) = x)).card : ℚ) / (2 : ℚ) ^ n := by
      refine ⟨hex.choose, hex.choose_spec.choose, ?_, hex.choose_spec.choose_spec⟩
      simp only [invOf, hn1, hex, ↓reduceDIte]
    obtain ⟨v, σ, hinv_eq, hspec⟩ := hdef
    rw [hinv_eq]
    have hset : {x : Fin n → Bool |
        glCircuitOutputs (glInverter (C' n) v σ) (List.ofFn (π n x)) n = List.ofFn x} =
        ↑(Finset.univ.filter (fun x : Fin n → Bool => glCand (C' n) v σ (π n x) = x)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [glInverter_outputs hk1]
      exact List.ofFn_inj
    simp only [invertSucc, hset, Set.ncard_coe_finset]
    exact hspec
  have h2k_le : (2 : ℚ) ^ (kOf n) ≤ 6 * (n : ℚ) ^ (2 * c + 1) := by
    have hlt : 2 ^ (kOf n - 1) < 2 * n * n ^ (2 * c) + 1 :=
      Nat.pow_pred_clog_lt_self 2
        (by have : 1 ≤ n ^ (2 * c) := Nat.one_le_pow _ _ (by omega); nlinarith :
          1 < 2 * n * n ^ (2 * c) + 1)
    have h2k : 2 ^ kOf n = 2 * 2 ^ (kOf n - 1) := by
      cases hk' : kOf n with
      | zero => omega
      | succ k'' => simp [pow_succ, mul_comm]
    have hnat : 2 ^ kOf n ≤ 6 * n ^ (2 * c + 1) := by
      have hpow : n * n ^ (2 * c) = n ^ (2 * c + 1) := by rw [pow_succ, mul_comm]
      have h1 : 1 ≤ n ^ (2 * c + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact_mod_cast hnat
  have hbound_lo : 1 / (n : ℚ) ^ (3 * c + 2) < invertSucc (invOf n) (π n) := by
    have hden_lt : (n : ℚ) ^ c * (2 * (2 : ℚ) ^ (kOf n)) < (n : ℚ) ^ (3 * c + 2) := by
      have h1 : (n : ℚ) ^ c * (2 * (2 : ℚ) ^ (kOf n)) ≤
          12 * (n : ℚ) ^ (3 * c + 1) := by
        have hp : (n : ℚ) ^ c * (n : ℚ) ^ (2 * c + 1) = (n : ℚ) ^ (3 * c + 1) := by
          rw [← pow_add]; congr 1; omega
        have hnc : (0 : ℚ) ≤ (n : ℚ) ^ c := by positivity
        nlinarith
      have h2 : 12 * (n : ℚ) ^ (3 * c + 1) < (n : ℚ) ^ (3 * c + 2) := by
        have hp2 : (n : ℚ) ^ (3 * c + 2) = (n : ℚ) * (n : ℚ) ^ (3 * c + 1) := by
          rw [pow_succ, mul_comm]
        rw [hp2]
        have h12 : (12 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 12 < n)
        have hpos : (0 : ℚ) < (n : ℚ) ^ (3 * c + 1) := by positivity
        nlinarith
      linarith
    have hfrac : 1 / (n : ℚ) ^ (3 * c + 2) < (1 / (n : ℚ) ^ c) / (2 * (2 : ℚ) ^ (kOf n)) := by
      rw [div_div]
      exact one_div_lt_one_div_of_lt (by positivity) hden_lt
    linarith
  have hbound_hi := hN n hnN
  linarith

end MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin

