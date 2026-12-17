/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The definitions `cellsStd` (from `D4Packing/Capture/FileCheck.lean`) and `lamList`, `allowedW`,
`tupsRule`, `lamS`, `lenL` (from `D4Packing/SliceKernel/Certificates/{Zonal,Rule}.lean`) are ported
from M. Jaswal, "The sphere packing problem in dimension 4" (2026), Lean package,
doi:10.5281/zenodo.25255650, copyright (c) 2026 Manvir Jaswal, released under the Apache License
2.0; they are token-identical to the source (checked by script). The lemmas are new.
-/

module

public import MathlibExt.Geometry.JaswalSlices.BlockTest
public import Mathlib.Data.Finset.Basic

/-!
# The block, cell and `λ_Ω` fields of Jaswal's slice-certificate check

Jaswal's `SliceCoeffCheck p c` (Proposition 5.7, Section D.6) lists, for a decoded program `p` and
certificate `c`: `cells` (the four cells of the pairs are `cellsStd`), `pairPD`, `multPD`, `kerPD`,
`trivPD` (the blocks pass `BlockPD`), `w1`, `w3`, `w4` (the weights, see `Weights`), `lam`
(`λ_Ω ≥ 0`) and `vb` (the residual bound). This file ports the index sets these fields name
(`cellsStd`, `lamS`, `lenL`) and proves the reductions that the generated files
`JaswalSlices.Cert.{Lo,Hi,Top}` use:

* `blockPD_of_eq`: a block stored as rows `Q` whose real matrix is positive definite passes
  `BlockPD`;
* `multPD_of_shape`: `multPD` for any program whose multiplier names and vector lengths are a given
  table, from the same statement for the table.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

/-- The four cells `[−1, −3/4]`, `[−3/4, −1/4]`, `[−1/4, 1/4]`, `[1/4, a]` of the sums of squares on
pairs. -/
def cellsStd : List (ℚ × ℚ) := [(-1, -3/4), (-3/4, -1/4), (-1/4, 1/4), (1/4, 1003/2000)]

/-- The kernel signatures `λ = (λ₁, λ₂)`: `λ₁ ≥ λ₂ ≥ 0`, `λ₁ + λ₂ ≤ 14`, except `λ₁ = λ₂` odd;
increasing. -/
def lamList : List (ℕ × ℕ) :=
  (List.range 15).flatMap fun l1 =>
    ((List.range (l1 + 1)).filter fun l2 => decide (l1 + l2 ≤ 14) && !(l1 == l2 && l1 % 2 == 1)).map
      fun l2 => (l1, l2)

/-- The allowed `w` of a signature: `0 ≤ w ≤ λ₁ − λ₂` with `λ₂ + w` even. -/
def allowedW (l1 l2 : ℕ) : List ℕ := (List.range (l1 - l2 + 1)).filter fun w => (l2 + w) % 2 == 0

/-- The index tuples of a signature, in row order: `(0,0,0)` if `λ = (0,0)`; `(1,0,0)` if `λ₂ = 0`;
`(2, j, w)` for `j = 0..⌊(16 − λ₁ − λ₂)/2⌋` and allowed `w`, `j` outer. -/
def tupsRule (l1 l2 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if l1 = 0 ∧ l2 = 0 then [(0, 0, 0)] else []) ++ (if l2 = 0 then [(1, 0, 0)] else []) ++
    (List.range ((16 - l1 - l2) / 2 + 1)).flatMap fun j => (allowedW l1 l2).map fun w => (2, j, w)

/-- The kernel signatures other than `(0,0)`. -/
def lamS : Finset (ℕ × ℕ) := lamList.toFinset.erase (0, 0)

/-- The number of index tuples of a signature. -/
abbrev lenL (l : ℕ × ℕ) : ℕ := (tupsRule l.1 l.2).length

/-- A natural number written in chunks of 60 decimal digits, most significant first (so that a long
literal fits the line length). -/
def natChunks (l : List ℕ) : ℕ := l.foldl (fun a d => a * 10 ^ 60 + d) 0

/-! ### Reductions -/

lemma find?_eq_getElem?_findIdx {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.find? p = l[l.findIdx p]?
  | [] => rfl
  | a :: l => by
    cases h : p a
    · simp [List.findIdx_cons, h, find?_eq_getElem?_findIdx p l]
    · simp [List.findIdx_cons, h]

lemma toString_str (s : String) : toString s = s := rfl

lemma digitChar_0 : Nat.digitChar 0 = '0' := Nat.digitChar_eq_zero.2 rfl
lemma digitChar_1 : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.2 rfl
lemma digitChar_2 : Nat.digitChar 2 = '2' := Nat.digitChar_eq_two.2 rfl
lemma digitChar_3 : Nat.digitChar 3 = '3' := Nat.digitChar_eq_three.2 rfl
lemma digitChar_4 : Nat.digitChar 4 = '4' := Nat.digitChar_eq_four.2 rfl
lemma digitChar_5 : Nat.digitChar 5 = '5' := Nat.digitChar_eq_five.2 rfl
lemma digitChar_6 : Nat.digitChar 6 = '6' := Nat.digitChar_eq_six.2 rfl
lemma digitChar_7 : Nat.digitChar 7 = '7' := Nat.digitChar_eq_seven.2 rfl
lemma digitChar_8 : Nat.digitChar 8 = '8' := Nat.digitChar_eq_eight.2 rfl
lemma digitChar_9 : Nat.digitChar 9 = '9' := Nat.digitChar_eq_nine.2 rfl

/-- Computes `nm.toList` for a block name `nm` written with `s!` and natural numbers below `100`
(Lean's `Nat.repr` is not unfolded by the kernel in a module). -/
macro "name_toList" : tactic => `(tactic| simp [String.toList_append, Nat.toDigits_of_lt_base,
  Nat.toDigits_of_base_le, toString_str, digitChar_0, digitChar_1, digitChar_2, digitChar_3,
  digitChar_4, digitChar_5, digitChar_6, digitChar_7, digitChar_8, digitChar_9])

/-- A block of a certificate by its index in the file: the lookup by name compares the
characters of the names with those of a literal `s` (which the kernel evaluates), and the block
is then read off by index. -/
theorem block_of_idx {c : Cert} {nm x : String} (s : String) {i : ℕ} {B : Array (Array Int)}
    (hn : nm.toList = s.toList) (hi : c.blocks.findIdx (fun b => b.1.toList == s.toList) = i)
    (hx : c.blocks[i]? = some (x, B)) : c.block nm = B := by
  rw [← hn] at hi
  have hp : (fun b : String × Array (Array Int) => decide (b.1 = nm)) =
      fun b => b.1.toList == nm.toList := by
    funext b
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, String.toList_inj]
  unfold Cert.block
  rw [hp, find?_eq_getElem?_findIdx, hi, hx]
  rfl

/-- A stored block equal to the rows `Q`, whose real matrix of size `n` is positive definite,
passes `BlockPD`. -/
theorem blockPD_of_eq {B : Array (Array Int)} {Q : List (List ℤ)} {n : ℕ} (hB : B = rowsArr Q)
    (h : ((MathlibExt.LinearAlgebra.UpperRows.symMat Q n).map (Int.cast : ℤ → ℝ)).PosDef) :
    BlockPD B n := hB ▸ blockPD_of_posDef h

/-- The names of the multipliers of a program with the lengths of the vectors of their parts. -/
def multShape (p : Prog) : List (String × List ℕ) :=
  p.mults.map fun m => (m.name, m.parts.map fun wv => wv.2.length)

/-- `multPD` of `SliceCoeffCheck` for every program with a given multiplier table. -/
theorem multPD_of_shape (c : Cert) (T : List (String × List ℕ))
    (hT : ∀ e ∈ T, ∀ len ∈ e.2, len = (c.block e.1).size ∧
      BlockPD (c.block e.1) (c.block e.1).size)
    (p : Prog) (hp : multShape p = T) :
    ∀ m ∈ p.mults, ∀ wv ∈ m.parts,
      wv.2.length = (c.block m.name).size ∧ BlockPD (c.block m.name) (c.block m.name).size := by
  intro m hm wv hwv
  have hmem : (m.name, m.parts.map fun wv => wv.2.length) ∈ T := by
    rw [← hp]; exact List.mem_map.2 ⟨m, hm, rfl⟩
  exact hT _ hmem _ (List.mem_map.2 ⟨wv, hwv, rfl⟩)

end MathlibExt.Geometry.JaswalSlices
