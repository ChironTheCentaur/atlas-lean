/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinPolyCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive definite matrices stored as upper rows, from integer `LDLᵀ` checks

A symmetric integer matrix is often stored by its upper triangle, row by row: row `i` is
`[Q_ii, Q_i,i+1, …]`. `symMat Q n` is the `n × n` matrix this stores (missing entries read as
`0`). The rounded integer `LDLᵀ` check `psdZ` of
`MathlibExt.Geometry.BachocVallentin.PolyCheck` certifies that the bilinear form `bf` of such
rows is positive semidefinite; it is fast in the kernel (`decide +kernel`). This file connects it
to Mathlib's `Matrix.PosDef`:

* `bf_ofFn`: `bf` of the rows at `List.ofFn v` is the quadratic form of `symMat`;
* `posDef_of_psdZ`: if the rows with `c > 0` subtracted from every diagonal entry pass `psdZ`,
  then `symMat Q n` (over `ℝ`) is positive definite, since its form is at least `c ‖x‖²`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.LinearAlgebra.UpperRows

open MathlibExt.Geometry.BachocVallentin.PolyCheck Matrix

/-- Entry `(i, j)` of the symmetric matrix stored as upper rows `Q` (row `i` is
`[Q_ii, Q_i,i+1, …]`); entries that are not stored read as `0`. -/
def symEntry {α : Type*} [Zero α] (Q : List (List α)) (i j : ℕ) : α :=
  if i ≤ j then (Q.getD i []).getD (j - i) 0 else (Q.getD j []).getD (i - j) 0

/-- The `n × n` symmetric matrix stored as upper rows `Q`. -/
def symMat {α : Type*} [Zero α] (Q : List (List α)) (n : ℕ) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => symEntry Q i j

theorem symEntry_comm {α : Type*} [Zero α] (Q : List (List α)) (i j : ℕ) :
    symEntry Q i j = symEntry Q j i := by
  unfold symEntry
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · simp
  · simp [h.le, not_le.mpr h]

/-- `c` subtracted from the first entry of every row (the diagonal). -/
def shiftDiag (c : ℤ) (Q : List (List ℤ)) : List (List ℤ) :=
  Q.map fun r => (r.headD 0 - c) :: r.tail

theorem symEntry_shiftDiag (c : ℤ) (Q : List (List ℤ)) {i j : ℕ} (hi : i < Q.length) :
    symEntry (shiftDiag c Q) i j = symEntry Q i j - if i = j then c else 0 := by
  unfold symEntry shiftDiag
  have hj : ∀ k : ℕ, k < Q.length →
      ((Q.map fun r => (r.headD 0 - c) :: r.tail).getD k []) =
        ((Q.getD k []).headD 0 - c) :: (Q.getD k []).tail := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, hk]
  have hrow : ∀ (r : List ℤ) (t : ℕ), (((r.headD 0 - c) :: r.tail).getD t 0) =
      r.getD t 0 - if t = 0 then c else 0 := by
    intro r t
    rcases r with _ | ⟨a, r⟩ <;> rcases t with _ | t <;> simp
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : j - i ≠ 0 := by omega
    simp only [h.le, ite_true, hj i hi, hrow, h1, ite_false, h.ne, sub_zero]
  · simp only [le_refl, ite_true, Nat.sub_self]
    rw [hj i hi, hrow]
    simp
  · have hj' : j < Q.length := h.trans hi
    have h1 : i - j ≠ 0 := by omega
    simp only [not_le.mpr h, ite_false, hj j hj', hrow, h1, h.ne', sub_zero]

/-- Rows cast from `ℤ` to `ℚ`. -/
def castRows (Q : List (List ℤ)) : List (List ℚ) := Q.map (·.map fun z : ℤ => (z : ℚ))

theorem symEntry_castRows (Q : List (List ℤ)) (i j : ℕ) :
    symEntry (castRows Q) i j = ((symEntry Q i j : ℤ) : ℚ) := by
  have h : ∀ (k t : ℕ), ((castRows Q).getD k []).getD t 0 = (((Q.getD k []).getD t 0 : ℤ) : ℚ) := by
    intro k t
    unfold castRows
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases Q[k]? with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      rcases r[t]? with _ | z <;> simp
  unfold symEntry
  split_ifs <;> exact h _ _

theorem dotR_ofFn (r : List ℚ) : ∀ {n : ℕ} (w : Fin n → ℝ),
    dotR r (List.ofFn w) = ∑ j : Fin n, (r.getD j 0 : ℝ) * w j
  | 0, w => by simp
  | n + 1, w => by
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    rcases r with _ | ⟨a, r⟩
    · simp
    · rw [dotR_cons_cons, dotR_ofFn r (fun j => w j.succ)]
      simp [Fin.val_succ]

/-- The bilinear form `bf` of upper rows, at `List.ofFn v`, is the quadratic form of `symMat`. -/
theorem bf_ofFn : ∀ {n : ℕ} (Q : List (List ℚ)) (v : Fin n → ℝ),
    bf Q (List.ofFn v) (List.ofFn v) =
      ∑ i : Fin n, ∑ j : Fin n, ((symEntry Q i j : ℚ) : ℝ) * v i * v j
  | 0, Q, v => by simp
  | n + 1, [], v => by
    rw [List.ofFn_succ]
    simp [bf, symEntry]
  | n + 1, row :: R, v => by
    rw [List.ofFn_succ, bf_headD_tail]
    simp only [List.headD_cons, List.tail_cons]
    rw [dotR_ofFn, bf_ofFn R (fun i => v i.succ)]
    simp only [Fin.sum_univ_succ]
    have e00 : symEntry (row :: R) 0 0 = row.headD 0 := by
      cases row <;> simp [symEntry]
    have e0j : ∀ j : Fin n, symEntry (row :: R) 0 (j.succ : ℕ) = row.tail.getD j 0 := by
      intro j
      cases row <;> simp [symEntry, Fin.val_succ]
    have ei0 : ∀ i : Fin n, symEntry (row :: R) (i.succ : ℕ) 0 = row.tail.getD i 0 := by
      intro i
      rw [symEntry_comm, e0j]
    have eij : ∀ i j : Fin n, symEntry (row :: R) (i.succ : ℕ) (j.succ : ℕ) = symEntry R i j := by
      intro i j
      simp only [symEntry, Fin.val_succ, add_le_add_iff_right, List.getD_cons_succ,
        Nat.add_sub_add_right]
    simp only [Fin.val_zero, e00, e0j, ei0, eij, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ((row.tail.getD (↑i) 0 : ℚ) : ℝ) * v 0 * v i.succ =
        v 0 * ∑ j : Fin n, ((row.tail.getD (↑j) 0 : ℚ) : ℝ) * v j.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ i : Fin n, ((row.tail.getD (↑i) 0 : ℚ) : ℝ) * v i.succ * v 0 =
        v 0 * ∑ j : Fin n, ((row.tail.getD (↑j) 0 : ℚ) : ℝ) * v j.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
    ring

/-- **Positive definiteness from an integer `LDLᵀ` check.** If the upper rows `Q` (at least `n`
of them), with `c > 0` subtracted from every diagonal entry, pass the rounded integer check
`psdZ`, then the symmetric matrix `symMat Q n`, read in `ℝ`, is positive definite: its quadratic
form is at least `c ∑ xᵢ²`. -/
theorem posDef_of_psdZ {Q : List (List ℤ)} {n : ℕ} {c m : ℤ} {W : List (ℤ × List ℤ)}
    (hn : n ≤ Q.length) (hc : 0 < c) (h : psdZ (shiftDiag c Q) 1 m W = true) :
    ((symMat Q n).map (Int.cast : ℤ → ℝ)).PosDef := by
  have hP := psdZ_sound _ _ _ _ h
  have hrows : ((shiftDiag c Q).map (·.map fun z : ℤ => (z : ℚ) / 1)) =
      castRows (shiftDiag c Q) := by
    unfold castRows; simp
  rw [hrows] at hP
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [symMat, symEntry_comm Q j i]
  · have h0 := hP.self_nonneg (List.ofFn x)
    rw [bf_ofFn] at h0
    have hsh : ∀ i j : Fin n, ((symEntry (castRows (shiftDiag c Q)) i j : ℚ) : ℝ) =
        ((symEntry Q i j : ℤ) : ℝ) - if i = j then (c : ℝ) else 0 := by
      intro i j
      rw [symEntry_castRows, symEntry_shiftDiag c Q (lt_of_lt_of_le i.isLt hn)]
      split_ifs with h1 h2 h2
      · push_cast; ring
      · exact absurd (Fin.ext h1) h2
      · exact absurd (congrArg Fin.val h2) h1
      · push_cast; ring
    simp only [hsh, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
    have hq : star x ⬝ᵥ ((symMat Q n).map (Int.cast : ℤ → ℝ) *ᵥ x) =
        ∑ i : Fin n, ∑ j : Fin n, ((symEntry Q i j : ℤ) : ℝ) * x i * x j := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, symMat,
        Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hpos : 0 < ∑ i : Fin n, (c : ℝ) * x i * x i := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hck : 0 < (c : ℝ) * x k * x k := by
        rw [mul_assoc]; exact mul_pos (by exact_mod_cast hc) (mul_self_pos.mpr hk)
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (c : ℝ) * x i * x i := by
        intro i _
        rw [mul_assoc]
        exact mul_nonneg (by exact_mod_cast hc.le) (mul_self_nonneg _)
      exact lt_of_lt_of_le hck
        (Finset.single_le_sum (f := fun i => (c : ℝ) * x i * x i) hnn (Finset.mem_univ k))
    rw [hq]
    linarith

end MathlibExt.LinearAlgebra.UpperRows
