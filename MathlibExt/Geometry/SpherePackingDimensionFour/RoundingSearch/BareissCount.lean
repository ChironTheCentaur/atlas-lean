/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.EnclosureCheck

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fraction-free eigenvalue counts for the rounding search of Lemma D.6

`countAbove T t` (in `RoundingSearch.EnclosureCheck`) eliminates `T - t I` over `ℚ`. For a
dyadic threshold `t = a / 2^e` this file computes the same count with integers only:
fraction-free (Bareiss) elimination of `M = 2^e T - a I`, whose stage values `D_k` (the leading
principal minors of `M`) give the pivots `D_k / (2^e D_{k-1})` of `T - t I` (`D_{-1} = 1`).

The test does not rely on the theory of minors: each exact division of a Bareiss step is
checked when it is computed (`bareissD` fails otherwise), and `ldlPivots_of_bareissD` proves by
induction that the stage matrices are `2^e D_{k-1}` times the Schur complements of elimination over
`ℚ`. So `countAboveZ_sound : countAboveZ T a e = some c → countAbove T (a / 2^e) = some c`, and the
dyadic enclosure test `rawPhiCheckZ` is sound for `RawPhiGt` (`rawPhiGt_of_rawPhiCheckZ`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-- Fraction-free elimination of `A` with previous stage value `prev`: the stage values `D_k`
(`D_0 = A 0 0`), or `none` on a zero stage value or a division that is not exact. -/
def bareissD : {n : ℕ} → ℤ → Matrix (Fin n) (Fin n) ℤ → Option (Fin n → ℤ)
  | 0, _, _ => some Fin.elim0
  | _ + 1, prev, A =>
    if A 0 0 = 0 then none
    else if ∀ i j : Fin _, prev ∣ A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ then
      (bareissD (A 0 0) (Matrix.of fun i j =>
        (A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) / prev)).map (Fin.cons (A 0 0))
    else none

/-- The pivots `D_k / (c D_{k-1})` from the stage values (`D_{-1} = prev`), for the scale `c`. -/
def bareissPiv (c : ℚ) : {n : ℕ} → ℤ → (Fin n → ℤ) → Fin n → ℚ
  | 0, _, _ => Fin.elim0
  | _ + 1, prev, D => Fin.cons ((D 0 : ℚ) / (prev * c)) (bareissPiv c (D 0) (Fin.tail D))

/-- If `A = prev c S` (`prev ≠ 0`, `c ≠ 0`) and fraction-free elimination of `A` succeeds,
elimination of `S` over `ℚ` succeeds with the pivots `D_k / (c D_{k-1})`. -/
theorem ldlPivots_of_bareissD (c : ℚ) (hc : c ≠ 0) : ∀ {n : ℕ} (prev : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℤ), prev ≠ 0 →
    (∀ i j, (A i j : ℚ) = prev * (c * S i j)) → bareissD prev A = some D →
    ldlPivots S = some (bareissPiv c prev D)
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, prev, A, S, D, hp, hAS, h => by
    have hp' : (prev : ℚ) ≠ 0 := by exact_mod_cast hp
    unfold bareissD at h
    split_ifs at h with h0 hdiv
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨D', hD', rfl⟩ := h
    have hS0 : S 0 0 = (A 0 0 : ℚ) / (prev * c) := by rw [hAS]; field_simp
    have hS0ne : S 0 0 ≠ 0 := by
      rw [hS0]; exact div_ne_zero (by exact_mod_cast h0) (mul_ne_zero hp' hc)
    have hA0 : (A 0 0 : ℤ) ≠ 0 := h0
    have ih := ldlPivots_of_bareissD c hc (A 0 0) _ (schurStep S) D' hA0 (fun i j => by
      simp only [Matrix.of_apply, schurStep]
      rw [Int.cast_div (hdiv i j) hp']
      push_cast
      rw [hAS, hAS, hAS, hAS]
      field_simp) hD'
    unfold ldlPivots
    rw [ite_eq_right hS0ne, ih]
    simp only [Option.map_some, bareissPiv, Fin.cons_zero, Fin.tail_cons, hS0]

/-- The number of positive pivots of `T - (a / 2^e) I`, by fraction-free elimination of
`2^e T - a I`. -/
def countAboveZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (e : ℕ) : Option ℕ :=
  (bareissD 1 (Matrix.of fun i j => 2 ^ e * T i j - if i = j then a else 0)).map
    fun D => (univ.filter fun i => 0 < bareissPiv (2 ^ e) 1 D i).card

theorem countAboveZ_sound {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {a : ℤ} {e : ℕ} {c : ℕ}
    (h : countAboveZ T a e = some c) : countAbove T ((a : ℚ) / 2 ^ e) = some c := by
  unfold countAboveZ at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨D, hD, rfl⟩ := h
  have hl := ldlPivots_of_bareissD (2 ^ e) (by positivity) 1 _
    (ratZ T - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin n) (Fin n) ℚ)) D one_ne_zero
    (fun i j => by
      simp only [Matrix.of_apply, ratZ, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      split_ifs
      · push_cast; field_simp
      · simp) hD
  unfold countAbove
  rw [hl]
  simp

/-! ### The same elimination on lists

The kernel evaluates elimination much faster on materialized lists than on matrices given as
functions (whose entries are recomputed from the previous stage). `bareissL` is the list form of
`bareissD`; `bareissD_of_bareissL` transfers it. -/

/-- One fraction-free step on a list of rows: the first stage value and the next rows, or
`none` on a zero stage value or an inexact division. -/
def stepL (prev : ℤ) : List (List ℤ) → Option (ℤ × List (List ℤ))
  | (a00 :: r0) :: rest =>
    if a00 = 0 then none
    else
      let rows := rest.map fun row => match row with
        | ai0 :: ri => List.zipWith (fun aij a0j => a00 * aij - ai0 * a0j) ri r0
        | [] => []
      if rows.all (·.all fun x => x % prev == 0) then some (a00, rows.map (·.map (· / prev)))
      else none
  | _ => none

/-- Fraction-free elimination on a list of rows, `f` steps. -/
def bareissL : ℕ → ℤ → List (List ℤ) → Option (List ℤ)
  | 0, _, _ => some []
  | f + 1, prev, A => (stepL prev A).bind fun x => (bareissL f x.1 x.2).map (x.1 :: ·)

/-- The rows of a square matrix. -/
def rowsOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => A i j

theorem zipWith_ofFn {α β γ : Type} {n : ℕ} (f : α → β → γ) (g : Fin n → α) (h : Fin n → β) :
    List.zipWith f (List.ofFn g) (List.ofFn h) = List.ofFn fun i => f (g i) (h i) := by
  apply List.ext_getElem <;> simp

theorem stepL_rowsOf {n : ℕ} (prev : ℤ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    stepL prev (rowsOf A) =
      if A 0 0 = 0 then none
      else if ∀ i j : Fin n, prev ∣ A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ then
        some (A 0 0, rowsOf (Matrix.of fun i j =>
          (A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) / prev))
      else none := by
  have hrows :
      (List.ofFn fun i : Fin n => A i.succ 0 :: List.ofFn fun j : Fin n => A i.succ j.succ).map
      (fun row => match row with
        | ai0 :: ri => List.zipWith (fun aij a0j => A 0 0 * aij - ai0 * a0j) ri
            (List.ofFn fun j : Fin n => A 0 j.succ)
        | [] => []) =
      List.ofFn fun i => List.ofFn fun j => A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ := by
    simp [List.map_ofFn, Function.comp_def, zipWith_ofFn]
  simp only [rowsOf, List.ofFn_succ, stepL, hrows]
  by_cases h0 : A 0 0 = 0
  · simp [h0]
  by_cases h2 : ∀ i j : Fin n, prev ∣ A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ
  · have hall : (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
        A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ).all
        (·.all fun x => x % prev == 0) = true := by
      rw [List.all_eq_true]
      intro row hrow
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      simpa using Int.emod_eq_zero_of_dvd (h2 i j)
    simp [h0, h2, hall, List.map_ofFn, Function.comp_def]
  · have hall : (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
        A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ).all
        (·.all fun x => x % prev == 0) = false := by
      rw [← Bool.not_eq_true, List.all_eq_true]
      intro h
      refine h2 fun i j => Int.dvd_of_emod_eq_zero ?_
      have hi := List.all_eq_true.mp (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) _
        (List.mem_ofFn.mpr ⟨j, rfl⟩)
      simpa using hi
    simp [h0, h2, hall]

theorem bareissD_of_bareissL : ∀ {n : ℕ} (prev : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (Ds : List ℤ), bareissL n prev (rowsOf A) = some Ds →
    bareissD prev A = some fun i => Ds.getD i.val 0
  | 0, _, _, _, h => by
    simp only [bareissL, Option.some.injEq] at h
    subst h
    simp only [bareissD, Option.some.injEq]
    funext i; exact i.elim0
  | n + 1, prev, A, Ds, h => by
    simp only [bareissL, stepL_rowsOf, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    unfold bareissD
    split_ifs at hx ⊢ with h0 h1
    simp only [Option.some.injEq] at hx
    subst hx
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨Ds', hDs', rfl⟩ := h
    rw [bareissD_of_bareissL _ _ Ds' hDs']
    simp only [Option.map_some, Option.some.injEq]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `countAboveZ` with the elimination on lists. -/
def countAboveL {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (e : ℕ) : Option ℕ :=
  (bareissL n 1 (rowsOf (Matrix.of fun i j => 2 ^ e * T i j - if i = j then a else 0))).map
    fun Ds => (univ.filter fun i : Fin n =>
      0 < bareissPiv (2 ^ e) 1 (fun i : Fin n => Ds.getD i.val 0) i).card

theorem countAboveZ_of_countAboveL {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {a : ℤ} {e : ℕ}
    {c : ℕ} (h : countAboveL T a e = some c) : countAboveZ T a e = some c := by
  unfold countAboveL at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨Ds, hDs, rfl⟩ := h
  unfold countAboveZ
  rw [bareissD_of_bareissL _ _ _ hDs]
  rfl

/-- A dyadic number `a / 2^e`. -/
def dy (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / 2 ^ x.2

/-- The test of a dyadic lower end of the enclosure of `μ_l`. -/
def lowerEndOKZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (x : ℤ × ℕ) (l : Fin n) : Bool :=
  decide (x.1 ≤ -(rowBound T : ℤ) * 2 ^ x.2)
    || (countAboveL T x.1 x.2).any fun c => decide (l.val < c)

/-- The test of a dyadic upper end of the enclosure of `μ_l`. -/
def upperEndOKZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (x : ℤ × ℕ) (l : Fin n) : Bool :=
  decide ((rowBound T : ℤ) * 2 ^ x.2 ≤ x.1)
    || (countAboveL T x.1 x.2).any fun c => decide (c ≤ l.val)

theorem lowerEndOK_of_lowerEndOKZ {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {x : ℤ × ℕ} {l : Fin n}
    (h : lowerEndOKZ T x l = true) : lowerEndOK T (dy x) l = true := by
  unfold lowerEndOKZ at h
  unfold lowerEndOK
  rcases Bool.or_eq_true_iff.mp h with h | h
  · refine Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true ?_))
    have h := of_decide_eq_true h
    unfold dy
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h
  · cases hc : countAboveL T x.1 x.2 with
    | none => rw [hc] at h; exact absurd h (by simp)
    | some c =>
      rw [hc] at h
      refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
      unfold dy
      rw [countAboveZ_sound (countAboveZ_of_countAboveL hc)]
      exact h

theorem upperEndOK_of_upperEndOKZ {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {x : ℤ × ℕ} {l : Fin n}
    (h : upperEndOKZ T x l = true) : upperEndOK T (dy x) l = true := by
  unfold upperEndOKZ at h
  unfold upperEndOK
  rcases Bool.or_eq_true_iff.mp h with h | h
  · refine Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true ?_))
    have h := of_decide_eq_true h
    unfold dy
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h
  · cases hc : countAboveL T x.1 x.2 with
    | none => rw [hc] at h; exact absurd h (by simp)
    | some c =>
      rw [hc] at h
      refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
      unfold dy
      rw [countAboveZ_sound (countAboveZ_of_countAboveL hc)]
      exact h

/-- **The dyadic enclosure test**, with integer elimination. -/
def enclCheckZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℤ × ℕ) : Bool :=
  decide (Tᵀ = T) && decide (∀ l, lowerEndOKZ T (lo l) l = true ∧ upperEndOKZ T (hi l) l = true)

theorem enclCheck_of_enclCheckZ {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {lo hi : Fin n → ℤ × ℕ}
    (h : enclCheckZ T lo hi = true) :
    enclCheck T (fun l => dy (lo l)) (fun l => dy (hi l)) = true := by
  unfold enclCheckZ at h
  unfold enclCheck
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, decide_eq_true fun l => ?_⟩
  have h2 := of_decide_eq_true h.2 l
  exact ⟨lowerEndOK_of_lowerEndOKZ h2.1, upperEndOK_of_upperEndOKZ h2.2⟩

/-- **The dyadic eigenvalue discard test.** -/
def rawPhiCheckZ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) (lo hi : Fin n → ℤ × ℕ) : Bool :=
  enclCheckZ T lo hi && decide (b < rawLow (fun l => dy (lo l)) (fun l => dy (hi l)))

theorem rawPhiGt_of_rawPhiCheckZ {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {b : ℚ}
    {lo hi : Fin n → ℤ × ℕ} (h : rawPhiCheckZ T b lo hi = true) : RawPhiGt T b := by
  unfold rawPhiCheckZ at h
  rw [Bool.and_eq_true] at h
  exact rawPhiGt_of_rawPhiCheck (lo := fun l => dy (lo l)) (hi := fun l => dy (hi l))
    (by unfold rawPhiCheck; rw [enclCheck_of_enclCheckZ h.1, h.2]; rfl)

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
