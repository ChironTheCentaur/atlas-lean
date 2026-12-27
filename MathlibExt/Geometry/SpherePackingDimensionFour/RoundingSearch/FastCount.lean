/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.LevelCheck
public import MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationBorder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A fast eigenvalue count for the rounding search of Lemma D.6

`countAbove T t` (in `EnclosureCheck`) eliminates `T − t I` over `ℚ`. This file computes the same
count with integers only, and shares the work between the many matrices of the search that have
the same leading block.

For a threshold `t = a / 2^e` and a symmetric integer matrix `A` (an entry function, read on the
indices `0, …, N − 1`), `chain f a e N` runs through the leading blocks `A_n` (`n = 0, 1, …`): for
each it keeps an integer matrix `X_n` with `(2^e A_n − a I) X_n = d_n I` (the adjugate), the scalar
`d_n` and the number of positive pivots of the elimination of `A_n − t I`. A step borders `X_n` by
the next row (the classical bordering formula, computed with integer division) and checks
`(2^e A_{n+1} − a I) X_{n+1} = d_{n+1} I` entry by entry, so the formula is never trusted. The
count of the next block comes from `ldlPivots_border`: the last pivot has the sign of
`d_{n+1} d_n`.

A matrix of the search bordered by a row `ρ` then costs one quadratic form `ρᵀ X_n ρ`
(`borderCount`).

* `chain_sound`: every state of `chain` is correct: elimination of `A_n − t I` succeeds with the
  recorded number of positive pivots, and `X_n` is a scaled inverse.
* `countAbove_of_borderCount`: the count of a bordered block from a chain state.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-! ### Integer lists as zero-padded vectors and matrices -/

/-- Entry `i` of a list, `0` past its end. -/
def vget (v : List ℤ) (i : ℕ) : ℤ := v.getD i 0

/-- Entry `(i, j)` of a list of rows, `0` outside it. -/
def mget (X : List (List ℤ)) (i j : ℕ) : ℤ := vget (X.getD i []) j

/-- `s * y` with a fast path for the letters `0, 1, −1`. -/
def mulL (s y : ℤ) : ℤ :=
  match s with
  | .ofNat 0 => 0
  | .ofNat 1 => y
  | .negSucc 0 => Int.neg y
  | _ => Int.mul s y

theorem mulL_eq (s y : ℤ) : mulL s y = s * y := by
  unfold mulL
  split
  · simp
  · change y = 1 * y; simp
  · change -y = -1 * y; simp
  · rfl

/-- Entrywise sum, the shorter list padded with zeros. -/
def vadd : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => Int.add x y :: vadd xs ys
  | [], ys => ys
  | xs, [] => xs

theorem vget_vadd : ∀ (u v : List ℤ) (i : ℕ), vget (vadd u v) i = vget u i + vget v i
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, i + 1 => vget_vadd xs ys i
  | [], ys, i => by simp [vadd, vget]
  | x :: xs, [], i => by simp [vadd, vget]

/-- `s • v`. -/
def vscale (s : ℤ) : List ℤ → List ℤ
  | x :: xs => mulL s x :: vscale s xs
  | [] => []

theorem vget_vscale (s : ℤ) : ∀ (v : List ℤ) (i : ℕ), vget (vscale s v) i = s * vget v i
  | x :: xs, 0 => mulL_eq s x
  | x :: xs, i + 1 => vget_vscale s xs i
  | [], i => by simp [vscale, vget]

/-- `Σ_l c_l X_l`, a combination of the rows of `X` (rows with a zero coefficient are skipped). -/
def comb : List ℤ → List (List ℤ) → List ℤ
  | s :: cs, r :: rs => if s = 0 then comb cs rs else vadd (vscale s r) (comb cs rs)
  | _, _ => []

theorem vget_comb : ∀ (c : List ℤ) (X : List (List ℤ)) (j : ℕ),
    vget (comb c X) j = ∑ l ∈ range c.length, vget c l * mget X l j
  | [], X, j => by simp [comb, vget]
  | s :: cs, [], j => by
    simp only [comb, List.length_cons]
    rw [Finset.sum_eq_zero]
    · simp [vget]
    · intro l _; simp [mget, vget]
  | s :: cs, r :: rs, j => by
    rw [List.length_cons, Finset.sum_range_succ']
    have ih := vget_comb cs rs j
    have e : ∀ l, vget (s :: cs) (l + 1) * mget (r :: rs) (l + 1) j = vget cs l * mget rs l j :=
      fun l => rfl
    simp only [e, ← ih]
    have e0 : vget (s :: cs) 0 * mget (r :: rs) 0 j = s * vget r j := rfl
    rw [e0]
    simp only [comb]
    split_ifs with hs
    · simp [hs]
    · rw [vget_vadd, vget_vscale, add_comm]

/-- `Σ_l u_l v_l`. -/
def dot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => Int.add (mulL x y) (dot xs ys)
  | _, _ => 0

theorem dot_eq : ∀ (u v : List ℤ), dot u v = ∑ l ∈ range u.length, vget u l * vget v l
  | [], v => by simp [dot]
  | x :: xs, [] => by
    simp only [dot, List.length_cons]
    rw [Finset.sum_eq_zero]
    intro l _; cases l <;> simp [vget]
  | x :: xs, y :: ys => by
    rw [List.length_cons, Finset.sum_range_succ']
    change mulL x y + dot xs ys = _
    rw [dot_eq xs ys, mulL_eq]
    simp only [vget, List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `0 < x`, by the constructor. -/
def ipos : ℤ → Bool
  | .ofNat (_ + 1) => true
  | _ => false

theorem ipos_iff (x : ℤ) : ipos x = true ↔ 0 < x := by
  match x with
  | .ofNat 0 => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | .ofNat (n + 1) => exact ⟨fun _ => Int.natCast_pos.mpr (Nat.succ_pos n), fun _ => rfl⟩
  | .negSucc n => exact ⟨fun h => Bool.noConfusion h, fun h => ((Int.negSucc_not_pos n).mp h).elim⟩

/-- `x = 0`, by the constructor. -/
def izero : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

theorem izero_iff (x : ℤ) : izero x = true ↔ x = 0 := by
  match x with
  | .ofNat 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | .ofNat (n + 1) => exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h fun h' =>
      Nat.noConfusion h'⟩
  | .negSucc n => exact ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h⟩

/-! ### Matrices of lists over `ℚ` -/

/-- The `n × n` rational matrix of a list of rows. -/
def lmat (n : ℕ) (X : List (List ℤ)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (mget X i j : ℚ)

/-- The `n × n` rational matrix of an entry function. -/
def fmat (f : ℕ → ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (f i j : ℚ)

/-- The number of positive pivots. -/
def countPos {n : ℕ} (p : Fin n → ℚ) : ℕ := (univ.filter fun i => 0 < p i).card

theorem countPos_snoc {n : ℕ} (p : Fin n → ℚ) (x : ℚ) :
    countPos (Fin.snoc p x : Fin (n + 1) → ℚ) = countPos p + if 0 < x then 1 else 0 := by
  unfold countPos
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The state of the chain after the block of size `n`: a scaled inverse `X`, its scalar `d`
and the number of positive pivots. -/
structure CState where
  /-- The rows of `X`. -/
  X : List (List ℤ)
  /-- The scalar `d` of `(2^e A_n − a I) X = d I`. -/
  d : ℤ
  /-- The number of positive pivots of the elimination of `A_n − t I`. -/
  cnt : ℕ

/-- The last pivot of a block bordered by `v` with scaled corner `cc`, times `4^e d`:
`cc d − 4^e vᵀ X v`. -/
def borderQ (pe2 cc : ℤ) (s : CState) (v : List ℤ) : ℤ :=
  Int.sub (Int.mul cc s.d) (Int.mul pe2 (dot v (comb v s.X)))

/-- The count of positive pivots of a bordered block, from the chain state of its leading block,
or `none` on a zero pivot. -/
def borderCount (pe2 cc : ℤ) (s : CState) (v : List ℤ) : Option ℕ :=
  let Q := borderQ pe2 cc s v
  if izero Q then none else some (if ipos Q == ipos s.d then s.cnt + 1 else s.cnt)

/-- The invariant of a chain state for the leading block of size `n` of `f`, at the threshold
`t = a / 2^e`. -/
def CInv (f : ℕ → ℕ → ℤ) (a : ℤ) (e n : ℕ) (s : CState) : Prop :=
  (∃ p, ldlPivots (fmat f n - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin n) (Fin n) ℚ)) = some p
      ∧ countPos p = s.cnt)
    ∧ (fmat f n - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin n) (Fin n) ℚ)) * lmat n s.X
        = ((s.d : ℚ) / 2 ^ e) • 1
    ∧ s.d ≠ 0

theorem vget_eq_zero {v : List ℤ} {l : ℕ} (h : v.length ≤ l) : vget v l = 0 := by
  simp [vget, List.getElem?_eq_none h]

theorem sum_range_vget {v : List ℤ} {n : ℕ} (hv : v.length ≤ n) (g : ℕ → ℤ) :
    ∑ l ∈ range v.length, vget v l * g l = ∑ l ∈ range n, vget v l * g l := by
  refine Finset.sum_subset (Finset.range_subset_range.mpr hv) fun l _ hl => ?_
  rw [vget_eq_zero (by simpa using hl), zero_mul]

theorem dot_comb_eq (n : ℕ) (v : List ℤ) (hv : v.length ≤ n) (X : List (List ℤ)) :
    (dot v (comb v X) : ℚ) = (fun i : Fin n => (vget v i : ℚ)) ⬝ᵥ
      (lmat n X *ᵥ fun i : Fin n => (vget v i : ℚ)) := by
  rw [dot_eq, sum_range_vget hv]
  simp only [vget_comb, sum_range_vget hv]
  simp only [dotProduct, Matrix.mulVec, lmat, Matrix.of_apply]
  have e1 : ∀ i : ℕ, ∑ j : Fin n, (mget X i j : ℚ) * (vget v j : ℚ)
      = ∑ j ∈ range n, (mget X i j : ℚ) * (vget v j : ℚ) := fun i =>
    Fin.sum_univ_eq_sum_range (fun j => (mget X i j : ℚ) * (vget v j : ℚ)) n
  simp only [e1]
  rw [Fin.sum_univ_eq_sum_range (fun i => (vget v i : ℚ) * ∑ j ∈ range n, (mget X i j : ℚ) *
    (vget v j : ℚ)) n]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The count of a bordered block.** If `S` has leading block `A_n − t I` with a correct chain
state `s`, border `v` and corner `c − t`, then `borderCount` is the number of positive pivots
of the elimination of `S`. -/
theorem ldlPivots_of_borderCount (f : ℕ → ℕ → ℤ) (a : ℤ) (e n : ℕ) (s : CState)
    (hs : CInv f a e n s) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hS : ∀ i j, S i j = S j i)
    (hlead : leadBlock S = fmat f n - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin n) (Fin n) ℚ))
    (v : List ℤ) (hv : v.length ≤ n) (hb : ∀ i, borderRow S i = (vget v i : ℚ)) (c : ℤ)
    (hc : S (Fin.last n) (Fin.last n) = c - (a : ℚ) / 2 ^ e) {r : ℕ}
    (h : borderCount (4 ^ e) (2 ^ e * c - a) s v = some r) :
    ∃ p, ldlPivots S = some p ∧ countPos p = r := by
  obtain ⟨⟨p0, hp0, hc0⟩, hX, hd⟩ := hs
  rw [← hlead] at hp0 hX
  set Q := borderQ (4 ^ e) (2 ^ e * c - a) s v with hQ
  have hQ0 : Q ≠ 0 := by
    intro h0
    simp only [borderCount, ← hQ, (izero_iff Q).mpr h0, ite_true] at h
    cases h
  have hr : r = if ipos Q == ipos s.d then s.cnt + 1 else s.cnt := by
    have : izero Q = false := by
      cases hz : izero Q
      · rfl
      · exact absurd ((izero_iff Q).mp hz) hQ0
    simp only [borderCount, ← hQ, this] at h
    exact (Option.some.inj h).symm
  have he : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have hd' : (s.d : ℚ) / 2 ^ e ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hd) he
  have hbr : borderRow S = fun i : Fin n => (vget v i : ℚ) := funext hb
  have hnum : borderNum S (lmat n s.X) ((s.d : ℚ) / 2 ^ e) = (Q : ℚ) / 4 ^ e := by
    rw [borderNum, hbr, ← dot_comb_eq n v hv s.X, hc, hQ, borderQ]
    change _ - _ = ((((2 ^ e * c - a) * s.d - 4 ^ e * dot v (comb v s.X) : ℤ) : ℚ)) / 4 ^ e
    push_cast
    rw [show (4 : ℚ) ^ e = 2 ^ e * 2 ^ e by rw [← mul_pow]; norm_num]
    field_simp
  have hne : borderNum S (lmat n s.X) ((s.d : ℚ) / 2 ^ e) ≠ 0 := by
    rw [hnum]
    exact div_ne_zero (Int.cast_ne_zero.mpr hQ0) (pow_ne_zero _ (by norm_num))
  refine ⟨_, ldlPivots_border S hS (lmat n s.X) hd' hp0 hX hne, ?_⟩
  rw [countPos_snoc, hc0, hr, hnum]
  have hsign : (0 < (Q : ℚ) / 4 ^ e / ((s.d : ℚ) / 2 ^ e)) ↔ (ipos Q == ipos s.d) = true := by
    rw [show (Q : ℚ) / 4 ^ e / ((s.d : ℚ) / 2 ^ e) = (Q : ℚ) / s.d / 2 ^ e by
      rw [show (4 : ℚ) ^ e = 2 ^ e * 2 ^ e by rw [← mul_pow]; norm_num]
      field_simp]
    rw [div_pos_iff_of_pos_right (pow_pos (by norm_num) _), beq_iff_eq]
    have hq := ipos_iff Q
    have hdd := ipos_iff s.d
    rcases lt_or_gt_of_ne hQ0 with hq0 | hq0 <;> rcases lt_or_gt_of_ne hd with hd0 | hd0
    · have h1 : ipos Q = false := Bool.eq_false_iff.mpr fun h' => by
        have := hq.mp h'; omega
      have h2 : ipos s.d = false := Bool.eq_false_iff.mpr fun h' => by
        have := hdd.mp h'; omega
      rw [h1, h2]
      simp only [iff_true]
      exact div_pos_of_neg_of_neg (by exact_mod_cast hq0) (by exact_mod_cast hd0)
    · have h1 : ipos Q = false := Bool.eq_false_iff.mpr fun h' => by
        have := hq.mp h'; omega
      rw [h1, (hdd.mpr hd0)]
      simp only [Bool.false_eq_true, iff_false, not_lt]
      exact (div_neg_of_neg_of_pos (by exact_mod_cast hq0) (by exact_mod_cast hd0)).le
    · have h2 : ipos s.d = false := Bool.eq_false_iff.mpr fun h' => by
        have := hdd.mp h'; omega
      rw [hq.mpr hq0, h2]
      simp only [Bool.true_eq_false, iff_false, not_lt]
      exact (div_neg_of_pos_of_neg (by exact_mod_cast hq0) (by exact_mod_cast hd0)).le
    · rw [hq.mpr hq0, hdd.mpr hd0]
      simp only [iff_true]
      exact div_pos (by exact_mod_cast hq0) (by exact_mod_cast hd0)
  by_cases hb' : (ipos Q == ipos s.d) = true
  · rw [ite_eq_left (hsign.mpr hb'), ite_eq_left hb']
  · rw [ite_eq_right (fun h => hb' (hsign.mp h)), ite_eq_right hb', add_zero]

/-! ### The chain of leading blocks -/

/-- Row `i` of the leading block of size `n` of `f`. -/
def rowF (f : ℕ → ℕ → ℤ) (i n : ℕ) : List ℤ := (List.range n).map (f i)

theorem vget_rowF (f : ℕ → ℕ → ℤ) {i n l : ℕ} (hl : l < n) : vget (rowF f i n) l = f i l := by
  simp [vget, rowF, hl]

theorem length_rowF (f : ℕ → ℕ → ℤ) (i n : ℕ) : (rowF f i n).length = n := by simp [rowF]

/-- A bordered row: `(Q X_ij + w_i w_j) / d` (integer division). -/
def bordRow (Q d wi : ℤ) : List ℤ → List ℤ → List ℤ
  | x :: xs, wj :: ws => Int.tdiv (Int.add (Int.mul Q x) (Int.mul wi wj)) d :: bordRow Q d wi xs ws
  | _, _ => []

/-- The bordered rows, each followed by `−w_i`. -/
def bordRows (Q d : ℤ) (w : List ℤ) : List (List ℤ) → List ℤ → List (List ℤ)
  | r :: rs, wi :: ws => (bordRow Q d wi r w ++ [Int.neg wi]) :: bordRows Q d w rs ws
  | _, _ => []

/-- `w` padded with zeros to length `n`. -/
def padZ (n : ℕ) (w : List ℤ) : List ℤ := w ++ List.replicate (n - w.length) 0

/-- The bordering formula for the next scaled inverse (not trusted: it is checked). -/
def bordX (Q d : ℤ) (w : List ℤ) (X : List (List ℤ)) : List (List ℤ) :=
  bordRows Q d w X w ++ [vscale (-1) w ++ [d]]

/-- **The bordering identity.** If `M X = δ I` (`M` symmetric, `δ ≠ 0`), `w = uᵀ X` and
`q = c δ − u ⬝ w`, then the matrix `X'` with blocks `(q X + w wᵀ)/δ`, `−w`, `−wᵀ`, `δ` satisfies
`M' X' = q I` for `M'` the matrix `M` bordered by `u` and the corner `c`. -/
theorem bord_identity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, M i j = M j i)
    (X : Matrix (Fin n) (Fin n) ℚ) (δ : ℚ) (hδ : δ ≠ 0) (hMX : M * X = δ • 1)
    (u w : Fin n → ℚ) (hw : ∀ j, w j = ∑ l, u l * X l j) (c q : ℚ)
    (hq : q = c * δ - ∑ l, u l * w l) (M' X' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hM1 : ∀ i j : Fin n, M' i.castSucc j.castSucc = M i j)
    (hM2 : ∀ i : Fin n, M' i.castSucc (Fin.last n) = u i)
    (hM3 : ∀ j : Fin n, M' (Fin.last n) j.castSucc = u j) (hM4 : M' (Fin.last n) (Fin.last n) = c)
    (hX1 : ∀ i j : Fin n, X' i.castSucc j.castSucc = (q * X i j + w i * w j) / δ)
    (hX2 : ∀ i : Fin n, X' i.castSucc (Fin.last n) = -w i)
    (hX3 : ∀ j : Fin n, X' (Fin.last n) j.castSucc = -w j)
    (hX4 : X' (Fin.last n) (Fin.last n) = δ) : M' * X' = q • 1 := by
  have hMt : Mᵀ = M := by ext i j; exact hM j i
  have hXt : Xᵀ = X := by
    have h1 : Xᵀ * M = δ • 1 := by
      rw [← hMt, ← Matrix.transpose_mul, hMX, Matrix.transpose_smul, Matrix.transpose_one]
    have h2 : Xᵀ * (M * X) = (Xᵀ * M) * X := (Matrix.mul_assoc _ _ _).symm
    rw [hMX, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at h2
    exact smul_right_injective _ hδ h2
  have hwX : w = X *ᵥ u := by
    funext j
    rw [hw j]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← Matrix.transpose_apply X l j, hXt]
  have hMXe : ∀ i j, ∑ l, M i l * X l j = if i = j then δ else 0 := by
    intro i j
    have := congrFun (congrFun hMX i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hMw : ∀ i, ∑ l, M i l * w l = δ * u i := by
    intro i
    have : M *ᵥ w = (M * X) *ᵥ u := by rw [hwX, Matrix.mulVec_mulVec]
    have h2 := congrFun this i
    rw [hMX, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    simpa [Matrix.mulVec, dotProduct] using h2
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.smul_apply, Matrix.one_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [hM3, hX2, hM4, hX4, ite_true, smul_eq_mul, mul_one, hq]
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith
    | cast j =>
      simp only [hM3, hX1, hM4, hX3, (Fin.castSucc_lt_last j).ne', ite_false, smul_eq_mul,
        mul_zero]
      have : ∑ l, u l * ((q * X l j + w l * w j) / δ)
          = (q * w j + (∑ l, u l * w l) * w j) / δ := by
        rw [hw j, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hw j]
        ring
      rw [this, hq]
      field_simp
      ring
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [hM1, hX2, hM2, hX4, (Fin.castSucc_lt_last i).ne, ite_false, smul_eq_mul,
        mul_zero, mul_neg, Finset.sum_neg_distrib, hMw]
      ring
    | cast j =>
      simp only [hM1, hX1, hM2, hX3, Fin.castSucc_inj, smul_eq_mul]
      have : ∑ l, M i l * ((q * X l j + w l * w j) / δ)
          = (q * (if i = j then δ else 0) + δ * u i * w j) / δ := by
        rw [← hMXe, ← hMw, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [this]
      split_ifs <;> field_simp <;> ring

/-- The test of a bordered row `r'` against the row `r` of `X` and the vector `ws`:
`d r'_j = Q r_j + w_i ws_j`, then a last entry `−w_i` (lengths must match). -/
def exRow (Q d wi : ℤ) : List ℤ → List ℤ → List ℤ → Bool
  | x' :: xs', x :: xs, wj :: ws =>
    (Int.mul d x' == Int.add (Int.mul Q x) (Int.mul wi wj)) && exRow Q d wi xs' xs ws
  | [x'], [], [] => x' == Int.neg wi
  | _, _, _ => false

theorem exRow_sound (Q d wi : ℤ) (ws r' r : List ℤ) (h : exRow Q d wi r' r ws = true) :
    (∀ j < ws.length, d * vget r' j = Q * vget r j + wi * vget ws j) ∧ vget r' ws.length = -wi := by
  induction ws generalizing r' r with
  | nil =>
    unfold exRow at h
    split at h
    · rename_i hw; cases hw
    · rename_i x' _ _ _
      simp only [beq_iff_eq] at h
      exact ⟨fun j hj => absurd hj (by simp), by simp [vget, h]; rfl⟩
    · cases h
  | cons wj ws ih =>
    unfold exRow at h
    split at h
    · rename_i x' xs' x xs wj' ws' h3
      cases h3
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1', h2'⟩ := ih xs' xs h.2
      refine ⟨fun j hj => ?_, by simpa [vget] using h2'⟩
      cases j with
      | zero => simpa [vget] using h.1
      | succ j =>
        have := h1' j (by simpa using hj)
        simpa [vget] using this
    · rename_i hw; cases hw
    · cases h

/-- The test of the bordered rows `X'` against the rows of `X` and `w` (the rest `ws` of `w`):
the rows by `exRow`, then the last row `−w, d`. -/
def exRows (Q d : ℤ) (w : List ℤ) : List (List ℤ) → List (List ℤ) → List ℤ → Bool
  | r' :: rs', r :: rs, wi :: ws => exRow Q d wi r' r w && exRows Q d w rs' rs ws
  | [r'], [], [] => r' == vscale (-1) w ++ [d]
  | _, _, _ => false

theorem exRows_sound (Q d : ℤ) (w ws : List ℤ) (X' X : List (List ℤ))
    (h : exRows Q d w X' X ws = true) :
    (∀ i < ws.length, ∀ j < w.length, d * mget X' i j = Q * mget X i j + vget ws i * vget w j)
    ∧ (∀ i < ws.length, mget X' i w.length = -vget ws i)
    ∧ X'.getD ws.length [] = vscale (-1) w ++ [d] := by
  induction ws generalizing X' X with
  | nil =>
    unfold exRows at h
    split at h
    · rename_i hw; cases hw
    · simp only [beq_iff_eq] at h
      exact ⟨fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), by simp [h]⟩
    · cases h
  | cons wi ws ih =>
    unfold exRows at h
    split at h
    · rename_i r' rs' r rs wi' ws' h3
      cases h3
      simp only [Bool.and_eq_true] at h
      obtain ⟨hr1, hr2⟩ := exRow_sound Q d wi w r' r h.1
      obtain ⟨h1, h2, h3⟩ := ih rs' rs h.2
      refine ⟨fun i hi j hj => ?_, fun i hi => ?_, by simpa using h3⟩
      · cases i with
        | zero => simpa [mget, vget] using hr1 j hj
        | succ i => simpa [mget, vget] using h1 i (by simpa using hi) j hj
      · cases i with
        | zero => simpa [mget, vget] using hr2
        | succ i => simpa [mget, vget] using h2 i (by simpa using hi)
    · rename_i hw; cases hw
    · cases h

/-- One step of the chain: the block of size `n + 1` from the state of the block of size `n`
(`pe = 2^e`, `pe2 = 4^e`). -/
def chainStep (f : ℕ → ℕ → ℤ) (a pe pe2 : ℤ) (n : ℕ) (s : CState) : Option CState :=
  match borderCount pe2 (Int.sub (Int.mul pe (f n n)) a) s (rowF f n n) with
  | none => none
  | some c =>
    let Q := borderQ pe2 (Int.sub (Int.mul pe (f n n)) a) s (rowF f n n)
    let w := padZ n (vscale pe (comb (rowF f n n) s.X))
    let X := bordX Q s.d w s.X
    if w.length == n && exRows Q s.d w X s.X w then some ⟨X, Q, c⟩ else none

/-- The chain from the block of size `n`, at most `fuel` steps; it stops at a failed step. -/
def chainFrom (f : ℕ → ℕ → ℤ) (a pe pe2 : ℤ) : ℕ → ℕ → CState → List CState
  | 0, _, _ => []
  | fuel + 1, n, s =>
    match chainStep f a pe pe2 n s with
    | some s' => s' :: chainFrom f a pe pe2 fuel (n + 1) s'
    | none => []

/-- **The chain** of the leading blocks of sizes `1, …, N` of `f` at `t = a / 2^e`: entry `n` is
the state of the block of size `n + 1` (the list stops at the first failed step). -/
def chain (f : ℕ → ℕ → ℤ) (a : ℤ) (e N : ℕ) : List CState :=
  chainFrom f a (2 ^ e) (4 ^ e) N 0 ⟨[], 1, 0⟩

theorem leadBlock_fmat (f : ℕ → ℕ → ℤ) (t : ℚ) (n : ℕ) :
    leadBlock (fmat f (n + 1) - t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ))
      = fmat f n - t • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j
  simp [leadBlock, fmat, Matrix.one_apply, Fin.castSucc_inj]

theorem cinv_zero (f : ℕ → ℕ → ℤ) (a : ℤ) (e : ℕ) : CInv f a e 0 ⟨[], 1, 0⟩ := by
  refine ⟨⟨Fin.elim0, by simp [ldlPivots], by simp [countPos]⟩, ?_, one_ne_zero⟩
  ext i
  exact i.elim0

theorem length_vscale (s : ℤ) : ∀ v : List ℤ, (vscale s v).length = v.length
  | [] => rfl
  | _ :: v => by simp [vscale, length_vscale s v]

theorem vget_append_left {u : List ℤ} (v : List ℤ) {j : ℕ} (h : j < u.length) :
    vget (u ++ v) j = vget u j := by
  simp [vget, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem vget_append_right_zero (u : List ℤ) (x : ℤ) : vget (u ++ [x]) u.length = x := by
  simp [vget]

theorem vget_padZ (n : ℕ) (w : List ℤ) (j : ℕ) : vget (padZ n w) j = vget w j := by
  unfold padZ vget
  by_cases hj : j < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (not_lt.mp hj), List.getElem?_eq_none (not_lt.mp hj)]
    simp only [List.getElem?_replicate]
    split_ifs <;> rfl

theorem length_padZ (n : ℕ) (w : List ℤ) : (padZ n w).length = max n w.length := by
  simp [padZ]; omega

/-- **One checked step of the chain**: the bordered `X'` that passes `exRows` is a scaled inverse
of the next block. -/
theorem bordStep_sound (f : ℕ → ℕ → ℤ) (a : ℤ) (e n : ℕ) (s : CState) (hs : CInv f a e n s)
    (hf : ∀ i j, i ≤ n → j ≤ n → f i j = f j i) (X' : List (List ℤ))
    (hwl : (padZ n (vscale (2 ^ e) (comb (rowF f n n) s.X))).length = n)
    (hex : exRows (borderQ (4 ^ e) (2 ^ e * f n n - a) s (rowF f n n)) s.d
      (padZ n (vscale (2 ^ e) (comb (rowF f n n) s.X))) X' s.X
      (padZ n (vscale (2 ^ e) (comb (rowF f n n) s.X))) = true) :
    (fmat f (n + 1) - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ))
        * lmat (n + 1) X'
      = ((borderQ (4 ^ e) (2 ^ e * f n n - a) s (rowF f n n) : ℤ) / 2 ^ e : ℚ) • 1 := by
  set w := padZ n (vscale (2 ^ e) (comb (rowF f n n) s.X)) with hwdef
  set Q := borderQ (4 ^ e) (2 ^ e * f n n - a) s (rowF f n n) with hQdef
  obtain ⟨-, hinv, hd⟩ := hs
  have hd' : (s.d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hpe : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨h1, h2, h3⟩ := exRows_sound Q s.d w w X' s.X hex
  rw [hwl] at h1 h2 h3
  set M : Matrix (Fin n) (Fin n) ℚ :=
    (2 : ℚ) ^ e • (fmat f n - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin n) (Fin n) ℚ)) with hMdef
  set M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    (2 : ℚ) ^ e • (fmat f (n + 1) - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ))
    with hM'def
  have hMe : ∀ i j : Fin n, M i j = 2 ^ e * f i j - if i = j then (a : ℚ) else 0 := by
    intro i j
    simp only [hMdef, Matrix.smul_apply, Matrix.sub_apply, fmat, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs
    · field_simp
    · field_simp; ring
  have hM'e : ∀ i j : Fin (n + 1), M' i j = 2 ^ e * f i j - if i = j then (a : ℚ) else 0 := by
    intro i j
    simp only [hM'def, Matrix.smul_apply, Matrix.sub_apply, fmat, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · field_simp; ring
  have hw : ∀ j : Fin n, (vget w j : ℚ) = ∑ l : Fin n, (2 ^ e * f l n : ℚ) * lmat n s.X l j := by
    intro j
    rw [hwdef, vget_padZ, vget_vscale, vget_comb, length_rowF]
    push_cast
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun l => (2 : ℚ) ^ e *
      ((vget (rowF f n n) l : ℚ) * (mget s.X l j : ℚ))) n]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [vget_rowF f l.isLt, hf n l le_rfl l.isLt.le]
    simp only [lmat, Matrix.of_apply]
    ring
  have key := bord_identity M ?_ (lmat n s.X) s.d hd' ?_ (fun i => 2 ^ e * f i n)
    (fun j => (vget w j : ℚ)) hw (2 ^ e * f n n - a) Q ?_ M' (lmat (n + 1) X')
    (fun i j => by rw [hM'e, hMe]; simp [Fin.castSucc_inj])
    (fun i => by rw [hM'e]; simp [(Fin.castSucc_lt_last i).ne])
    (fun j => by
      rw [hM'e, ite_eq_right (Fin.castSucc_lt_last j).ne', Fin.val_last, Fin.val_castSucc,
        hf n j le_rfl j.isLt.le, sub_zero])
    (by rw [hM'e]; simp)
    (fun i j => by
      simp only [lmat, Matrix.of_apply, Fin.val_castSucc]
      rw [eq_div_iff hd', mul_comm]
      exact_mod_cast h1 i i.isLt j j.isLt)
    (fun i => by
      simp only [lmat, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
      exact_mod_cast h2 i i.isLt)
    (fun j => by
      simp only [lmat, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, mget, h3]
      have hj : j.val < (vscale (-1) w).length := by rw [length_vscale, hwl]; exact j.isLt
      rw [vget_append_left _ hj, vget_vscale]
      push_cast
      ring)
    (by
      simp only [lmat, Matrix.of_apply, Fin.val_last, mget, h3]
      have hn : n = (vscale (-1) w).length := by rw [length_vscale, hwl]
      rw [hn, vget_append_right_zero])
  · rw [hM'def, Matrix.smul_mul] at key
    rw [← smul_right_injective _ hpe |>.eq_iff, key, smul_smul]
    congr 1
    field_simp
  · intro i j
    rw [hMe, hMe, hf i j i.isLt.le j.isLt.le]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [hMdef, Matrix.smul_mul, hinv, smul_smul]
    congr 1
    field_simp
  · rw [hQdef]
    unfold borderQ
    change (((2 ^ e * f n n - a) * s.d - 4 ^ e * dot (rowF f n n) (comb (rowF f n n) s.X) : ℤ)
      : ℚ) = _
    rw [dot_eq, length_rowF]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun l => ((vget (rowF f n n) l : ℤ) : ℚ)
      * ((vget (comb (rowF f n n) s.X) l : ℤ) : ℚ)) n, Finset.mul_sum, sub_right_inj]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hwdef, vget_padZ, vget_vscale, vget_rowF f l.isLt, hf n l le_rfl l.isLt.le]
    have h4 : (4 : ℚ) ^ e = (2 ^ e) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    push_cast
    rw [h4]
    ring

theorem chainStep_sound (f : ℕ → ℕ → ℤ) (a : ℤ) (e n : ℕ) (s : CState) (hs : CInv f a e n s)
    (hf : ∀ i j, i ≤ n → j ≤ n → f i j = f j i) {s' : CState}
    (h : chainStep f a (2 ^ e) (4 ^ e) n s = some s') : CInv f a e (n + 1) s' := by
  unfold chainStep at h
  split at h
  · exact absurd h (by simp)
  · rename_i c hc
    simp only at h
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    set S := fmat f (n + 1) - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    have hS : ∀ i j, S i j = S j i := by
      intro i j
      simp only [S, Matrix.sub_apply, fmat, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        eq_comm (a := i), hf i j (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)]
    have hb : ∀ i : Fin n, borderRow S i = (vget (rowF f n n) i : ℚ) := by
      intro i
      simp [S, borderRow, fmat, vget_rowF f i.isLt, (Fin.castSucc_lt_last i).ne']
    have hcorner : S (Fin.last n) (Fin.last n) = (f n n : ℚ) - (a : ℚ) / 2 ^ e := by
      simp [S, fmat]
    have hc' : borderCount (4 ^ e) (2 ^ e * f n n - a) s (rowF f n n) = some c := hc
    obtain ⟨p, hp, hcnt⟩ := ldlPivots_of_borderCount f a e n s hs S hS (leadBlock_fmat f _ n)
      (rowF f n n) (by simp [length_rowF]) hb (f n n) hcorner hc'
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    refine ⟨⟨p, hp, hcnt⟩, bordStep_sound f a e n s hs hf _ hv.1 hv.2, ?_⟩
    intro hQ
    have : izero (borderQ (4 ^ e) (2 ^ e * f n n - a) s (rowF f n n)) = true := (izero_iff _).mpr hQ
    simp only [borderCount, this, ite_true] at hc'
    cases hc'

theorem chainFrom_sound (f : ℕ → ℕ → ℤ) (a : ℤ) (e : ℕ) :
    ∀ (fuel n : ℕ) (s : CState), CInv f a e n s →
    (∀ i j, i < n + fuel → j < n + fuel → f i j = f j i) →
    ∀ (i : ℕ) (st : CState), (chainFrom f a (2 ^ e) (4 ^ e) fuel n s)[i]? = some st →
      CInv f a e (n + i + 1) st
  | 0, _, _, _, _, i, st, h => by simp [chainFrom] at h
  | fuel + 1, n, s, hs, hf, i, st, h => by
    unfold chainFrom at h
    split at h
    · rename_i s' hs'
      have h1 := chainStep_sound f a e n s hs (fun i j hi hj => hf i j (by omega) (by omega)) hs'
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simpa using h1
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        have := chainFrom_sound f a e fuel (n + 1) s' h1
          (fun i j hi hj => hf i j (by omega) (by omega)) i st h
        rwa [show n + 1 + i + 1 = n + (i + 1) + 1 by omega] at this
    · simp at h

/-- **Soundness of the chain.** -/
theorem chain_sound (f : ℕ → ℕ → ℤ) (a : ℤ) (e N : ℕ)
    (hf : ∀ i j, i < N → j < N → f i j = f j i) {m : ℕ} {st : CState}
    (h : (chain f a e N)[m]? = some st) : CInv f a e (m + 1) st := by
  have := chainFrom_sound f a e N 0 _ (cinv_zero f a e) (by simpa using hf) m st h
  simpa using this

/-! ### The matrices of the search -/

/-- The entries of a `12 × 12` matrix as a function on `ℕ` (indices taken mod `12`). -/
def ent (P : M12) (i j : ℕ) : ℤ :=
  P ⟨i % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨j % 12, Nat.mod_lt _ (by norm_num)⟩

theorem extZ_symm (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ)
    (hP : ∀ i j : Fin 12, i.val < kk.val → j.val < kk.val → P i j = P j i) (i j : Fin 12) :
    extZ P kk r i j = extZ P kk r j i := by
  simp only [extZ, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 <;>
    first | rfl | exact hP _ _ h1.1 h1.2 | (simp only [Fin.ext_iff] at *; omega)

/-- **The count of a discard block from the chain of its parent.** The block of the search with
the first `m + 1` indices of `P` and the added row `ρ` has `countAbove … (a / 2^e) = some r` when
the chain state `st` of the leading block of size `m + 1` of `P` is correct and `borderCount`
returns `r`. -/
theorem countAbove_of_borderCount (P : M12) (kk : Fin 12) {m : ℕ} (hm : m < kk.val)
    (ρ : List ℤ) (hρ : ρ.length = m + 1) (a : ℤ) (e : ℕ) {st : CState}
    (hP : ∀ i j : Fin 12, i.val < kk.val → j.val < kk.val → P i j = P j i)
    (hst : CInv (ent P) a e (m + 1) st) {r : ℕ}
    (h : borderCount (4 ^ e) (2 ^ e * 2 - a) st ρ = some r) :
    countAbove (blockZ (extZ P kk (vecOfList ρ)) (pre m kk)) ((a : ℚ) / 2 ^ e) = some r := by
  set S := ratZ (blockZ (extZ P kk (vecOfList ρ)) (pre m kk))
    - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ) with hSdef
  have hkk : ∀ x : ℕ, x ≤ m → (⟨x % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12).val < kk.val :=
    fun x hx => by simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hpre : ∀ x : Fin (m + 1),
      pre m kk (Fin.castSucc x) = ⟨x.val % 12, Nat.mod_lt _ (by norm_num)⟩ :=
    fun x => by simp [pre, Nat.lt_succ_iff.mp x.isLt]
  have hlast : pre m kk (Fin.last (m + 1)) = kk := by simp [pre]
  have hS : ∀ i j, S i j = S j i := by
    intro i j
    simp only [hSdef, Matrix.sub_apply, ratZ, Matrix.map_apply, blockZ, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, eq_comm (a := i)]
    congr 2
    exact extZ_symm P kk _ hP _ _
  have hlead : leadBlock S = fmat (ent P) (m + 1)
      - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) := by
    ext i j
    simp only [leadBlock, hSdef, Matrix.submatrix_apply, Matrix.sub_apply, ratZ, Matrix.map_apply,
      blockZ, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Fin.castSucc_inj, fmat, hpre]
    simp only [extZ, Matrix.of_apply, hkk i (Nat.lt_succ_iff.mp i.isLt),
      hkk j (Nat.lt_succ_iff.mp j.isLt), and_self, ite_true, ent]
  have hb : ∀ i : Fin (m + 1), borderRow S i = (vget ρ i : ℚ) := by
    intro i
    simp only [borderRow, hSdef, Matrix.sub_apply, ratZ, Matrix.map_apply, blockZ, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, hpre, hlast]
    have hi : i.val % 12 = i.val := Nat.mod_eq_of_lt (by omega)
    have hne : Fin.last (m + 1) ≠ Fin.castSucc i := (Fin.castSucc_lt_last i).ne'
    have hik : i.val < kk.val := by omega
    simp only [hne, ite_false, extZ, Matrix.of_apply, lt_irrefl, false_and, true_and,
      vecOfList, vget, hi, hik, ite_true, smul_zero, sub_zero]
  have hc : S (Fin.last (m + 1)) (Fin.last (m + 1)) = ((2 : ℤ) : ℚ) - (a : ℚ) / 2 ^ e := by
    simp [hSdef, ratZ, blockZ, hlast, extZ]
  obtain ⟨p, hp, hcnt⟩ := ldlPivots_of_borderCount (ent P) a e (m + 1) st hst S hS hlead ρ
    (by omega) hb 2 hc h
  unfold countAbove
  rw [← hSdef, hp, Option.map_some]
  exact congrArg some hcnt

/-! ### Enclosures from a list of ends -/

/-- A resolved end of an enclosure: the index `l`, `true` for an upper end, and the threshold. -/
abbrev REnd := ℕ × Bool × ℚ

/-- The first end of index `l`. -/
def lookEnd : List REnd → ℕ → Option (Bool × ℚ)
  | [], _ => none
  | x :: xs, l => if x.1 = l then some x.2 else lookEnd xs l

/-- The side condition of an end that enters `rawLow`: a lower end at `l ≥ 4` above `0`, or an
upper end below `0`. -/
def sideOK (x : REnd) : Bool :=
  if x.2.1 then decide (x.2.2 < 0) else decide (4 ≤ x.1) && decide (0 < x.2.2)

/-- The shape of a list of ends: indices increasing from `j` and below `n`, sides as `sideOK`. -/
def endsOK (n : ℕ) : ℕ → List REnd → Bool
  | _, [] => true
  | j, x :: xs => decide (j ≤ x.1) && decide (x.1 < n) && sideOK x && endsOK n (x.1 + 1) xs

/-- The sum of the squares of the thresholds. -/
def sumSq (ends : List REnd) : ℚ := (ends.map fun x => x.2.2 ^ 2).sum

/-- The lower ends: listed, or `−g`. -/
def loF {n : ℕ} (g : ℚ) (ends : List REnd) (l : Fin n) : ℚ :=
  match lookEnd ends l with
  | some (false, t) => t
  | _ => -g

/-- The upper ends: listed, or `g`. -/
def hiF {n : ℕ} (g : ℚ) (ends : List REnd) (l : Fin n) : ℚ :=
  match lookEnd ends l with
  | some (true, t) => t
  | _ => g

theorem lookEnd_mem : ∀ (ends : List REnd) (l : ℕ) (b : Bool) (t : ℚ),
    lookEnd ends l = some (b, t) → (l, b, t) ∈ ends
  | [], _, _, _, h => by simp [lookEnd] at h
  | x :: xs, l, b, t, h => by
    unfold lookEnd at h
    split_ifs at h with hx
    · obtain ⟨l', b', t'⟩ := x
      have h' := Option.some.inj h
      simp only [Prod.mk.injEq] at h' hx
      obtain ⟨rfl, rfl⟩ := h'
      subst hx
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookEnd_mem xs l b t h)

theorem endsOK_mem {n : ℕ} : ∀ (j : ℕ) (ends : List REnd), endsOK n j ends = true →
    ∀ x ∈ ends, j ≤ x.1 ∧ x.1 < n ∧ sideOK x = true
  | _, [], _, x, hx => by simp at hx
  | j, y :: ys, h, x, hx => by
    simp only [endsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · have := endsOK_mem (y.1 + 1) ys h.2 x hx
      exact ⟨by omega, this.2⟩

theorem lookEnd_none {n : ℕ} (j : ℕ) (ends : List REnd) (h : endsOK n j ends = true) (l : ℕ)
    (hl : l < j) : lookEnd ends l = none := by
  induction ends generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [endsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lookEnd]
    have : ¬ x.1 = l := by omega
    simp only [this, ite_false]
    exact ih (x.1 + 1) h.2 (by omega)

/-- The term of `rawLow` at an index without a listed end, or with one. -/
def termOf (ends : List REnd) (l : ℕ) : ℚ :=
  match lookEnd ends l with
  | some (_, t) => t ^ 2
  | none => 0

theorem rawTerm_loF_hiF {n : ℕ} {g : ℚ} (hg : 0 ≤ g) (j : ℕ) (ends : List REnd)
    (h : endsOK n j ends = true) (l : Fin n) :
    rawTerm l.val (loF g ends l) (hiF g ends l) = termOf ends l := by
  unfold loF hiF termOf
  rcases hlk : lookEnd ends l with _ | ⟨b, t⟩
  · simp only [rawTerm]
    split_ifs <;> first | rfl | linarith
  · have hs := (endsOK_mem j ends h _ (lookEnd_mem ends l b t hlk)).2.2
    cases b
    · simp only [sideOK, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [rawTerm, hs.1, ite_true, hs.2]
    · simp only [sideOK, ite_true, decide_eq_true_eq] at hs
      simp only [rawTerm]
      split_ifs <;> first | rfl | linarith

theorem sum_termOf {n : ℕ} : ∀ (j : ℕ) (ends : List REnd), endsOK n j ends = true →
    ∑ l : Fin n, termOf ends l = sumSq ends
  | _, [], _ => by simp [termOf, lookEnd, sumSq]
  | j, x :: xs, h => by
    have h' := h
    simp only [endsOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    have ih := sum_termOf (x.1 + 1) xs h'.2
    have hx : ∀ l : ℕ, termOf (x :: xs) l = (if x.1 = l then x.2.2 ^ 2 else 0) + termOf xs l := by
      intro l
      unfold termOf
      simp only [lookEnd]
      split_ifs with hl
      · rw [lookEnd_none (x.1 + 1) xs h'.2 l (by omega)]; simp
      · simp
    simp only [hx, Finset.sum_add_distrib, ih, sumSq, List.map_cons, List.sum_cons]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun l => if x.1 = l then x.2.2 ^ 2 else 0) n,
      Finset.sum_ite_eq]
    simp [h'.1.1.2]

/-- **`rawLow` of listed ends** is the sum of their squares. -/
theorem rawLow_loF_hiF {n : ℕ} {g : ℚ} (hg : 0 ≤ g) (ends : List REnd)
    (h : endsOK n 0 ends = true) :
    rawLow (loF (n := n) g ends) (hiF g ends) = sumSq ends := by
  unfold rawLow
  simp only [rawTerm_loF_hiF hg 0 ends h]
  exact sum_termOf 0 ends h

/-- A certified end: the count above its threshold exists and puts the eigenvalue on its side. -/
def EndCert {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (x : REnd) : Prop :=
  ∃ c, countAbove T x.2.2 = some c ∧ (if x.2.1 then c ≤ x.1 else x.1 < c)

/-- **Enclosures from certified ends**: listed ends certified by counts, the others from the
Gershgorin bound `rowBound T`. -/
theorem eigEncl_of_ends {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (hsym : ∀ i j, T i j = T j i)
    (ends : List REnd) (hcert : ∀ x ∈ ends, EndCert T x) :
    EigEncl T (loF (rowBound T : ℚ) ends) (hiF (rowBound T : ℚ) ends) := by
  refine eigEncl_of_enclCheck ?_
  have hT : Tᵀ = T := by ext i j; exact hsym j i
  simp only [enclCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hT, fun l => ⟨?_, ?_⟩⟩
  · unfold lowerEndOK loF
    rcases hlk : lookEnd ends l with _ | ⟨_ | _, t⟩
    all_goals simp
    obtain ⟨c, hc, hlc⟩ := hcert _ (lookEnd_mem ends l false t hlk)
    simp only [Bool.false_eq_true, ite_false] at hlc
    simp [hc, hlc]
  · unfold upperEndOK hiF
    rcases hlk : lookEnd ends l with _ | ⟨_ | _, t⟩
    all_goals simp
    obtain ⟨c, hc, hlc⟩ := hcert _ (lookEnd_mem ends l true t hlk)
    simp only [ite_true] at hlc
    simp [hc, hlc]

/-- `2𝒟(T) > b` from certified ends whose squared thresholds sum past `b`. -/
theorem rawPhiGt_of_ends {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (hsym : ∀ i j, T i j = T j i)
    (ends : List REnd) (hends : endsOK n 0 ends = true) (hcert : ∀ x ∈ ends, EndCert T x)
    {b : ℚ} (hb : b < sumSq ends) : RawPhiGt T b :=
  ⟨_, _, eigEncl_of_ends T hsym ends hcert,
    by rw [rawLow_loF_hiF (Nat.cast_nonneg _) ends hends]; exact hb⟩

/-! ### The fast discard test -/

/-- A chain of a parent at the threshold `a / 2^e`, with its threshold. -/
abbrev GChain := ℤ × ℕ × List CState

/-- The chains of the parent `P` of level `K` at the thresholds of a grid. -/
def gridChains (P : M12) (K : ℕ) (grid : List (ℤ × ℕ)) : List GChain :=
  grid.map fun x => (x.1, x.2, chain (ent P) x.1 x.2 K)

/-- An end as the certificate gives it: the index `l`, `true` for an upper end, and the position
of its threshold in the grid. -/
abbrev CEnd := ℕ × Bool × ℕ

/-- The test of an end of the block with the first `m + 1` indices of the parent and the added
row `ρ`, from the grid chains `G`. -/
def endChk (G : List GChain) (m : ℕ) (ρ : List ℤ) (x : CEnd) : Bool :=
  match G[x.2.2]? with
  | some (a, e, ch) =>
    match ch[m]? with
    | some st =>
      match borderCount (4 ^ e) (2 ^ e * 2 - a) st ρ with
      | some c => if x.2.1 then decide (c ≤ x.1) else decide (x.1 < c)
      | none => false
    | none => false
  | none => false

/-- The threshold of an end. -/
def resolve (G : List GChain) (x : CEnd) : REnd :=
  match G[x.2.2]? with
  | some (a, e, _) => (x.1, x.2.1, (a : ℚ) / 2 ^ e)
  | none => (x.1, x.2.1, 0)

/-- **The fast discard test** of the block with the first `m + 1` indices of the parent and the
added row `ρ`: every end passes `endChk`, the ends have the shape `endsOK`, and the squares of
their thresholds sum past `b`. -/
def discFast (G : List GChain) (m : ℕ) (ρ : List ℤ) (ends : List CEnd) (b : ℚ) : Bool :=
  ends.all (endChk G m ρ) && endsOK (m + 2) 0 (ends.map (resolve G))
    && decide (b < sumSq (ends.map (resolve G)))

theorem ent_symm (P : M12) (kk : Fin 12)
    (hP : ∀ i j : Fin 12, i.val < kk.val → j.val < kk.val → P i j = P j i) :
    ∀ i j, i < kk.val → j < kk.val → ent P i j = ent P j i := by
  intro i j hi hj
  unfold ent
  exact hP _ _ (by simp only; rw [Nat.mod_eq_of_lt (by omega)]; exact hi)
    (by simp only; rw [Nat.mod_eq_of_lt (by omega)]; exact hj)

theorem blockZ_extZ_symm (P : M12) (kk : Fin 12) (r : Fin 12 → ℤ) {n : ℕ} (σ : Fin n → Fin 12)
    (hP : ∀ i j : Fin 12, i.val < kk.val → j.val < kk.val → P i j = P j i) (i j : Fin n) :
    blockZ (extZ P kk r) σ i j = blockZ (extZ P kk r) σ j i :=
  extZ_symm P kk r hP _ _

theorem endCert_of_endChk (P : M12) (kk : Fin 12) {m : ℕ} (hm : m < kk.val)
    (ρ : List ℤ) (hρ : ρ.length = m + 1)
    (hP : ∀ i j : Fin 12, i.val < kk.val → j.val < kk.val → P i j = P j i)
    (grid : List (ℤ × ℕ)) (x : CEnd) (h : endChk (gridChains P kk.val grid) m ρ x = true) :
    EndCert (blockZ (extZ P kk (vecOfList ρ)) (pre m kk))
      (resolve (gridChains P kk.val grid) x) := by
  unfold endChk at h
  unfold resolve
  rcases hg : (gridChains P kk.val grid)[x.2.2]? with _ | ⟨a, e, ch⟩
  · rw [hg] at h; cases h
  rw [hg] at h
  simp only at h ⊢
  have hch : ch = chain (ent P) a e kk.val := by
    unfold gridChains at hg
    rw [List.getElem?_map] at hg
    rcases hx : grid[x.2.2]? with _ | ⟨a', e'⟩
    · rw [hx] at hg; cases hg
    · rw [hx] at hg
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl, rfl⟩ := hg
      rfl
  subst hch
  rcases hs : (chain (ent P) a e kk.val)[m]? with _ | st
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  rcases hb : borderCount (4 ^ e) (2 ^ e * 2 - a) st ρ with _ | c
  · rw [hb] at h; cases h
  rw [hb] at h
  simp only at h
  have hinv := chain_sound (ent P) a e kk.val (ent_symm P kk hP) hs
  refine ⟨c, countAbove_of_borderCount P kk hm ρ hρ a e hP hinv hb, ?_⟩
  cases hx2 : x.2.1 <;> simp only [hx2, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;>
    exact of_decide_eq_true h

/-- **Soundness of the fast discard test.** -/
theorem rawPhiGt_of_discFast (P : M12) (kk : Fin 12) {m : ℕ} (hm : m < kk.val)
    (ρ : List ℤ) (hρ : ρ.length = m + 1)
    (hP : ∀ i j : Fin 12, i.val < kk.val → j.val < kk.val → P i j = P j i)
    (grid : List (ℤ × ℕ)) (ends : List CEnd) (b : ℚ)
    (h : discFast (gridChains P kk.val grid) m ρ ends b = true) :
    RawPhiGt (blockZ (extZ P kk (vecOfList ρ)) (pre m kk)) b := by
  simp only [discFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hall, hshape⟩, hb⟩ := h
  refine rawPhiGt_of_ends _ (blockZ_extZ_symm P kk _ _ hP) _ hshape ?_ hb
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact endCert_of_endChk P kk hm ρ hρ hP grid y (hall y hy)

/-! ### The fast Lagrangian test -/

theorem countAbove_of_cinv {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ i j : Fin n, T i j = f i j) (a : ℤ) (e : ℕ) {st : CState} (h : CInv f a e n st) :
    countAbove T ((a : ℚ) / 2 ^ e) = some st.cnt := by
  obtain ⟨⟨p, hp, hc⟩, -, -⟩ := h
  have hT : ratZ T = fmat f n := by ext i j; simp [ratZ, fmat, hf]
  unfold countAbove
  rw [hT, hp, Option.map_some]
  exact congrArg some hc

/-- The entries of `T = 2^q U − y` on the first `n` indices. -/
def lagF (q : ℕ) (U : M12) (y : List (List ℤ)) (i j : ℕ) : ℤ := 2 ^ q * ent U i j - mget y i j

/-- The chains of `T = 2^q U − y` at the thresholds of a grid. -/
def lagChains (n q : ℕ) (U : M12) (y : List (List ℤ)) (grid : List (ℤ × ℕ)) : List GChain :=
  grid.map fun x => (x.1, x.2, chain (lagF q U y) x.1 x.2 n)

/-- The test of an end of `T` (of size `m + 1`) from the chains of `T`. -/
def lagEndChk (G : List GChain) (m : ℕ) (x : CEnd) : Bool :=
  match G[x.2.2]? with
  | some (_, _, ch) =>
    match ch[m]? with
    | some st => if x.2.1 then decide (st.cnt ≤ x.1) else decide (x.1 < st.cnt)
    | none => false
  | none => false

/-- A Lagrangian certificate: the rows of `y`, the thresholds and the ends. -/
structure LagFast where
  /-- The rows of `y`. -/
  y : List (List ℤ)
  /-- The thresholds `(a, e)` for `a / 2^e`. -/
  grid : List (ℤ × ℕ)
  /-- The ends. -/
  ends : List CEnd

/-- **The fast Lagrangian test** of `LagGt (blockZ U (lev (m + 1))) b` at the exponent `q`. -/
def lagFast (m q : ℕ) (b : ℚ) (U : M12) (c : LagFast) : Bool :=
  let n := m + 1
  let G := lagChains n q U c.y c.grid
  let E := c.ends.map (resolve G)
  decide ((sqOfLists n c.y)ᵀ = sqOfLists n c.y)
    && c.ends.all (lagEndChk G m) && endsOK n 0 E
    && decide (b < sumSq E / (2 * 4 ^ (q + 1))
        + (∑ i, ∑ j, if i = j ∨ sqOfLists n c.y i j = 0 then 0
            else (sqOfLists n c.y i j : ℚ) * ((blockZ U (lev n) i j : ℚ) / 2
              - endB (blockZ U (lev n) i j) (sqOfLists n c.y i j))) / (2 * 2 ^ q)
        - (∑ i, ∑ j, (sqOfLists n c.y i j : ℚ) ^ 2) / (8 * 4 ^ q))

/-- **Soundness of the fast Lagrangian test.** -/
theorem lagGt_of_lagFast {m q : ℕ} {b : ℚ} {U : M12} {c : LagFast} (hm : m < 12)
    (hU : ∀ i j : Fin 12, i.val ≤ m → j.val ≤ m → U i j = U j i)
    (h : lagFast m q b U c = true) : LagGt (blockZ U (lev (m + 1))) b := by
  simp only [lagFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hy, hall⟩, hshape⟩, hb⟩ := h
  set n := m + 1
  set G := lagChains n q U c.y c.grid with hG
  set T : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => 2 ^ q * blockZ U (lev n) i j - sqOfLists n c.y i j with hT
  have hysym : ∀ i j, sqOfLists n c.y i j = sqOfLists n c.y j i :=
    fun i j => (congrFun (congrFun hy i) j).symm
  have hTf : ∀ i j : Fin n, T i j = lagF q U c.y i j := fun i j => rfl
  have hfsym : ∀ i j, i < n → j < n → lagF q U c.y i j = lagF q U c.y j i := by
    intro i j hi hj
    have := hysym ⟨i, hi⟩ ⟨j, hj⟩
    simp only [lagF, ent, mget, vget, sqOfLists, Matrix.of_apply] at this ⊢
    rw [this, hU _ _ (by simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
  have hTsym : ∀ i j, T i j = T j i := fun i j => by
    rw [hTf, hTf]; exact hfsym _ _ i.isLt j.isLt
  have hcert : ∀ x ∈ c.ends.map (resolve G), EndCert T x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have h1 := hall z hz
    unfold lagEndChk at h1
    unfold resolve
    rcases hg : G[z.2.2]? with _ | ⟨a, e, ch⟩
    · rw [hg] at h1; cases h1
    rw [hg] at h1
    simp only at h1 ⊢
    have hch : ch = chain (lagF q U c.y) a e n := by
      rw [hG] at hg
      unfold lagChains at hg
      rw [List.getElem?_map] at hg
      rcases hx : c.grid[z.2.2]? with _ | ⟨a', e'⟩
      · rw [hx] at hg; cases hg
      · rw [hx] at hg
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl, rfl⟩ := hg
        rfl
    subst hch
    rcases hs : (chain (lagF q U c.y) a e n)[m]? with _ | st
    · rw [hs] at h1; cases h1
    rw [hs] at h1
    simp only at h1
    have hinv := chain_sound (lagF q U c.y) a e n hfsym hs
    refine ⟨st.cnt, countAbove_of_cinv T _ hTf a e hinv, ?_⟩
    cases hx2 : z.2.1 <;> simp only [hx2, ite_true, ite_false, Bool.false_eq_true] at h1 ⊢ <;>
      exact of_decide_eq_true h1
  refine ⟨q, sqOfLists n c.y, _, _, hysym, eigEncl_of_ends T hTsym _ hcert, ?_⟩
  rw [rawLow_loF_hiF (Nat.cast_nonneg _) _ hshape]
  exact hb

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
