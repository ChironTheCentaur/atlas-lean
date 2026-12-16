/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.EnclosureCheck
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
    · have h1 : ipos Q = false := by cases h' : ipos Q; rfl; exact absurd (hq.mp h') (by omega)
      have h2 : ipos s.d = false := by cases h' : ipos s.d; rfl; exact absurd (hdd.mp h') (by omega)
      rw [h1, h2]
      simp only [iff_true]
      exact div_pos_of_neg_of_neg (by exact_mod_cast hq0) (by exact_mod_cast hd0)
    · have h1 : ipos Q = false := by cases h' : ipos Q; rfl; exact absurd (hq.mp h') (by omega)
      rw [h1, (hdd.mpr hd0)]
      simp only [Bool.false_eq_true, iff_false, not_lt]
      exact (div_neg_of_neg_of_pos (by exact_mod_cast hq0) (by exact_mod_cast hd0)).le
    · have h2 : ipos s.d = false := by cases h' : ipos s.d; rfl; exact absurd (hdd.mp h') (by omega)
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

/-- The bordering formula for the next scaled inverse (not trusted: it is checked). -/
def bordX (Q d : ℤ) (w : List ℤ) (X : List (List ℤ)) : List (List ℤ) :=
  bordRows Q d w X w ++ [vscale (-1) w ++ [d]]

/-- The test of row `i` of `(2^e A − a I) X = Q I` from index `j` on, `N` entries: `r` is the
combination of the rows of `X` by row `i` of `A`, `x` is row `i` of `X`. -/
def rowChk (pe a Q : ℤ) (i : ℕ) : ℕ → ℕ → List ℤ → List ℤ → Bool
  | 0, _, _, _ => true
  | N + 1, j, r, x =>
    (Int.sub (Int.mul pe (vget r 0)) (Int.mul a (vget x 0)) == if i == j then Q else 0)
      && rowChk pe a Q i N (j + 1) r.tail x.tail

theorem vget_tail (v : List ℤ) (l : ℕ) : vget v.tail l = vget v (l + 1) := by
  cases v <;> simp [vget]

theorem rowChk_sound (pe a Q : ℤ) (i : ℕ) : ∀ (N j : ℕ) (r x : List ℤ),
    rowChk pe a Q i N j r x = true → ∀ l < N,
      pe * vget r l - a * vget x l = if i = j + l then Q else 0
  | 0, _, _, _, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | N + 1, j, r, x, h, l, hl => by
    simp only [rowChk, Bool.and_eq_true, beq_iff_eq] at h
    cases l with
    | zero =>
      have := h.1
      simp only [Nat.add_zero] at this ⊢
      rw [← this]
      simp
      rfl
    | succ l =>
      have := rowChk_sound pe a Q i N (j + 1) r.tail x.tail h.2 l (by omega)
      rw [vget_tail, vget_tail, show j + 1 + l = j + (l + 1) by omega] at this
      exact this

/-- **The check** `(2^e A_N − a I) X = Q I` for the leading block of size `N` of `f`. -/
def verAll (f : ℕ → ℕ → ℤ) (a pe Q : ℤ) (X : List (List ℤ)) (N : ℕ) : Bool :=
  (List.range N).all fun i => rowChk pe a Q i N 0 (comb (rowF f i N) X) (X.getD i [])

theorem verAll_sound (f : ℕ → ℕ → ℤ) (a : ℤ) (e : ℕ) (Q : ℤ) (X : List (List ℤ)) (N : ℕ)
    (h : verAll f a (2 ^ e) Q X N = true) :
    (fmat f N - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin N) (Fin N) ℚ)) * lmat N X
      = ((Q : ℚ) / 2 ^ e) • 1 := by
  have he : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  ext i j
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have hij := rowChk_sound _ _ _ _ _ _ _ _ hi j.val j.isLt
  rw [vget_comb, length_rowF, Nat.zero_add] at hij
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, fmat, lmat,
    Matrix.of_apply, smul_eq_mul, Fin.ext_iff]
  rw [Fin.sum_univ_eq_sum_range (fun l => (f i l : ℚ) * (mget X l j : ℚ)) N]
  change _ - _ * (mget X i j : ℚ) = _ at *
  have hsum : ∑ l ∈ range N, vget (rowF f i N) l * mget X l j = ∑ l ∈ range N, f i l * mget X l j :=
    Finset.sum_congr rfl fun l hl => by rw [vget_rowF f (Finset.mem_range.mp hl)]
  rw [hsum] at hij
  have hq : ((2 ^ e * ∑ l ∈ range N, f i l * mget X l j - a * mget X i j : ℤ) : ℚ)
      = ((if (i : ℕ) = j then Q else 0 : ℤ) : ℚ) := congrArg (Int.cast) hij
  push_cast at hq
  split_ifs at hq ⊢ with h'
  · rw [mul_one]
    field_simp
    linear_combination hq
  · rw [mul_zero]
    field_simp
    linear_combination hq

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
