/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.PsdData
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.FileData

/-!
# Positive semidefinite forms of a file table

The bridge (`markedData_of`) asks for `Q_k` on all labels (`FormData.Qfull`) and for each
`F_{α,r,k}` on its index set (`FormData.Fm`) to be positive semidefinite. In a `FileTab` both are
read from a list of rows `S` at some indices (`lab`, `idx ∘ key`), so it suffices that the matrix
`(ent S i j)_{i,j<m+1}` is, where `m` bounds the shape of `S` (its last row and column are zero),
and that one is certified by a congruence (`congOK`, `PsdData.lean`): every matrix
`(ent S (f a) (f b))_{a,b}` is a principal submatrix of it.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs

open Matrix D4Packing.MarkedBridge

/-- The rows `S`, read as an `m × m` integer matrix. -/
def entM (m : ℕ) (S : List (List ℤ)) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => ent S i j

/-- `S` has at most `m` rows, each of length at most `m`. -/
def shapeOK (m : ℕ) (S : List (List ℤ)) : Bool :=
  decide (S.length ≤ m) && S.all fun r => decide (r.length ≤ m)

theorem ent_min {m : ℕ} {S : List (List ℤ)} (hs : shapeOK m S = true) (i j : ℕ) :
    ent S i j = ent S (min i m) (min j m) := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨hl, hr⟩ := hs
  have hrow : ∀ i j, m ≤ j → ent S i j = 0 := fun i j hj => by
    unfold ent
    rcases Nat.lt_or_ge i S.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_default]
      exact le_trans (hr _ (List.getElem_mem hi)) hj
    · rw [List.getD_eq_default _ _ hi]; rfl
  have hcol : ∀ i j, m ≤ i → ent S i j = 0 := fun i j hi => by
    unfold ent
    rw [List.getD_eq_default _ _ (le_trans hl hi)]; rfl
  rcases Nat.lt_or_ge i m with hi | hi <;> rcases Nat.lt_or_ge j m with hj | hj
  · rw [min_eq_left hi.le, min_eq_left hj.le]
  · rw [hrow _ _ hj, hrow _ _ (by omega)]
  · rw [hcol _ _ hi, hcol _ _ (by omega)]
  · rw [hcol _ _ hi, hcol _ _ (by omega)]

/-- **Every matrix read from rows `S` is positive semidefinite**, from a congruence certificate
of `S` padded by one zero row and column. -/
theorem psd_ent {ι : Type*} {m : ℕ} {S : List (List ℤ)} {PL : List ℤ}
    (hs : shapeOK m S = true) (h : congOK (matOf (m + 1) PL) (entM (m + 1) S) = true)
    (f : ι → ℕ) : (Matrix.of fun a b => (ent S (f a) (f b) : ℝ)).PosSemidef := by
  have h0 := (posSemidef_of_congOK h).submatrix
    (fun a => (⟨min (f a) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)))
  convert h0 using 1
  ext a b
  simp [entM, ← ent_min hs]

theorem lt_zero_all {P : ℕ → Prop} : ∀ k < 0, P k := fun _ h => absurd h (Nat.not_lt_zero _)

theorem lt_succ_all {P : ℕ → Prop} {n : ℕ} (h : ∀ k < n, P k) (hn : P n) : ∀ k < n + 1, P k :=
  fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h k) fun e => e ▸ hn

namespace Ordinary.FileTab

variable {c : ℕ} (T : FileTab c)

/-- **`Q_k` of a file table is positive semidefinite** on all labels. -/
theorem qfull_psd {k m : ℕ} {PL : List ℤ} (hs : shapeOK m (T.Q.getD (k - 1) []) = true)
    (h : congOK (matOf (m + 1) PL) (entM (m + 1) (T.Q.getD (k - 1) [])) = true) :
    (T.fd.Qfull k).PosSemidef :=
  psd_ent hs h FileTab.lab

/-- **`F_{α,r,k}` of a file table is positive semidefinite** on its index set. -/
theorem fm_psd {α : Fin 2} {r : Fin c} {k m : ℕ} {PL : List ℤ}
    (hs : shapeOK m (T.mat α r k) = true)
    (h : congOK (matOf (m + 1) PL) (entM (m + 1) (T.mat α r k)) = true) :
    (T.fd.Fm α r k).PosSemidef :=
  psd_ent hs h fun i => T.idx α r k (FormData.key i)

end Ordinary.FileTab

end D4Packing.CasePairs
