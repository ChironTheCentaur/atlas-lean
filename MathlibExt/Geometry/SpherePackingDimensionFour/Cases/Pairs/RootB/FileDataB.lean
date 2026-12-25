/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.PsdTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.FExRootB

/-!
# The fields `augdeg` and `extra` of a deposit file

The certificates of `checker/marked/fixed_steps/pair_28_20_n22_m5.py` (`ladders/N22/m5.json`,
`pairs/28-20/m6.json`, `m7.json`, `m8.json`) have, besides the fields of the base form (a
`FileTab`), the fields `augdeg` and `extra` of `lem:root(b)`:

* `augdeg[r] = [D′[r,0], …, D′[r,c−1], D′[r,*]]`: the degrees of the blocks of the classes and of
  the further block, for the root classes `r` (one entry each);
* `extra[r][k]`: the symmetric integer matrix `F′_{r,k}`, indexed by the anchor coordinate
  (`k = 0` only), then the powers `1, x, …, x^{D′−k}` of the blocks of the classes in order, then
  those of the further block (a block with `D′ < k` is empty).

The further block is that of the marked point of the class `fcls` (`1` in the deposit); the further
blocks of the other classes are empty. `rb` reads them as a `RootBData`: the further block of
`fcls` has the powers of the block of `fcls` (`D′[r,*] ≤ D′[r,fcls]`, checked by `augOK`), the
entries past `D′[r,*]` being zero. An entry with no place in the file is read as an entry of the
row `(extra[r][k]).length`, which is zero; so every `F′_{r,k}` is a principal submatrix of the
file's matrix padded by one zero row and column, and positive semidefinite when that one is
(`fbm_psd`).

`scripts/jaswal_rootb/check_rows.py` checks, on the four files, that the rows built from this
reading by `G1R`, `G2R`, `G3R` equal the deposit checker's `extra_rows` as polynomials.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.RootB

open D4Packing.MarkedBridge D4Packing.CasePairs D4Packing.CasePairs.RootB

/-- The fields `augdeg` and `extra` of a file with `c` classes. -/
structure ExtraTab (c : ℕ) where
  /-- The class with the further block. -/
  fcls : ℕ
  /-- `augdeg`, one entry per root class: `c + 1` degrees. -/
  aug : List (List ℤ)
  /-- `extra[r][k]`. -/
  ext : List (List (List (List ℤ)))

namespace ExtraTab

variable {c : ℕ} (T : ExtraTab c)

/-- The degree of the slot `s` (`s < c` a class, `s = c` the further block) of root class `r`
(`-1` outside the table). -/
def augOf (r s : ℕ) : ℤ := (T.aug.getD r []).getD s (-1)

/-- The length of the slot `s` of `F′_{r,k}`. -/
def slen (r k s : ℕ) : ℕ := D4Packing.Engine.blen (T.augOf r s) k

/-- The first index of the slot `s` of `F′_{r,k}`. -/
def soff (r k s : ℕ) : ℕ := (if k = 0 then 1 else 0) + ((List.range s).map (T.slen r k)).sum

/-- `F′_{r,k}`. -/
def mat (r k : ℕ) : List (List ℤ) := (T.ext.getD r []).getD k []

/-- The index of an entry key in `F′_{r,k}`; keys with no place in the file go to the zero row
`(mat r k).length`. -/
def idxB (r k : ℕ) : Option (Bool × Fin c × ℕ) → ℕ
  | none => if k = 0 then 0 else (T.mat r k).length
  | some (false, s, t) =>
      if t < T.slen r k s then T.soff r k s + t else (T.mat r k).length
  | some (true, s, t) =>
      if (s : ℕ) = T.fcls ∧ t < T.slen r k c then T.soff r k c + t else (T.mat r k).length

/-- The forms (b) of the file, every entry multiplied by `lam` (the common factor `lamS` of the
base `FileTab`, so that `FormDataB` adds the two on one scale). -/
def rb (lam : ℤ) : RootBData (Fin c) where
  nb r := (T.ext.getD r []).length
  degB r s := T.augOf r s
  FB r k o o' := lam * ent (T.mat r k) (T.idxB r k o) (T.idxB r k o')

/-- Every matrix `F′_{r,k}` of the file is symmetric. -/
def symOK : Bool :=
  (List.range T.ext.length).all fun r =>
    (List.range (T.ext.getD r []).length).all fun k => D4Packing.CasePairs.T2a.FExBridge.matSymOK
      (T.mat r k)

theorem ent_symm {M : List (List ℤ)} (h : D4Packing.CasePairs.T2a.FExBridge.matSymOK M = true)
    (i j : ℕ) : ent M i j = ent M j i := by
  simp only [D4Packing.CasePairs.T2a.FExBridge.matSymOK, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at h
  unfold ent
  have hnil : ∀ a, M.length ≤ a → M.getD a [] = [] := fun a ha => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ha]
  have hrow : ∀ a b, a < M.length → M.length ≤ b → (M.getD a []).getD b 0 = 0 := fun a b ha hb => by
    have : (M.getD a []).length ≤ b := (h a ha).1 ▸ hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl
  by_cases hi : i < M.length <;> by_cases hj : j < M.length
  · exact (h i hi).2 j hj
  · rw [hrow i j hi (Nat.le_of_not_lt hj), hnil j (Nat.le_of_not_lt hj)]; rfl
  · rw [hrow j i hj (Nat.le_of_not_lt hi), hnil i (Nat.le_of_not_lt hi)]; rfl
  · rw [hnil i (Nat.le_of_not_lt hi), hnil j (Nat.le_of_not_lt hj)]; rfl

/-- **The forms (b) of a file with symmetric matrices are symmetric** (`FBSym`, the hypothesis of
the cut-engine pieces `FExRootB.cellOK_of_cutPiecesB`). -/
theorem fbSym (lam : ℤ) (h : T.symOK = true) : FExRootB.FBSym (T.rb lam) := by
  intro r k a b
  simp only [rb]
  congr 1
  simp only [symOK, List.all_eq_true, List.mem_range] at h
  by_cases hr : (r : ℕ) < T.ext.length
  · by_cases hk : k < (T.ext.getD r []).length
    · exact ent_symm (h r hr k hk) _ _
    · have : T.mat r k = [] := by
        unfold mat
        rw [List.getD_eq_getElem?_getD (l := T.ext.getD r []),
          List.getElem?_eq_none (Nat.le_of_not_lt hk)]; rfl
      rw [this]; rfl
  · have : T.mat r k = [] := by
      simp [mat, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr)]
    rw [this]; rfl

/-- `D′[r,*] ≤ D′[r,fcls]` for every root class (Lemma 4.4 (b) asks the further block of a class
to have the powers of its block; a shorter one is that block with zero rows and columns). -/
def augOK : Bool :=
  (List.range T.aug.length).all fun r => decide (T.augOf r c ≤ T.augOf r T.fcls)

/-- **`F′_{r,k}` of a file table is positive semidefinite** on its index set. -/
theorem fbm_psd {ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin c) ι) {lam : ℤ}
    (hlam : 0 ≤ lam) {r : Fin c} {k m : ℕ} {PL : List ℤ} (hs : shapeOK m (T.mat r k) = true)
    (h : congOK (matOf (m + 1) PL) (entM (m + 1) (T.mat r k)) = true) :
    ((T.rb lam).FBm S r k).PosSemidef := by
  have h0 := psd_ent hs h fun i : D4Packing.Engine.IdxB (Fin c) S.h ((T.rb lam).degB r) k =>
    T.idxB r k (keyB i)
  convert h0.smul (show (0 : ℝ) ≤ lam by exact_mod_cast hlam) using 1
  ext a b
  simp only [RootBData.FBm, rb, Int.cast_mul]
  rfl

end ExtraTab

end D4Packing.CasePairs.RootB
