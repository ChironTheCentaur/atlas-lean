/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.PsdTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.RootBAssembly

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

open D4Packing.MarkedBridge D4Packing.CasePairs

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

/-- The forms (b) of the file. -/
def rb : RootBData (Fin c) where
  nb r := (T.ext.getD r []).length
  degB r s := T.augOf r s
  FB r k o o' := ent (T.mat r k) (T.idxB r k o) (T.idxB r k o')

/-- `D′[r,*] ≤ D′[r,fcls]` for every root class (Lemma 4.4 (b) asks the further block of a class
to have the powers of its block; a shorter one is that block with zero rows and columns). -/
def augOK : Bool :=
  (List.range T.aug.length).all fun r => decide (T.augOf r c ≤ T.augOf r T.fcls)

/-- **`F′_{r,k}` of a file table is positive semidefinite** on its index set. -/
theorem fbm_psd {ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin c) ι) {r : Fin c}
    {k m : ℕ} {PL : List ℤ} (hs : shapeOK m (T.mat r k) = true)
    (h : congOK (matOf (m + 1) PL) (entM (m + 1) (T.mat r k)) = true) :
    (T.rb.FBm S r k).PosSemidef :=
  psd_ent hs h fun i => T.idxB r k (keyB i)

end ExtraTab

end D4Packing.CasePairs.RootB
