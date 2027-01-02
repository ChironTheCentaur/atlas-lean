/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FastFEx

/-!
# Upper binding with tagged digits

`FastFEx.bindUpFast` splits the packed Gram net into its digits and compares them one by one. On a
large degree grid (28, 28, 28) every digit is a multiple of `28! ^ 3`, so its low 64 bits are zero.
The kernel hashes a numeral by its low bits, so all 24,389 digits fall into one cache bucket and the
check does not finish in reasonable time. `bindUpSalted` is the same check with a distinct tag kept
in the low 32 bits of every digit, and `bindUpFast_of_salted` turns it into `bindUpFast`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.W19.FastFEx

open PackedBernstein PackedBernstein.Hom D4Packing.CasePairs.T2a.FastHom

/-- `checkUpDigs` on digits that carry a tag in their low 32 bits. -/
def checkUpDigsSalted (k cOk off : ℕ) : List ℕ → List ℕ → Bool
  | d :: ds, yv :: ys =>
    Nat.ble ((d >>> 32) + cOk) ((yv <<< k) + off) && checkUpDigsSalted k cOk off ds ys
  | _, _ => true

theorem checkUpDigsSalted_eq (k cOk off : ℕ) : ∀ (ds ys : List ℕ),
    checkUpDigsSalted k cOk off ds ys = checkUpDigs k cOk off (ds.map (· >>> 32)) ys
  | d :: ds, yv :: ys => by
    simp only [checkUpDigsSalted, List.map_cons, checkUpDigs, checkUpDigsSalted_eq k cOk off ds ys]
  | [], _ => by simp [checkUpDigsSalted, checkUpDigs]
  | _ :: _, [] => by simp [checkUpDigsSalted, checkUpDigs]

/-- `bindUpFast` with tagged digits. -/
def bindUpSalted (c : Cfg) (y k F : ℕ) (B : List Term) : Bool :=
  decide (Terms.bnd B < ((p2 (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    bindNat y fun y' =>
    bindNat c.N fun N =>
    bindNat (packedUpFast c F B).toNat fun Q =>
    bindNat (c.O <<< k) fun cOk =>
    bindNat (p2 (F - 1)) fun off =>
      checkUpDigsSalted k cOk off (digsFastSalted F 16 N Q) (digsFast c.W 16 N y')

theorem bindUpSalted_eq (c : Cfg) (y k F : ℕ) (B : List Term) :
    bindUpSalted c y k F B = bindUpFast c y k F B := by
  simp only [bindUpSalted, bindUpFast, bindNat_eq, checkUpDigsSalted_eq, digsFastSalted_eq,
    digsFast_eq]

/-- The tagged check proves the plain one. -/
theorem bindUpFast_of_salted {c : Cfg} {y k F : ℕ} {B : List Term}
    (h : bindUpSalted c y k F B = true) : bindUpFast c y k F B = true :=
  bindUpSalted_eq c y k F B ▸ h

end D4Packing.CasePairs.T2a.W19.FastFEx
