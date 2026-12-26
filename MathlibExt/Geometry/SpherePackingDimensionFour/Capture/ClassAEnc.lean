/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAMirror

/-!
# Numeric encoding of the class A row data

The generated row data are lists of natural numbers: a form is its code `kind · 576 + 24 i + j`
(`nameOf`), a rational is a signed code `2|n| + [n < 0]` over a common denominator of its kind
(`mkQ`), a permutation is its index in `g0Tab` (the 48 elements of `W(F₄)` fixing the label `0`,
in lexicographic order), and a matrix `Z̃` is its 24 rows of 24 entries. `RowEnc.dec` is the
`RowDataG` they stand for.
-/

@[expose] public section

namespace SpherePackingDimensionFour.Capture

/-- The integer with code `n`: `n / 2`, negated when `n` is odd. -/
def zzI (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)

/-- The rational with numerator code `n` and denominator `d`. -/
def mkQ (n d : ℕ) : ℚ := (zzI n : ℚ) / (d : ℚ)

/-- `n mod 24` as a label. -/
def fin24 (n : ℕ) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

/-- The form with code `n`. -/
def nameOf (n : ℕ) : FName :=
  match n / 576 with
  | 0 => .cap (fin24 (n / 24)) (fin24 n)
  | 1 => .sum (fin24 (n / 24)) (fin24 n)
  | 2 => .diff (fin24 (n / 24)) (fin24 n)
  | 3 => .defect (fin24 n)
  | 4 => .amax (fin24 n)
  | 5 => .one
  | 6 => .a_hi
  | 7 => .a_lo
  | 8 => .t_lo
  | 9 => .t_hi
  | 10 => .t24
  | _ => .sigma

/-- The 48 permutations of the labels in `W(F₄)` that fix the label `0`, in lexicographic order. -/
def g0Tab : List (List ℕ) := [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
      12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10,
      13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22],
    [0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9,
      14, 15, 12, 13, 18, 19, 16, 17, 22, 23, 20, 21],
    [0, 1, 2, 3, 5, 4, 7, 6, 11, 10, 9, 8,
      15, 14, 13, 12, 19, 18, 17, 16, 23, 22, 21, 20],
    [0, 1, 2, 3, 6, 7, 4, 5, 8, 10, 9, 11,
      12, 14, 13, 15, 16, 18, 17, 19, 20, 22, 21, 23],
    [0, 1, 2, 3, 6, 7, 5, 4, 10, 8, 11, 9,
      14, 12, 15, 13, 18, 16, 19, 17, 22, 20, 23, 21],
    [0, 1, 2, 3, 7, 6, 4, 5, 9, 11, 8, 10,
      13, 15, 12, 14, 17, 19, 16, 18, 21, 23, 20, 22],
    [0, 1, 2, 3, 7, 6, 5, 4, 11, 9, 10, 8,
      15, 13, 14, 12, 19, 17, 18, 16, 23, 21, 22, 20],
    [0, 1, 3, 2, 4, 5, 6, 7, 12, 13, 14, 15,
      8, 9, 10, 11, 20, 21, 22, 23, 16, 17, 18, 19],
    [0, 1, 3, 2, 4, 5, 7, 6, 13, 12, 15, 14,
      9, 8, 11, 10, 21, 20, 23, 22, 17, 16, 19, 18],
    [0, 1, 3, 2, 5, 4, 6, 7, 14, 15, 12, 13,
      10, 11, 8, 9, 22, 23, 20, 21, 18, 19, 16, 17],
    [0, 1, 3, 2, 5, 4, 7, 6, 15, 14, 13, 12,
      11, 10, 9, 8, 23, 22, 21, 20, 19, 18, 17, 16],
    [0, 1, 3, 2, 6, 7, 4, 5, 12, 14, 13, 15,
      8, 10, 9, 11, 20, 22, 21, 23, 16, 18, 17, 19],
    [0, 1, 3, 2, 6, 7, 5, 4, 14, 12, 15, 13,
      10, 8, 11, 9, 22, 20, 23, 21, 18, 16, 19, 17],
    [0, 1, 3, 2, 7, 6, 4, 5, 13, 15, 12, 14,
      9, 11, 8, 10, 21, 23, 20, 22, 17, 19, 16, 18],
    [0, 1, 3, 2, 7, 6, 5, 4, 15, 13, 14, 12,
      11, 9, 10, 8, 23, 21, 22, 20, 19, 17, 18, 16],
    [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13,
      10, 11, 14, 15, 16, 17, 20, 21, 18, 19, 22, 23],
    [0, 1, 4, 5, 2, 3, 7, 6, 9, 8, 13, 12,
      11, 10, 15, 14, 17, 16, 21, 20, 19, 18, 23, 22],
    [0, 1, 4, 5, 3, 2, 6, 7, 12, 13, 8, 9,
      14, 15, 10, 11, 20, 21, 16, 17, 22, 23, 18, 19],
    [0, 1, 4, 5, 3, 2, 7, 6, 13, 12, 9, 8,
      15, 14, 11, 10, 21, 20, 17, 16, 23, 22, 19, 18],
    [0, 1, 4, 5, 6, 7, 2, 3, 8, 12, 9, 13,
      10, 14, 11, 15, 16, 20, 17, 21, 18, 22, 19, 23],
    [0, 1, 4, 5, 6, 7, 3, 2, 12, 8, 13, 9,
      14, 10, 15, 11, 20, 16, 21, 17, 22, 18, 23, 19],
    [0, 1, 4, 5, 7, 6, 2, 3, 9, 13, 8, 12,
      11, 15, 10, 14, 17, 21, 16, 20, 19, 23, 18, 22],
    [0, 1, 4, 5, 7, 6, 3, 2, 13, 9, 12, 8,
      15, 11, 14, 10, 21, 17, 20, 16, 23, 19, 22, 18],
    [0, 1, 5, 4, 2, 3, 6, 7, 10, 11, 14, 15,
      8, 9, 12, 13, 18, 19, 22, 23, 16, 17, 20, 21],
    [0, 1, 5, 4, 2, 3, 7, 6, 11, 10, 15, 14,
      9, 8, 13, 12, 19, 18, 23, 22, 17, 16, 21, 20],
    [0, 1, 5, 4, 3, 2, 6, 7, 14, 15, 10, 11,
      12, 13, 8, 9, 22, 23, 18, 19, 20, 21, 16, 17],
    [0, 1, 5, 4, 3, 2, 7, 6, 15, 14, 11, 10,
      13, 12, 9, 8, 23, 22, 19, 18, 21, 20, 17, 16],
    [0, 1, 5, 4, 6, 7, 2, 3, 10, 14, 11, 15,
      8, 12, 9, 13, 18, 22, 19, 23, 16, 20, 17, 21],
    [0, 1, 5, 4, 6, 7, 3, 2, 14, 10, 15, 11,
      12, 8, 13, 9, 22, 18, 23, 19, 20, 16, 21, 17],
    [0, 1, 5, 4, 7, 6, 2, 3, 11, 15, 10, 14,
      9, 13, 8, 12, 19, 23, 18, 22, 17, 21, 16, 20],
    [0, 1, 5, 4, 7, 6, 3, 2, 15, 11, 14, 10,
      13, 9, 12, 8, 23, 19, 22, 18, 21, 17, 20, 16],
    [0, 1, 6, 7, 2, 3, 4, 5, 8, 10, 12, 14,
      9, 11, 13, 15, 16, 18, 20, 22, 17, 19, 21, 23],
    [0, 1, 6, 7, 2, 3, 5, 4, 10, 8, 14, 12,
      11, 9, 15, 13, 18, 16, 22, 20, 19, 17, 23, 21],
    [0, 1, 6, 7, 3, 2, 4, 5, 12, 14, 8, 10,
      13, 15, 9, 11, 20, 22, 16, 18, 21, 23, 17, 19],
    [0, 1, 6, 7, 3, 2, 5, 4, 14, 12, 10, 8,
      15, 13, 11, 9, 22, 20, 18, 16, 23, 21, 19, 17],
    [0, 1, 6, 7, 4, 5, 2, 3, 8, 12, 10, 14,
      9, 13, 11, 15, 16, 20, 18, 22, 17, 21, 19, 23],
    [0, 1, 6, 7, 4, 5, 3, 2, 12, 8, 14, 10,
      13, 9, 15, 11, 20, 16, 22, 18, 21, 17, 23, 19],
    [0, 1, 6, 7, 5, 4, 2, 3, 10, 14, 8, 12,
      11, 15, 9, 13, 18, 22, 16, 20, 19, 23, 17, 21],
    [0, 1, 6, 7, 5, 4, 3, 2, 14, 10, 12, 8,
      15, 11, 13, 9, 22, 18, 20, 16, 23, 19, 21, 17],
    [0, 1, 7, 6, 2, 3, 4, 5, 9, 11, 13, 15,
      8, 10, 12, 14, 17, 19, 21, 23, 16, 18, 20, 22],
    [0, 1, 7, 6, 2, 3, 5, 4, 11, 9, 15, 13,
      10, 8, 14, 12, 19, 17, 23, 21, 18, 16, 22, 20],
    [0, 1, 7, 6, 3, 2, 4, 5, 13, 15, 9, 11,
      12, 14, 8, 10, 21, 23, 17, 19, 20, 22, 16, 18],
    [0, 1, 7, 6, 3, 2, 5, 4, 15, 13, 11, 9,
      14, 12, 10, 8, 23, 21, 19, 17, 22, 20, 18, 16],
    [0, 1, 7, 6, 4, 5, 2, 3, 9, 13, 11, 15,
      8, 12, 10, 14, 17, 21, 19, 23, 16, 20, 18, 22],
    [0, 1, 7, 6, 4, 5, 3, 2, 13, 9, 15, 11,
      12, 8, 14, 10, 21, 17, 23, 19, 20, 16, 22, 18],
    [0, 1, 7, 6, 5, 4, 2, 3, 11, 15, 9, 13,
      10, 14, 8, 12, 19, 23, 17, 21, 18, 22, 16, 20],
    [0, 1, 7, 6, 5, 4, 3, 2, 15, 11, 13, 9,
      14, 10, 12, 8, 23, 19, 21, 17, 22, 18, 20, 16]]

/-- The permutation with index `k`. -/
def g0P (k : ℕ) (i : Fin 24) : Fin 24 := fin24 ((g0Tab.getD k []).getD i 0)

/-- The encoded data of a class A row. -/
structure RowEnc where
  /-- The denominator of the multipliers of the products. -/
  dP : ℕ
  /-- The denominator of the entries of the `Z̃`. -/
  dZ : ℕ
  /-- The denominator of the Cauchy–Schwarz weights. -/
  dC : ℕ
  /-- The denominator of the multiples of the relations. -/
  dL : ℕ
  /-- The products `(A, [(B, M), …])`. -/
  pg : List (ℕ × List (ℕ × ℕ))
  /-- The terms `(A, p, Z̃)`, with `p` and `Z̃` by index. -/
  zs : List (ℕ × ℕ × ℕ)
  /-- The matrices `Z̃`, row by row. -/
  zt : List (List (List ℕ))
  /-- The Cauchy–Schwarz terms `(i, j, w)`. -/
  cs : List (ℕ × ℕ × ℕ)
  /-- The multiples `(i, j, μ)` of the relations. -/
  lk : List (ℕ × ℕ × ℕ)

/-- The matrix `Z̃` with index `k`. -/
def RowEnc.zf (E : RowEnc) (k : ℕ) (i j : Fin 24) : ℚ :=
  mkQ (((E.zt.getD k []).getD i []).getD j 0) E.dZ

/-- The row data the encoding stands for. -/
def RowEnc.dec (E : RowEnc) : RowDataG where
  pg := E.pg.map fun g => (nameOf g.1, g.2.map fun x => (nameOf x.1, mkQ x.2 E.dP))
  zs := E.zs.map fun z => (nameOf z.1, g0P z.2.1, E.zf z.2.2)
  cs := E.cs.map fun w => (fin24 w.1, fin24 w.2.1, mkQ w.2.2 E.dC)
  links := E.lk.map fun l => (fin24 l.1, fin24 l.2.1, mkQ l.2.2 E.dL)

end SpherePackingDimensionFour.Capture
