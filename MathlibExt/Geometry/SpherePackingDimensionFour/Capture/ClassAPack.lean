/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassATestE

/-!
# Kronecker packs of the class A matrices: the computation

A vector `u : Ix → ℚ` is packed as `pk S u = ∑ₐ uₐ 2^(S·a)` and a matrix as
`mPk S M = ∑ₐ ∑_b M a b 2^(S·(367a + b))` (coordinates numbered by `ixToNat`). The class A matrix
`γ − t + ŝG − Q` with the substitution `Bst` is a sum of terms `c (u vᵗ + v uᵗ)` whose vectors are
integer combinations (`VE`) of the coordinate vectors and the rows of `2·Bst`. This file holds the
kernel computation of the pack of such a sum, in pairs of natural numbers (`NP`, read as `a − b`):
for a group `(u, [(c₁, v₁), …])` the pack is `pk_T(u)·pk_S(w) + pk_T(w)·pk_S(u)` with
`w = ∑ cᵢ vᵢ` and `T = 367 S`, computed by `mulT` (structure of `u`) and `spread` (digits of `w`).
-/

@[expose] public section

open Finset

namespace SpherePackingDimensionFour.Capture

/-- A pair of natural numbers, read as their difference. -/
abbrev NP := ℕ × ℕ

namespace NP

/-- The value `a − b`. -/
def val (x : NP) : ℤ := (x.1 : ℤ) - x.2

/-- Sum. -/
def add (x y : NP) : NP := (x.1 + y.1, x.2 + y.2)

/-- Integer multiple. -/
def smul (c : ℤ) (x : NP) : NP :=
  if 0 ≤ c then (c.toNat * x.1, c.toNat * x.2) else ((-c).toNat * x.2, (-c).toNat * x.1)

/-- Product. -/
def mul (x y : NP) : NP := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Multiple by `2^k`. -/
def shl (x : NP) (k : ℕ) : NP := (x.1 <<< k, x.2 <<< k)

end NP

/-- The index of `X_{ij}` (`i ≠ j`) or `α_i` (`i = j`) in the numbering `ixToNat`. -/
def xPos (i j : Fin 24) : ℕ :=
  if i = j then 67 + i else if i < j then 91 + pairIdx i j else 91 + pairIdx j i

/-- Integer combinations of the coordinate vectors and of the rows of `2·Bst`. -/
inductive VE
  /-- The constant coordinate. -/
  | e0
  /-- `α_r`. -/
  | al (r : Fin 24)
  /-- `XvG (yL Bst) i j`: `α_i` if `i = j`, else `X_{ij}`. -/
  | xv (i j : Fin 24)
  /-- `2 · c_{j,a}` in the free coordinates. -/
  | cv (j : Fin 24) (a : Fin 3)
  /-- Sum. -/
  | add (u v : VE)
  /-- Integer multiple. -/
  | smul (c : ℤ) (u : VE)

/-- The entry `f` of the row `(j, a)` of `2·Bst`, as an integer. -/
def bz (j : Fin 24) (a : Fin 3) (f : ℕ) : ℤ :=
  if h : f < 66 then (2 * BtabS j a ⟨f, h⟩).num else 0

/-- `∑_{f<m} bz j a f · 2^(S(1+f))`, as a pair. -/
def cvAux (S : ℕ) (j : Fin 24) (a : Fin 3) : ℕ → NP
  | 0 => (0, 0)
  | m + 1 =>
    let c := bz j a m
    if c = 0 then cvAux S j a m else (cvAux S j a m).add (NP.smul c (2 ^ (S * (1 + m)), 0))

/-- The packs of the 72 rows of `2·Bst`, in the order `3j + a`. -/
def cvTab (S : ℕ) : List NP :=
  (List.range 72).map fun k =>
    if h : k < 72 then cvAux S ⟨k / 3, by omega⟩ ⟨k % 3, by omega⟩ 66 else (0, 0)

/-- The pack of the row `(j, a)` of `2·Bst`. -/
def cvP (S : ℕ) (j : Fin 24) (a : Fin 3) : NP := (cvTab S).getD (3 * j + a) (0, 0)

namespace VE

/-- The pack `pk S` of a combination, as a pair. -/
def pkP (S : ℕ) : VE → NP
  | e0 => (1, 0)
  | al r => (2 ^ (S * (67 + r)), 0)
  | xv i j => (2 ^ (S * xPos i j), 0)
  | cv j a => cvP S j a
  | add u v => (pkP S u).add (pkP S v)
  | smul c u => NP.smul c (pkP S u)

/-- `pk (367 S) u · X`, by the structure of `u`. -/
def mulT (S : ℕ) (X : NP) : VE → NP
  | e0 => X
  | al r => X.shl (367 * S * (67 + r))
  | xv i j => X.shl (367 * S * xPos i j)
  | cv j a => (cvP (367 * S) j a).mul X
  | add u v => (mulT S X u).add (mulT S X v)
  | smul c u => NP.smul c (mulT S X u)

/-- A bound on the entries of a combination. -/
def bnd : VE → ℕ
  | e0 => 1
  | al _ => 1
  | xv _ _ => 1
  | cv _ _ => 2
  | add u v => bnd u + bnd v
  | smul c u => c.natAbs * bnd u

end VE

/-- `∑_{k<m} wₖ · 2^(367 S k) · X`, with `wₖ` the signed digits of `W` (offset `2^(S-1)`). -/
def spread (S W : ℕ) (X : NP) : ℕ → NP
  | 0 => (0, 0)
  | m + 1 =>
    let d := KPack.digZ S m W
    if d = 0 then spread S W X m else (spread S W X m).add (NP.smul d (X.shl (367 * S * m)))

/-- A group `(u, [(c₁, v₁), …])`: the terms `cᵢ (u vᵢᵗ + vᵢ uᵗ)`. -/
abbrev Grp := VE × List (ℚ × VE)

/-- The integer `K c` (when `K c` is an integer). -/
def zc (K : ℕ) (c : ℚ) : ℤ := ((K : ℚ) * c).num

/-- `pk S (∑ K cᵢ vᵢ)`, as a pair. -/
def grpW (S K : ℕ) : List (ℚ × VE) → NP
  | [] => (0, 0)
  | x :: xs => (NP.smul (zc K x.1) (x.2.pkP S)).add (grpW S K xs)

/-- The pack of `K` times the matrix of a group. -/
def grpPk (S K : ℕ) (g : Grp) : NP :=
  let W := grpW S K g.2
  (g.1.mulT S W).add (spread S (W.1 + KPack.offs S 367 - W.2) (g.1.pkP S) 367)

/-- The pack of `K` times the matrix of a list of groups. -/
def grpsPk (S K : ℕ) : List Grp → NP
  | [] => (0, 0)
  | g :: gs => (grpPk S K g).add (grpsPk S K gs)

/-- The coefficients are integers after scaling by `K`, and the digits of `∑ K cᵢ vᵢ` fit in
`S` bits. -/
def grpOK (S K : ℕ) (g : Grp) : Bool :=
  (g.2.all fun x => ((K : ℚ) * x.1).den == 1) &&
    decide (((g.2.map fun x => (zc K x.1).natAbs * x.2.bnd).sum) < 2 ^ (S - 1))

/-- A bound on the entries of `K` times the matrix of a list of groups. -/
def grpsBnd (K : ℕ) : List Grp → ℕ
  | [] => 0
  | g :: gs => ((g.2.map fun x => (zc K x.1).natAbs * (2 * g.1.bnd * x.2.bnd)).sum) +
      grpsBnd K gs

end SpherePackingDimensionFour.Capture
