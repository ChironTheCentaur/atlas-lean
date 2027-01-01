/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAPack

/-!
# The class A matrix as a list of groups

The terms of `γ − t + ŝG − Q` (`RM Bst P D`) as groups `(u, [(c, v), …])` of combinations `VE`:
the forms scaled by `k_F = 8 k₈` (`fVE`), the relations, the metric and the `Z̃` terms. The row
data `RowDataG` lists the products of forms grouped by their first form; `RowDataG.toD` is the
`RowDataQ` they stand for.
-/

@[expose] public section

open Finset

namespace SpherePackingDimensionFour.Capture

/-- `4⟨f_{j,a}, u_k⟩`, an integer (explicit sum, for the kernel). -/
def fu4 (j : Fin 24) (a : Fin 3) (k : Fin 24) : ℤ :=
  frI j a 0 * ckI k 0 + frI j a 1 * ckI k 1 + frI j a 2 * ckI k 2 + frI j a 3 * ckI k 3

/-- `4⟨f_{i,a}, f_{j,b}⟩`, an integer. -/
def ff4 (i : Fin 24) (a : Fin 3) (j : Fin 24) (b : Fin 3) : ℤ :=
  frI i a 0 * frI j b 0 + frI i a 1 * frI j b 1 + frI i a 2 * frI j b 2 + frI i a 3 * frI j b 3

/-- `4⟨u_i, u_j⟩`, an integer. -/
def uu4 (i j : Fin 24) : ℤ :=
  ckI i 0 * ckI j 0 + ckI i 1 * ckI j 1 + ckI i 2 * ckI j 2 + ckI i 3 * ckI j 3

/-- The scaled parameters of a row: `k_F = 8 k₈` and `k_F` times the constants of the forms. -/
structure PZ where
  /-- `k_F / 8`. -/
  k8 : ℕ
  /-- `k_F (318/625 − 1/2)`. -/
  capc : ℤ
  /-- `k_F D`. -/
  dmax : ℤ
  /-- `k_F ᾱ`. -/
  ahi : ℤ
  /-- `k_F α̲`. -/
  alo : ℤ
  /-- `k_F t̲`. -/
  tlo : ℤ
  /-- `k_F ρ²`. -/
  rho2 : ℤ
  /-- `k_F S`. -/
  smax : ℤ

/-- The scaled parameters fit the row: `k_F` times each constant is the given integer. -/
def PZ.fits (Z : PZ) (P : RowPQ) : Prop :=
  ((8 * Z.k8 : ℕ) : ℚ) * (318 / 625 - 1 / 2) = Z.capc ∧
    ((8 * Z.k8 : ℕ) : ℚ) * P.defect_max = Z.dmax ∧
    ((8 * Z.k8 : ℕ) : ℚ) * P.a_hi = Z.ahi ∧ ((8 * Z.k8 : ℕ) : ℚ) * P.a_lo = Z.alo ∧
    ((8 * Z.k8 : ℕ) : ℚ) * P.t_lo = Z.tlo ∧ ((8 * Z.k8 : ℕ) : ℚ) * P.rho ^ 2 = Z.rho2 ∧
    ((8 * Z.k8 : ℕ) : ℚ) * P.sigma_max = Z.smax

namespace VE

/-- `∑ᵢ vᵢ` over a list. -/
def sumL : List VE → VE
  | [] => smul 0 e0
  | [u] => u
  | u :: us => add u (sumL us)

/-- `8 utau k j = ∑ₐ 4 fuQ_{j,a,k} · 2 c_{j,a}`. -/
def utau8 (k j : Fin 24) : VE :=
  add (smul (fu4 j 0 k) (cv j 0)) (add (smul (fu4 j 1 k) (cv j 1)) (smul (fu4 j 2 k) (cv j 2)))

/-- `T = ∑ᵢ αᵢ`. -/
def tg : VE := sumL ((List.finRange 24).map al)

/-- `2 · pairSum`. -/
def pair2 : VE :=
  sumL ((List.finRange 24).filterMap fun i =>
    if i < partnerT i then some (add (add (al i) (al (partnerT i))) (smul 2 (xv i (partnerT i))))
    else none)

end VE

open VE in
/-- `k_F` times the form `F_n`. -/
def fVE (Z : PZ) : FName → VE
  | .cap i j => add (smul Z.capc VE.e0) (add (smul (-(Z.k8 : ℤ)) (add (utau8 i j) (utau8 j i)))
      (add (smul (2 * Z.k8) (al i)) (add (smul (2 * Z.k8) (al j)) (smul (-8 * Z.k8) (xv i j)))))
  | .defect j => add (smul Z.dmax VE.e0) (add (smul (-4 * Z.k8) (al j))
      (add (smul (-4 * Z.k8) (al (partnerT j))) (smul (-8 * Z.k8) (xv j (partnerT j)))))
  | .amax j => add (smul (8 * Z.k8) (al 0)) (smul (-8 * Z.k8) (al j))
  | .sum i j => add (smul (8 * Z.k8) (al i)) (add (smul (8 * Z.k8) (al j))
      (smul (16 * Z.k8) (xv i j)))
  | .diff i j => add (smul (8 * Z.k8) (al i)) (add (smul (8 * Z.k8) (al j))
      (smul (-16 * Z.k8) (xv i j)))
  | .one => smul (8 * Z.k8) VE.e0
  | .a_hi => add (smul Z.ahi VE.e0) (smul (-8 * Z.k8) (al 0))
  | .a_lo => add (smul (8 * Z.k8) (al 0)) (smul (-Z.alo) VE.e0)
  | .t_lo => add (smul (8 * Z.k8) tg) (smul (-Z.tlo) VE.e0)
  | .t_hi => add (smul Z.rho2 VE.e0) (smul (-8 * Z.k8) tg)
  | .t24 => add (smul (192 * Z.k8) (al 0)) (smul (-8 * Z.k8) tg)
  | .sigma => add (smul Z.smax VE.e0) (smul (-4 * Z.k8) pair2)

/-- The index of the entry `(min i j, max i j)` of the upper triangle of a `24 × 24` matrix,
row by row. -/
def triIdx (i j : Fin 24) : ℕ :=
  let a : ℕ := min i j; let b : ℕ := max i j
  24 * a - a * (a - 1) / 2 + b - a

/-- The data of a class A row with the products grouped by their first form. -/
structure RowDataG where
  /-- The products `(A, [(B, M), …])`. -/
  pg : List (FName × List (FName × ℚ))
  /-- The terms `(A, p, Z)`. -/
  zs : List (FName × (Fin 24 → Fin 24) × (Fin 24 → Fin 24 → ℚ))
  /-- The Cauchy–Schwarz terms `(i, j, w)`. -/
  cs : List (Fin 24 × Fin 24 × ℚ)
  /-- The multiples `(i, j, μ)` of the relations. -/
  links : List (Fin 24 × Fin 24 × ℚ)

/-- The coefficients the grouped data stand for. -/
def RowDataG.toD (R : RowDataG) : RowDataQ where
  prods := R.pg.flatMap fun g => g.2.map fun x => (g.1, x.1, x.2)
  zs := R.zs
  cs := R.cs
  links := R.links

/-- The pairs `(i, j)` of `Fin 24`, in lexicographic order. -/
def pairs24 : List (Fin 24 × Fin 24) :=
  (List.finRange 24).flatMap fun i => (List.finRange 24).map fun j => (i, j)

/-- The terms of the metric `ŝ G` (`kF2 = k_F²` is not needed: the vectors are unscaled). -/
def gmGrps (s : ℚ) : List Grp :=
  (VE.e0, [(s, VE.e0)]) ::
  ((List.finRange 24).flatMap fun r => (List.finRange 3).map fun a =>
      (VE.cv r a, [(s / 4, VE.cv r a)])) ++
  ((List.finRange 24).map fun r => (VE.al r, [(s, VE.al r)])) ++
  (pairs24.filterMap fun p =>
    if p.1 < p.2 then some (VE.xv p.1 p.2, [(s, VE.xv p.1 p.2)]) else none)

/-- The groups of `−μ · link_{ij}`. -/
def linkGrps (l : Fin 24 × Fin 24 × ℚ) : List Grp :=
  let i := l.1; let j := l.2.1; let μ := l.2.2
  if i = j then
    [(VE.al i, [(-μ, VE.e0), (μ / 4, VE.al i)])] ++
      (List.finRange 3).map fun a => (VE.cv i a, [(μ / 4, VE.cv i a)])
  else
    [(VE.xv i j, [(-μ, VE.e0)]), (VE.al j, [(-μ / 16, VE.utau8 j i)]),
      (VE.al i, [(-μ / 16, VE.utau8 i j), (μ * uu4 i j / 16, VE.al j)])] ++
      (List.finRange 3).map fun a =>
        (VE.cv i a, (List.finRange 3).map fun b => (μ * ff4 i a j b / 16, VE.cv j b))

/-- The groups of `−A ⊗ zval(p, Z)`. -/
def zsGrp (Z : PZ) (z : FName × (Fin 24 → Fin 24) × (Fin 24 → Fin 24 → ℚ)) : Grp :=
  (fVE Z z.1, pairs24.map fun p => (-z.2.2 p.1 p.2 / (8 * Z.k8 : ℕ), VE.xv (z.2.1 p.1) (z.2.1 p.2)))

/-- All groups of `RM Bst P D` for `D = R.toD`: `M = ∑ c (u vᵗ + v uᵗ)` is `RM + RMᵗ`. -/
def rmGrps (Z : PZ) (P : RowPQ) (R : RowDataG) : List Grp :=
  let kF2 : ℚ := ((8 * Z.k8 : ℕ) : ℚ) ^ 2
  (VE.e0, [(P.gamma, VE.e0)]) :: (VE.tg, [(-1, VE.e0)]) :: gmGrps P.s ++
  (R.pg.map fun g => (fVE Z g.1, g.2.map fun x => (-x.2 / kF2, fVE Z x.1))) ++
  R.zs.map (zsGrp Z) ++
  (R.cs.flatMap fun w => [(VE.al w.1, [(-w.2.2, VE.al w.2.1)]),
      (VE.xv w.1 w.2.1, [(w.2.2, VE.xv w.1 w.2.1)])]) ++
  R.links.flatMap linkGrps

end SpherePackingDimensionFour.Capture
