/-
Copyright (c) 2026 Manvir Jaswal (the definitions, transcribed from the dimension-four package).
Released under Apache 2.0 license; see the NOTICE section of the module docstring.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Sphere packing in dimension four (Jaswal 2026): the class A capture check `captureA`

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026),
doi:10.5281/zenodo.25255648; Lean and certificate packages doi:10.5281/zenodo.25255650
(Apache-2.0). The package's hypothesis `PoleChecks.captureA : CapADataCheck` (Proposition 5.3,
the range `t_σ(W) ≤ 49/100` of Section D.6; `HYPOTHESES.md` row `captureA`) is not checked in
the package. This file restates its definition, so that the named proposition
`JaswalCheckProps.captureA` of `SpherePackingDimensionFourJaswal` can be discharged against it.

* **Restated (verbatim).** From `D4Packing/Capture`: `FName` (`Names.lean`); `ckI`, `frI`,
  `partnerT` (`LowRangeGeometry.lean`); `RowP`, `NameOK` (`LowRange.lean`); `RowPQ`, `RowDataQ`
  (`LowRangeFileDecode.lean`); `RowPQ.toReal` (`LowRangeFile.lean`); `offAbs`
  (`CoeffTests.lean`); `fuQ`, `ffQ`, `uuQ`, `YG` and the generic quantity `RG = γ − t + ŝG − Q`
  over any commutative `ℚ`-algebra (`LowRangeAlgebra.lean`); `Smat`, `yPoly`, `zP`, `TestE`,
  `CheckAC` (`LowRangeCoeffs.lean`); `cell0`–`cell47`, `cellP`, `ladder1`–`ladder3`
  (`LowRangeParams.lean`); `ARowDataCheck`, `CapADataCheck` (`CaptureData.lean`).
* **Ours.** `cell0Q`–`cell47Q`, `ladder1Q`–`ladder3Q`: the rational parameters of the 51 row
  files `certificates/stability/capture/low_*.json`, generated from the files (and checked equal
  to the package's `LowRangeParams.lean`) by a script bound to their hashes. Proved:
  `cellPQ_toReal`, `ladderQ_toReal` (the files' parameters are the paper's), `nameOK_of_cap`
  (on every row the side conditions of the forms reduce to the cap adjacency), and
  `capADataCheck_of_rat`, which reduces `CapADataCheck` to 51 purely rational statements
  `∃ d, CheckAC P d`. Those 51 statements are NOT proved here.

NOTICE: the restated definitions are M. Jaswal's (package `sphere-packing-dimension-4-lean`,
Apache License 2.0). Changes: the namespace, `module` / `public` visibility, line breaks of the
long parameter lines, and this docstring. Everything else is token-identical (checked by a
script).
-/

@[expose] public section

open Finset MvPolynomial Matrix

namespace SpherePackingDimensionFour.Capture

/-- The names of the linear forms `F_k` of the class A identities (Section D.6). -/
inductive FName
  /-- `318/625 − ⟨w_i, w_j⟩`, for adjacent labels `i`, `j`. -/
  | cap (i j : Fin 24)
  /-- The partner form `D − ½(α_j + α_{j'}) − 𝓔_{jj'}` of the opposite labels `j`, `j'`, for a
  parameter `D ≥ min{ρ², 2ᾱ}` of the identity. -/
  | defect (j : Fin 24)
  /-- `α_{i₀} − α_j`, for the index `i₀` of largest `α`. -/
  | amax (j : Fin 24)
  /-- `α_i + α_j + 2𝓔_ij = |e_i + e_j|²`. -/
  | sum (i j : Fin 24)
  /-- `α_i + α_j − 2𝓔_ij = |e_i − e_j|²`. -/
  | diff (i j : Fin 24)
  /-- The constant `1`. -/
  | one
  /-- `ᾱ − α_{i₀}`, on a cell `α̲ ≤ α_{i₀} ≤ ᾱ`. -/
  | a_hi
  /-- `α_{i₀} − α̲`, on a cell `α̲ ≤ α_{i₀} ≤ ᾱ`. -/
  | a_lo
  /-- `t − t_lo`, a lower bound on `t`. -/
  | t_lo
  /-- `ρ² − t`, an upper bound on `t`. -/
  | t_hi
  /-- `24α_{i₀} − t`. -/
  | t24
  /-- `S − Σ (1 + ⟨w_i, w_{i'}⟩)`, the sum over the twelve opposite pairs, for a parameter `S ≥ ρ²`
  of the identity. -/
  | sigma
  deriving DecidableEq, Repr

/-- Twice the coordinates of the roots, in the order of the class A identities. -/
def ckI : Fin 24 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0],
    ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2], ![1, 1, 1, 1], ![1, 1, 1, -1],
    ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1],
    ![1, -1, -1, -1], ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
    ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]]

/-- Twice the coordinates of an orthonormal frame `f_{r,1}, f_{r,2}, f_{r,3}` of the tangent space
at each root `u_r`. -/
def frI : Fin 24 → Fin 3 → Fin 4 → ℤ := ![![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]], ![![1, -1, 1, -1],
    ![1, 1, -1, -1], ![1, -1, -1, 1]], ![![1, -1, 1, 1], ![1, 1, -1, 1], ![1, -1, -1, -1]],
    ![![1, -1, -1, -1], ![1, 1, 1, -1], ![1, -1, 1, 1]], ![![1, -1, -1, 1], ![1, 1, 1, 1],
    ![1, -1, 1, -1]], ![![1, 1, 1, -1], ![1, -1, -1, -1], ![1, 1, -1, 1]], ![![1, 1, 1, 1],
    ![1, -1, -1, 1], ![1, 1, -1, -1]], ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, 1, 1, 1]],
    ![![1, 1, -1, 1], ![1, -1, 1, 1], ![1, 1, 1, -1]], ![![-1, -1, 1, -1],
    ![-1, 1, -1, -1], ![-1, -1, -1, 1]], ![![-1, -1, 1, 1], ![-1, 1, -1, 1], ![-1, -1, -1, -1]],
    ![![-1, -1, -1, -1], ![-1, 1, 1, -1], ![-1, -1, 1, 1]], ![![-1, -1, -1, 1], ![-1, 1, 1, 1],
    ![-1, -1, 1, -1]], ![![-1, 1, 1, -1], ![-1, -1, -1, -1], ![-1, 1, -1, 1]], ![![-1, 1, 1, 1],
    ![-1, -1, -1, 1], ![-1, 1, -1, -1]], ![![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, 1, 1, 1]],
    ![![-1, 1, -1, 1], ![-1, -1, 1, 1], ![-1, 1, 1, -1]]]

/-- The index of the opposite root. -/
def partnerT : Fin 24 → Fin 24 :=
    ![1, 0, 3, 2, 5, 4, 7, 6, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8]

/-- The parameters of a class A identity. -/
structure RowP where
  /-- The radius `ρ`: the identity assumes `t ≤ ρ²`. -/
  rho : ℝ
  /-- The lower end `α̲` of the cell of `α_{i₀}`. -/
  a_lo : ℝ
  /-- The upper end `ᾱ` of the cell of `α_{i₀}`. -/
  a_hi : ℝ
  /-- The lower bound on `t`. -/
  t_lo : ℝ
  /-- The constant `D ≥ min{ρ², 2ᾱ}` of the partner forms. -/
  defect_max : ℝ
  /-- The upper bound `S ≥ ρ²` on the sum over the opposite pairs. -/
  sigma_max : ℝ
  /-- The constant `γ` of the identity. -/
  gamma : ℝ
  /-- The shift `ŝ`. -/
  s : ℝ

/-- The side condition under which a named form is nonnegative: adjacency of the labels for `cap`,
and the bounds `D ≥ min{ρ², 2ᾱ}` and `S ≥ ρ²` on the constants of the partner forms and of the sum
form. -/
def NameOK (P : RowP) : FName → Prop
  | .cap i j => ∑ k, ckI i k * ckI j k = 2
  | .defect _ => min (P.rho ^ 2) (2 * P.a_hi) ≤ P.defect_max
  | .sigma => P.rho ^ 2 ≤ P.sigma_max
  | _ => True

/-- The parameters of a class A identity, as rationals. -/
structure RowPQ where
  /-- The radius `ρ`. -/
  rho : Rat
  /-- The lower end `α̲` of the cell. -/
  a_lo : Rat
  /-- The upper end `ᾱ` of the cell. -/
  a_hi : Rat
  /-- The lower bound on `t`. -/
  t_lo : Rat
  /-- The constant `D` of the partner forms. -/
  defect_max : Rat
  /-- The upper bound `S` on the sum over the opposite pairs. -/
  sigma_max : Rat
  /-- The constant `γ`. -/
  gamma : Rat
  /-- The shift `ŝ`. -/
  s : Rat
  deriving DecidableEq

/-- The terms of a class A identity, expanded over the orbits, with rational coefficients. -/
structure RowDataQ where
  /-- The products of forms `(A, B, M)`. -/
  prods : List (FName × FName × Rat)
  /-- The terms `(A, p, Z)`. -/
  zs : List (FName × (Fin 24 → Fin 24) × (Fin 24 → Fin 24 → Rat))
  /-- The Cauchy–Schwarz terms `(i, j, w)`. -/
  cs : List (Fin 24 × Fin 24 × Rat)
  /-- The multiples `(i, j, μ)` of the relations. -/
  links : List (Fin 24 × Fin 24 × Rat)

/-- The parameters of a class A identity, cast from `ℚ` to `ℝ`. -/
noncomputable def RowPQ.toReal (q : RowPQ) : RowP :=
  { rho := q.rho, a_lo := q.a_lo, a_hi := q.a_hi, t_lo := q.t_lo, defect_max := q.defect_max,
    sigma_max := q.sigma_max, gamma := q.gamma, s := q.s }

/-- The off-diagonal absolute row sum. -/
def offAbs {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (D : Matrix (ι) (ι) R)
    (i : ι) : R :=
  ∑ j, if j = i then 0 else |D i j|

/-- The inner product `⟨f_{j,a}, u_k⟩`, a rational number. -/
def fuQ (j : Fin 24) (a : Fin 3) (k : Fin 24) : ℚ := ((∑ m, frI j a m * ckI k m : ℤ) : ℚ) / 4

/-- The inner product `⟨f_{i,a}, f_{j,b}⟩`, a rational number. -/
def ffQ (i : Fin 24) (a : Fin 3) (j : Fin 24) (b : Fin 3) : ℚ :=
    ((∑ m, frI i a m * frI j b m : ℤ) : ℚ) / 4

/-- The inner product `⟨u_i, u_j⟩`, a rational number. -/
def uuQ (i j : Fin 24) : ℚ := ((∑ m, ckI i m * ckI j m : ℤ) : ℚ) / 4

/-- A point `y = (1, c, α, X)` of the coordinates of the class A identities over `R`. -/
structure YG (R : Type*) where
  /-- The frame coordinates `c_{r,a}`. -/
  c : Fin 24 → Fin 3 → R
  /-- The squared displacements `α_r`. -/
  al : Fin 24 → R
  /-- The inner products `X_rs`, used for `r < s`. -/
  X : Fin 24 → Fin 24 → R

section Gen
variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "q" => algebraMap ℚ R

/-- `Xv` over `R`. -/
def XvG (y : YG R) (i j : Fin 24) : R :=
    if i = j then y.al i else if i < j then y.X i j else y.X j i

/-- `utau` over `R`. -/
def utauG (y : YG R) (k j : Fin 24) : R := ∑ a, q (fuQ j a k) * y.c j a

/-- `T` over `R`. -/
def TG (y : YG R) : R := ∑ i, y.al i

/-- `pairSum` over `R`. -/
def pairSumG (y : YG R) : R :=
  ∑ i, if i < partnerT i then q (1 / 2) * y.al i + q (1 / 2) * y.al (partnerT i) +
      XvG y i (partnerT i) else 0

/-- `fval` over `R`. -/
def fvalG (P : RowPQ) (y : YG R) : FName → R
  | .cap i j => q (318 / 625 - 1 / 2) - utauG y i j - utauG y j i + q (1 / 4) * y.al i +
      q (1 / 4) * y.al j - XvG y i j
  | .defect j => q P.defect_max - q (1 / 2) * y.al j - q (1 / 2) * y.al (partnerT j) -
      XvG y j (partnerT j)
  | .amax j => y.al 0 - y.al j
  | .sum i j => y.al i + y.al j + q 2 * XvG y i j
  | .diff i j => y.al i + y.al j - q 2 * XvG y i j
  | .one => 1
  | .a_hi => q P.a_hi - y.al 0
  | .a_lo => y.al 0 - q P.a_lo
  | .t_lo => TG y - q P.t_lo
  | .t_hi => q (P.rho ^ 2) - TG y
  | .t24 => q 24 * y.al 0 - TG y
  | .sigma => q P.sigma_max - pairSumG y

/-- `link` over `R`. -/
def linkG (y : YG R) (i j : Fin 24) : R :=
  if i = j then y.al i - q (1 / 4) * y.al i ^ 2 - ∑ a, y.c i a ^ 2
  else XvG y i j - (∑ a, ∑ b, q (ffQ i a j b) * (y.c i a * y.c j b)) +
    q (1 / 2) * y.al j * utauG y j i + q (1 / 2) * y.al i * utauG y i j -
    q (uuQ i j / 4) * (y.al i * y.al j)

/-- `G` over `R`. -/
def GG (y : YG R) : R :=
  1 + ∑ r, ∑ a, y.c r a ^ 2 + ∑ r, y.al r ^ 2 + ∑ i, ∑ j, if i < j then y.X i j ^ 2 else 0

/-- `zval` over `R`, for a rational matrix `Z`. -/
def zvalG (y : YG R) (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℚ) : R :=
  ∑ i, ∑ j, q (Z i j) * XvG y (p i) (p j)

/-- `Qd` over `R`, for rational parameters and coefficients. -/
def QdG (P : RowPQ) (D : RowDataQ) (y : YG R) : R :=
  (D.prods.map fun x => q x.2.2 * (fvalG P y x.1 * fvalG P y x.2.1)).sum +
  (D.zs.map fun z => fvalG P y z.1 * zvalG y z.2.1 z.2.2).sum +
  (D.cs.map fun w => q w.2.2 * (y.al w.1 * y.al w.2.1 - XvG y w.1 w.2.1 ^ 2)).sum +
  (D.links.map fun l => q l.2.2 * linkG y l.1 l.2.1).sum

/-- `γ − t + ŝG − Q`, which the identity of a class A certificate shows to be nonnegative at every
stationary point. -/
def RG (P : RowPQ) (D : RowDataQ) (y : YG R) : R := q P.gamma - TG y + q P.s * GG y - QdG P D y

end Gen

/-- The index set of the coordinates `X_ij`, `i < j`. -/
abbrev Pr := {p : Fin 24 × Fin 24 // p.1 < p.2}

/-- The variables of the reduced coordinate space: `c′` (66), `α` (24), `X_{i<j}` (276). -/
abbrev Var := Fin 66 ⊕ Fin 24 ⊕ Pr

/-- The entries `⟨f_{r,a}, Ω_kl u_r⟩` of the stationarity equations. -/
def omQ (k l : Fin 4) (r : Fin 24) (a : Fin 3) : ℚ :=
    ((frI r a k * ckI r l - frI r a l * ckI r k : ℤ) : ℚ) / 4

/-- The stationarity matrix `S`, with rows indexed by `(k, l)`, zero unless `k < l`. -/
def Smat : Matrix (Fin 4 × Fin 4) (Fin 24 × Fin 3) ℚ :=
    fun kl ra => if kl.1 < kl.2 then omQ kl.1 kl.2 ra.1 ra.2 else 0

/-- The point `y = (B c′, α, X)` with polynomial coordinates. -/
noncomputable def yPoly (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) : YG (MvPolynomial Var ℚ) where
  c j a := ∑ f, C (B (j, a) f) * X (Sum.inl f)
  al r := X (Sum.inr (Sum.inl r))
  X i j := if h : i < j then X (Sum.inr (Sum.inr ⟨(i, j), h⟩)) else 0

/-- The vector `z = (1, c′, α, X)` of polynomial coordinates. -/
noncomputable def zP : Option Var → MvPolynomial Var ℚ
  | none => 1
  | some v => X v

/-- The main condition of `CheckAC`: the stationarity equations are solved as `c = Bc′`, and
`γ − t + ŝG − Q` at `y = (Bc′, α, X)` is `zᵗAz` with `A − κLLᵗ` weakly diagonally dominant. -/
def TestE (P : RowPQ) (D : RowDataQ) : Prop :=
  ∃ (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) (E : Matrix (Fin 66) (Fin 24 × Fin 3) ℚ)
    (M : Matrix (Fin 24 × Fin 3) (Fin 4 × Fin 4) ℚ), 1 - B * E = M * Smat ∧
  ∃ A : Matrix (Option Var) (Option Var) ℚ, (∀ a b, A a b = A b a) ∧
    RG P D (yPoly B) = ∑ a, ∑ b, C (A a b) * zP a * zP b ∧
  ∃ (L : Matrix (Option Var) (Option Var) ℤ) (Pexp : ℤ),
    ∀ i,
      offAbs (A - (4 : ℚ) ^ (-Pexp) • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i ≤
      (A - (4 : ℚ) ^ (-Pexp) • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i i

/-- The check of a class A identity on its rational parameters `P` and coefficients `D`. -/
structure CheckAC (P : RowPQ) (D : RowDataQ) : Prop where
  /-- The multipliers of the products of forms are nonnegative. -/
  prods_nn : ∀ x ∈ D.prods, 0 ≤ x.2.2
  /-- The forms in the products satisfy their side conditions. -/
  prods_ok : ∀ x ∈ D.prods, NameOK P.toReal x.1 ∧ NameOK P.toReal x.2.1
  /-- Every `Z̃` is `M·diag(d)·Mᵗ` with `d ≥ 0`. -/
  zs_ldl : ∀ z ∈ D.zs, ∃ (M : Matrix (Fin 24) (Fin 24) ℚ) (d : Fin 24 → ℚ), (∀ k, 0 ≤ d k) ∧
    ∀ i j, z.2.2 i j = ∑ k, M i k * d k * M j k
  /-- The forms multiplying the `Z̃` satisfy their side conditions. -/
  zs_ok : ∀ z ∈ D.zs, NameOK P.toReal z.1
  /-- The weights of the Cauchy–Schwarz terms are nonnegative. -/
  cs_nn : ∀ w ∈ D.cs, 0 ≤ w.2.2
  /-- The identity, with the stationarity equations solved. -/
  testE : TestE P D

/-- Cell row `low_t-0.36-0.3844_a-0.07-0.075.json`. -/
noncomputable def cell0 : RowP :=
  { rho := (31 / 50 : ℝ),
    a_lo := (7 / 100 : ℝ),
    a_hi := (3 / 40 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (3 / 20 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.015-0.04.json`. -/
noncomputable def cell1 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (3 / 200 : ℝ),
    a_hi := (1 / 25 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (2 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.04-0.05.json`. -/
noncomputable def cell2 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (1 / 25 : ℝ),
    a_hi := (1 / 20 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (1 / 10 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.05-0.06.json`. -/
noncomputable def cell3 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (1 / 20 : ℝ),
    a_hi := (3 / 50 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (3 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.06-0.065.json`. -/
noncomputable def cell4 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (3 / 50 : ℝ),
    a_hi := (13 / 200 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (13 / 100 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.065-0.07.json`. -/
noncomputable def cell5 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (13 / 200 : ℝ),
    a_hi := (7 / 100 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (7 / 50 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.075-0.08.json`. -/
noncomputable def cell6 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (3 / 40 : ℝ),
    a_hi := (2 / 25 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (4 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.08-0.09.json`. -/
noncomputable def cell7 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (2 / 25 : ℝ),
    a_hi := (9 / 100 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (9 / 50 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.09-0.1.json`. -/
noncomputable def cell8 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (9 / 100 : ℝ),
    a_hi := (1 / 10 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (1 / 5 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.1-0.12.json`. -/
noncomputable def cell9 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (1 / 10 : ℝ),
    a_hi := (3 / 25 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (6 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.12-0.16.json`. -/
noncomputable def cell10 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (3 / 25 : ℝ),
    a_hi := (4 / 25 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (8 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.16-0.2.json`. -/
noncomputable def cell11 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (4 / 25 : ℝ),
    a_hi := (1 / 5 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (2 / 5 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.2-0.3.json`. -/
noncomputable def cell12 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (1 / 5 : ℝ),
    a_hi := (3 / 10 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (256 / 625 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.36-0.4096_a-0.3-0.4096.json`. -/
noncomputable def cell13 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (3 / 10 : ℝ),
    a_hi := (256 / 625 : ℝ),
    t_lo := (9 / 25 : ℝ),
    defect_max := (256 / 625 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (89 / 250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.3844-0.4096_a-0.07-0.075.json`. -/
noncomputable def cell14 : RowP :=
  { rho := (16 / 25 : ℝ),
    a_lo := (7 / 100 : ℝ),
    a_hi := (3 / 40 : ℝ),
    t_lo := (961 / 2500 : ℝ),
    defect_max := (3 / 20 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (951 / 2500 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4356_a-0.05-0.06.json`. -/
noncomputable def cell15 : RowP :=
  { rho := (33 / 50 : ℝ),
    a_lo := (1 / 20 : ℝ),
    a_hi := (3 / 50 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (3 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4356_a-0.075-0.08.json`. -/
noncomputable def cell16 : RowP :=
  { rho := (33 / 50 : ℝ),
    a_lo := (3 / 40 : ℝ),
    a_hi := (2 / 25 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (4 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.017-0.04.json`. -/
noncomputable def cell17 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (17 / 1000 : ℝ),
    a_hi := (1 / 25 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (2 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.04-0.05.json`. -/
noncomputable def cell18 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (1 / 25 : ℝ),
    a_hi := (1 / 20 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (1 / 10 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.06-0.065.json`. -/
noncomputable def cell19 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (3 / 50 : ℝ),
    a_hi := (13 / 200 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (13 / 100 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.065-0.07.json`. -/
noncomputable def cell20 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (13 / 200 : ℝ),
    a_hi := (7 / 100 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (7 / 50 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.07-0.075.json`. -/
noncomputable def cell21 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (7 / 100 : ℝ),
    a_hi := (3 / 40 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (3 / 20 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.08-0.09.json`. -/
noncomputable def cell22 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (2 / 25 : ℝ),
    a_hi := (9 / 100 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (9 / 50 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.09-0.1.json`. -/
noncomputable def cell23 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (9 / 100 : ℝ),
    a_hi := (1 / 10 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (1 / 5 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.1-0.12.json`. -/
noncomputable def cell24 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (1 / 10 : ℝ),
    a_hi := (3 / 25 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (6 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.12-0.16.json`. -/
noncomputable def cell25 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (3 / 25 : ℝ),
    a_hi := (4 / 25 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (8 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.16-0.2.json`. -/
noncomputable def cell26 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (4 / 25 : ℝ),
    a_hi := (1 / 5 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (2 / 5 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.2-0.3.json`. -/
noncomputable def cell27 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (1 / 5 : ℝ),
    a_hi := (3 / 10 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (289 / 625 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4096-0.4624_a-0.3-0.4624.json`. -/
noncomputable def cell28 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (3 / 10 : ℝ),
    a_hi := (289 / 625 : ℝ),
    t_lo := (256 / 625 : ℝ),
    defect_max := (289 / 625 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (507 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4356-0.4489_a-0.075-0.0775.json`. -/
noncomputable def cell29 : RowP :=
  { rho := (67 / 100 : ℝ),
    a_lo := (3 / 40 : ℝ),
    a_hi := (31 / 400 : ℝ),
    t_lo := (1089 / 2500 : ℝ),
    defect_max := (31 / 200 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (1079 / 2500 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4356-0.4489_a-0.0775-0.08.json`. -/
noncomputable def cell30 : RowP :=
  { rho := (67 / 100 : ℝ),
    a_lo := (31 / 400 : ℝ),
    a_hi := (2 / 25 : ℝ),
    t_lo := (1089 / 2500 : ℝ),
    defect_max := (4 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (1079 / 2500 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4356-0.4624_a-0.05-0.06.json`. -/
noncomputable def cell31 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (1 / 20 : ℝ),
    a_hi := (3 / 50 : ℝ),
    t_lo := (1089 / 2500 : ℝ),
    defect_max := (3 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (1079 / 2500 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4489-0.4624_a-0.075-0.08.json`. -/
noncomputable def cell32 : RowP :=
  { rho := (17 / 25 : ℝ),
    a_lo := (3 / 40 : ℝ),
    a_hi := (2 / 25 : ℝ),
    t_lo := (4489 / 10000 : ℝ),
    defect_max := (4 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (4449 / 10000 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.019-0.04.json`. -/
noncomputable def cell33 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (19 / 1000 : ℝ),
    a_hi := (1 / 25 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (2 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.04-0.05.json`. -/
noncomputable def cell34 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (1 / 25 : ℝ),
    a_hi := (1 / 20 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (1 / 10 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.05-0.06.json`. -/
noncomputable def cell35 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (1 / 20 : ℝ),
    a_hi := (3 / 50 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (3 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.06-0.065.json`. -/
noncomputable def cell36 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (3 / 50 : ℝ),
    a_hi := (13 / 200 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (13 / 100 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.065-0.07.json`. -/
noncomputable def cell37 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (13 / 200 : ℝ),
    a_hi := (7 / 100 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (7 / 50 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.07-0.075.json`. -/
noncomputable def cell38 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (7 / 100 : ℝ),
    a_hi := (3 / 40 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (3 / 20 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.075-0.08.json`. -/
noncomputable def cell39 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (3 / 40 : ℝ),
    a_hi := (2 / 25 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (4 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.08-0.085.json`. -/
noncomputable def cell40 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (2 / 25 : ℝ),
    a_hi := (17 / 200 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (17 / 100 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.085-0.09.json`. -/
noncomputable def cell41 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (17 / 200 : ℝ),
    a_hi := (9 / 100 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (9 / 50 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.09-0.1.json`. -/
noncomputable def cell42 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (9 / 100 : ℝ),
    a_hi := (1 / 10 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (1 / 5 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.1-0.12.json`. -/
noncomputable def cell43 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (1 / 10 : ℝ),
    a_hi := (3 / 25 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (6 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.12-0.16.json`. -/
noncomputable def cell44 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (3 / 25 : ℝ),
    a_hi := (4 / 25 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (8 / 25 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.16-0.2.json`. -/
noncomputable def cell45 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (4 / 25 : ℝ),
    a_hi := (1 / 5 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (2 / 5 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.2-0.3.json`. -/
noncomputable def cell46 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (1 / 5 : ℝ),
    a_hi := (3 / 10 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (49 / 100 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- Cell row `low_t-0.4624-0.49_a-0.3-0.49.json`. -/
noncomputable def cell47 : RowP :=
  { rho := (7 / 10 : ℝ),
    a_lo := (3 / 10 : ℝ),
    a_hi := (49 / 100 : ℝ),
    t_lo := (289 / 625 : ℝ),
    defect_max := (49 / 100 : ℝ),
    sigma_max := (0 : ℝ),
    gamma := (573 / 1250 : ℝ),
    s := (1 / 2000 : ℝ) }

/-- The 48 cell rows. -/
noncomputable def cellP : Fin 48 → RowP
  | ⟨0, _⟩ => cell0
  | ⟨1, _⟩ => cell1
  | ⟨2, _⟩ => cell2
  | ⟨3, _⟩ => cell3
  | ⟨4, _⟩ => cell4
  | ⟨5, _⟩ => cell5
  | ⟨6, _⟩ => cell6
  | ⟨7, _⟩ => cell7
  | ⟨8, _⟩ => cell8
  | ⟨9, _⟩ => cell9
  | ⟨10, _⟩ => cell10
  | ⟨11, _⟩ => cell11
  | ⟨12, _⟩ => cell12
  | ⟨13, _⟩ => cell13
  | ⟨14, _⟩ => cell14
  | ⟨15, _⟩ => cell15
  | ⟨16, _⟩ => cell16
  | ⟨17, _⟩ => cell17
  | ⟨18, _⟩ => cell18
  | ⟨19, _⟩ => cell19
  | ⟨20, _⟩ => cell20
  | ⟨21, _⟩ => cell21
  | ⟨22, _⟩ => cell22
  | ⟨23, _⟩ => cell23
  | ⟨24, _⟩ => cell24
  | ⟨25, _⟩ => cell25
  | ⟨26, _⟩ => cell26
  | ⟨27, _⟩ => cell27
  | ⟨28, _⟩ => cell28
  | ⟨29, _⟩ => cell29
  | ⟨30, _⟩ => cell30
  | ⟨31, _⟩ => cell31
  | ⟨32, _⟩ => cell32
  | ⟨33, _⟩ => cell33
  | ⟨34, _⟩ => cell34
  | ⟨35, _⟩ => cell35
  | ⟨36, _⟩ => cell36
  | ⟨37, _⟩ => cell37
  | ⟨38, _⟩ => cell38
  | ⟨39, _⟩ => cell39
  | ⟨40, _⟩ => cell40
  | ⟨41, _⟩ => cell41
  | ⟨42, _⟩ => cell42
  | ⟨43, _⟩ => cell43
  | ⟨44, _⟩ => cell44
  | ⟨45, _⟩ => cell45
  | ⟨46, _⟩ => cell46
  | ⟨47, _⟩ => cell47
  | ⟨_ + 48, h⟩ => absurd h (by omega)

/-- Ladder row `low_ladder_rho-0.6.json`. -/
noncomputable def ladder1 : RowP :=
  { rho := (3 / 5 : ℝ),
    a_lo := (0 : ℝ),
    a_hi := (9 / 25 : ℝ),
    t_lo := (0 : ℝ),
    defect_max := (9 / 25 : ℝ),
    sigma_max := (9 / 25 : ℝ),
    gamma := (74836789269 / 500000000000 : ℝ),
    s := (1 / 200 : ℝ) }

/-- Ladder row `low_ladder_rho-0.45.json`. -/
noncomputable def ladder2 : RowP :=
  { rho := (9 / 20 : ℝ),
    a_lo := (0 : ℝ),
    a_hi := (81 / 400 : ℝ),
    t_lo := (0 : ℝ),
    defect_max := (81 / 400 : ℝ),
    sigma_max := (81 / 400 : ℝ),
    gamma := (7088605609 / 100000000000 : ℝ),
    s := (1 / 200 : ℝ) }

/-- Ladder row `low_ladder_rho-0.3.json`. -/
noncomputable def ladder3 : RowP :=
  { rho := (3 / 10 : ℝ),
    a_lo := (0 : ℝ),
    a_hi := (9 / 100 : ℝ),
    t_lo := (0 : ℝ),
    defect_max := (9 / 100 : ℝ),
    sigma_max := (9 / 100 : ℝ),
    gamma := (27133174933 / 500000000000 : ℝ),
    s := (1 / 200 : ℝ) }

/-- A class A identity of Section D.6 with the real parameters `P` has a rational certificate:
rational parameters equal to `P`, the shift included, and coefficients that pass the check
`CheckAC`. -/
def ARowDataCheck (P : RowP) : Prop :=
  ∃ q d, RowPQ.toReal q = P ∧ CheckAC q d

/-- The rational certificates of the 48 class A identities on cells and of the three along
`ρ = 3/5, 9/20, 3/10`. -/
def CapADataCheck : Prop :=
  (∀ k : Fin 48, ARowDataCheck (cellP k)) ∧
    ARowDataCheck ladder1 ∧ ARowDataCheck ladder2 ∧ ARowDataCheck ladder3


/-! ### The rational parameters of the 51 row files (generated) -/

/-- The row file `low_t-0.36-0.3844_a-0.07-0.075.json`, parameters as rationals (generated). -/
def cell0Q : RowPQ where
  rho := (31 / 50 : ℚ)
  a_lo := (7 / 100 : ℚ)
  a_hi := (3 / 40 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (3 / 20 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.015-0.04.json`, parameters as rationals (generated). -/
def cell1Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (3 / 200 : ℚ)
  a_hi := (1 / 25 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (2 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.04-0.05.json`, parameters as rationals (generated). -/
def cell2Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (1 / 25 : ℚ)
  a_hi := (1 / 20 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (1 / 10 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.05-0.06.json`, parameters as rationals (generated). -/
def cell3Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (1 / 20 : ℚ)
  a_hi := (3 / 50 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (3 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.06-0.065.json`, parameters as rationals (generated). -/
def cell4Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (3 / 50 : ℚ)
  a_hi := (13 / 200 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (13 / 100 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.065-0.07.json`, parameters as rationals (generated). -/
def cell5Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (13 / 200 : ℚ)
  a_hi := (7 / 100 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (7 / 50 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.075-0.08.json`, parameters as rationals (generated). -/
def cell6Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (3 / 40 : ℚ)
  a_hi := (2 / 25 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (4 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.08-0.09.json`, parameters as rationals (generated). -/
def cell7Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (2 / 25 : ℚ)
  a_hi := (9 / 100 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (9 / 50 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.09-0.1.json`, parameters as rationals (generated). -/
def cell8Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (9 / 100 : ℚ)
  a_hi := (1 / 10 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (1 / 5 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.1-0.12.json`, parameters as rationals (generated). -/
def cell9Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (1 / 10 : ℚ)
  a_hi := (3 / 25 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (6 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.12-0.16.json`, parameters as rationals (generated). -/
def cell10Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (3 / 25 : ℚ)
  a_hi := (4 / 25 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (8 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.16-0.2.json`, parameters as rationals (generated). -/
def cell11Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (4 / 25 : ℚ)
  a_hi := (1 / 5 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (2 / 5 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.2-0.3.json`, parameters as rationals (generated). -/
def cell12Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (1 / 5 : ℚ)
  a_hi := (3 / 10 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (256 / 625 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.36-0.4096_a-0.3-0.4096.json`, parameters as rationals (generated). -/
def cell13Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (3 / 10 : ℚ)
  a_hi := (256 / 625 : ℚ)
  t_lo := (9 / 25 : ℚ)
  defect_max := (256 / 625 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (89 / 250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.3844-0.4096_a-0.07-0.075.json`, parameters as rationals (generated). -/
def cell14Q : RowPQ where
  rho := (16 / 25 : ℚ)
  a_lo := (7 / 100 : ℚ)
  a_hi := (3 / 40 : ℚ)
  t_lo := (961 / 2500 : ℚ)
  defect_max := (3 / 20 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (951 / 2500 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4356_a-0.05-0.06.json`, parameters as rationals (generated). -/
def cell15Q : RowPQ where
  rho := (33 / 50 : ℚ)
  a_lo := (1 / 20 : ℚ)
  a_hi := (3 / 50 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (3 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4356_a-0.075-0.08.json`, parameters as rationals (generated). -/
def cell16Q : RowPQ where
  rho := (33 / 50 : ℚ)
  a_lo := (3 / 40 : ℚ)
  a_hi := (2 / 25 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (4 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.017-0.04.json`, parameters as rationals (generated). -/
def cell17Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (17 / 1000 : ℚ)
  a_hi := (1 / 25 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (2 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.04-0.05.json`, parameters as rationals (generated). -/
def cell18Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (1 / 25 : ℚ)
  a_hi := (1 / 20 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (1 / 10 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.06-0.065.json`, parameters as rationals (generated). -/
def cell19Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (3 / 50 : ℚ)
  a_hi := (13 / 200 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (13 / 100 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.065-0.07.json`, parameters as rationals (generated). -/
def cell20Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (13 / 200 : ℚ)
  a_hi := (7 / 100 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (7 / 50 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.07-0.075.json`, parameters as rationals (generated). -/
def cell21Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (7 / 100 : ℚ)
  a_hi := (3 / 40 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (3 / 20 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.08-0.09.json`, parameters as rationals (generated). -/
def cell22Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (2 / 25 : ℚ)
  a_hi := (9 / 100 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (9 / 50 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.09-0.1.json`, parameters as rationals (generated). -/
def cell23Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (9 / 100 : ℚ)
  a_hi := (1 / 10 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (1 / 5 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.1-0.12.json`, parameters as rationals (generated). -/
def cell24Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (1 / 10 : ℚ)
  a_hi := (3 / 25 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (6 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.12-0.16.json`, parameters as rationals (generated). -/
def cell25Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (3 / 25 : ℚ)
  a_hi := (4 / 25 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (8 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.16-0.2.json`, parameters as rationals (generated). -/
def cell26Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (4 / 25 : ℚ)
  a_hi := (1 / 5 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (2 / 5 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.2-0.3.json`, parameters as rationals (generated). -/
def cell27Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (1 / 5 : ℚ)
  a_hi := (3 / 10 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (289 / 625 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4096-0.4624_a-0.3-0.4624.json`, parameters as rationals (generated). -/
def cell28Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (3 / 10 : ℚ)
  a_hi := (289 / 625 : ℚ)
  t_lo := (256 / 625 : ℚ)
  defect_max := (289 / 625 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (507 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4356-0.4489_a-0.075-0.0775.json`, parameters as rationals (generated). -/
def cell29Q : RowPQ where
  rho := (67 / 100 : ℚ)
  a_lo := (3 / 40 : ℚ)
  a_hi := (31 / 400 : ℚ)
  t_lo := (1089 / 2500 : ℚ)
  defect_max := (31 / 200 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (1079 / 2500 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4356-0.4489_a-0.0775-0.08.json`, parameters as rationals (generated). -/
def cell30Q : RowPQ where
  rho := (67 / 100 : ℚ)
  a_lo := (31 / 400 : ℚ)
  a_hi := (2 / 25 : ℚ)
  t_lo := (1089 / 2500 : ℚ)
  defect_max := (4 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (1079 / 2500 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4356-0.4624_a-0.05-0.06.json`, parameters as rationals (generated). -/
def cell31Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (1 / 20 : ℚ)
  a_hi := (3 / 50 : ℚ)
  t_lo := (1089 / 2500 : ℚ)
  defect_max := (3 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (1079 / 2500 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4489-0.4624_a-0.075-0.08.json`, parameters as rationals (generated). -/
def cell32Q : RowPQ where
  rho := (17 / 25 : ℚ)
  a_lo := (3 / 40 : ℚ)
  a_hi := (2 / 25 : ℚ)
  t_lo := (4489 / 10000 : ℚ)
  defect_max := (4 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (4449 / 10000 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.019-0.04.json`, parameters as rationals (generated). -/
def cell33Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (19 / 1000 : ℚ)
  a_hi := (1 / 25 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (2 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.04-0.05.json`, parameters as rationals (generated). -/
def cell34Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (1 / 25 : ℚ)
  a_hi := (1 / 20 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (1 / 10 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.05-0.06.json`, parameters as rationals (generated). -/
def cell35Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (1 / 20 : ℚ)
  a_hi := (3 / 50 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (3 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.06-0.065.json`, parameters as rationals (generated). -/
def cell36Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (3 / 50 : ℚ)
  a_hi := (13 / 200 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (13 / 100 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.065-0.07.json`, parameters as rationals (generated). -/
def cell37Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (13 / 200 : ℚ)
  a_hi := (7 / 100 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (7 / 50 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.07-0.075.json`, parameters as rationals (generated). -/
def cell38Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (7 / 100 : ℚ)
  a_hi := (3 / 40 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (3 / 20 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.075-0.08.json`, parameters as rationals (generated). -/
def cell39Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (3 / 40 : ℚ)
  a_hi := (2 / 25 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (4 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.08-0.085.json`, parameters as rationals (generated). -/
def cell40Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (2 / 25 : ℚ)
  a_hi := (17 / 200 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (17 / 100 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.085-0.09.json`, parameters as rationals (generated). -/
def cell41Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (17 / 200 : ℚ)
  a_hi := (9 / 100 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (9 / 50 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.09-0.1.json`, parameters as rationals (generated). -/
def cell42Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (9 / 100 : ℚ)
  a_hi := (1 / 10 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (1 / 5 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.1-0.12.json`, parameters as rationals (generated). -/
def cell43Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (1 / 10 : ℚ)
  a_hi := (3 / 25 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (6 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.12-0.16.json`, parameters as rationals (generated). -/
def cell44Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (3 / 25 : ℚ)
  a_hi := (4 / 25 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (8 / 25 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.16-0.2.json`, parameters as rationals (generated). -/
def cell45Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (4 / 25 : ℚ)
  a_hi := (1 / 5 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (2 / 5 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.2-0.3.json`, parameters as rationals (generated). -/
def cell46Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (1 / 5 : ℚ)
  a_hi := (3 / 10 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (49 / 100 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_t-0.4624-0.49_a-0.3-0.49.json`, parameters as rationals (generated). -/
def cell47Q : RowPQ where
  rho := (7 / 10 : ℚ)
  a_lo := (3 / 10 : ℚ)
  a_hi := (49 / 100 : ℚ)
  t_lo := (289 / 625 : ℚ)
  defect_max := (49 / 100 : ℚ)
  sigma_max := (0 : ℚ)
  gamma := (573 / 1250 : ℚ)
  s := (1 / 2000 : ℚ)

/-- The row file `low_ladder_rho-0.6.json`, parameters as rationals (generated). -/
def ladder1Q : RowPQ where
  rho := (3 / 5 : ℚ)
  a_lo := (0 : ℚ)
  a_hi := (9 / 25 : ℚ)
  t_lo := (0 : ℚ)
  defect_max := (9 / 25 : ℚ)
  sigma_max := (9 / 25 : ℚ)
  gamma := (74836789269 / 500000000000 : ℚ)
  s := (1 / 200 : ℚ)

/-- The row file `low_ladder_rho-0.45.json`, parameters as rationals (generated). -/
def ladder2Q : RowPQ where
  rho := (9 / 20 : ℚ)
  a_lo := (0 : ℚ)
  a_hi := (81 / 400 : ℚ)
  t_lo := (0 : ℚ)
  defect_max := (81 / 400 : ℚ)
  sigma_max := (81 / 400 : ℚ)
  gamma := (7088605609 / 100000000000 : ℚ)
  s := (1 / 200 : ℚ)

/-- The row file `low_ladder_rho-0.3.json`, parameters as rationals (generated). -/
def ladder3Q : RowPQ where
  rho := (3 / 10 : ℚ)
  a_lo := (0 : ℚ)
  a_hi := (9 / 100 : ℚ)
  t_lo := (0 : ℚ)
  defect_max := (9 / 100 : ℚ)
  sigma_max := (9 / 100 : ℚ)
  gamma := (27133174933 / 500000000000 : ℚ)
  s := (1 / 200 : ℚ)

/-- The 48 cell rows, as rationals. -/
def cellPQ : Fin 48 → RowPQ :=
  ![cell0Q, cell1Q, cell2Q, cell3Q, cell4Q, cell5Q, cell6Q, cell7Q, cell8Q, cell9Q, cell10Q,
    cell11Q, cell12Q, cell13Q, cell14Q, cell15Q, cell16Q, cell17Q, cell18Q, cell19Q,
    cell20Q, cell21Q, cell22Q, cell23Q, cell24Q, cell25Q, cell26Q, cell27Q, cell28Q,
    cell29Q, cell30Q, cell31Q, cell32Q, cell33Q, cell34Q, cell35Q, cell36Q, cell37Q,
    cell38Q, cell39Q, cell40Q, cell41Q, cell42Q, cell43Q, cell44Q, cell45Q, cell46Q, cell47Q]

/-- The rational parameters of the 48 cell files are the package's `cellP`. -/
theorem cellPQ_toReal (k : Fin 48) : (cellPQ k).toReal = cellP k := by
  fin_cases k <;>
    simp only [cellPQ, cellP, RowPQ.toReal, cell0Q, cell1Q, cell2Q, cell3Q, cell4Q, cell5Q,
      cell6Q, cell7Q, cell8Q, cell9Q, cell10Q, cell11Q, cell12Q, cell13Q, cell14Q, cell15Q,
      cell16Q, cell17Q, cell18Q, cell19Q, cell20Q, cell21Q, cell22Q, cell23Q, cell24Q,
      cell25Q, cell26Q, cell27Q, cell28Q, cell29Q, cell30Q, cell31Q, cell32Q, cell33Q,
      cell34Q, cell35Q, cell36Q, cell37Q, cell38Q, cell39Q, cell40Q, cell41Q, cell42Q,
      cell43Q, cell44Q, cell45Q, cell46Q, cell47Q,
      cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9, cell10,
      cell11, cell12, cell13, cell14, cell15, cell16, cell17, cell18, cell19,
      cell20, cell21, cell22, cell23, cell24, cell25, cell26, cell27, cell28,
      cell29, cell30, cell31, cell32, cell33, cell34, cell35, cell36, cell37,
      cell38, cell39, cell40, cell41, cell42, cell43, cell44, cell45, cell46,
      cell47] <;>
    norm_num

/-- The rational parameters of the three ladder files are the package's `ladder1`–`ladder3`. -/
theorem ladderQ_toReal :
    ladder1Q.toReal = ladder1 ∧ ladder2Q.toReal = ladder2 ∧ ladder3Q.toReal = ladder3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [RowPQ.toReal, ladder1Q, ladder2Q, ladder3Q, ladder1, ladder2, ladder3] <;> norm_num

/-- On every cell and ladder row, the side condition `NameOK` of a form reduces to the adjacency
of the two roots for a cap, and to `σ ≠ 0` (a ladder row) for the opposite-sum form: the partner
forms are admissible with the rows' constants (test 4 of the deposit's `FORMATS.md`). -/
theorem nameOK_of_cap (P : RowP)
    (hP : P ∈ Set.range cellP ∪ {ladder1, ladder2, ladder3}) (n : FName)
    (hn : ∀ i j, n = .cap i j → ∑ k, ckI i k * ckI j k = 2)
    (hs : n = .sigma → P.sigma_max ≠ 0) : NameOK P n := by
  have hd : min (P.rho ^ 2) (2 * P.a_hi) ≤ P.defect_max ∧
      (P.sigma_max = 0 ∨ P.rho ^ 2 ≤ P.sigma_max) := by
    rcases hP with ⟨k, rfl⟩ | hP
    · fin_cases k <;>
        simp only [cellP, cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8,
          cell9, cell10,
      cell11, cell12, cell13, cell14, cell15, cell16, cell17, cell18, cell19,
      cell20, cell21, cell22, cell23, cell24, cell25, cell26, cell27, cell28,
      cell29, cell30, cell31, cell32, cell33, cell34, cell35, cell36, cell37,
      cell38, cell39, cell40, cell41, cell42, cell43, cell44, cell45, cell46,
      cell47] <;> norm_num
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl | rfl <;>
        simp only [ladder1, ladder2, ladder3] <;> norm_num
  cases n with
  | cap i j => exact hn i j rfl
  | defect _ => exact hd.1
  | sigma => exact hd.2.resolve_left (hs rfl)
  | _ => trivial

/-- **Reduction of `captureA` to rational checks.** `CapADataCheck` holds as soon as each of the
51 row files' rational parameters has coefficients passing `CheckAC`. -/
theorem capADataCheck_of_rat (hc : ∀ k, ∃ d, CheckAC (cellPQ k) d)
    (h1 : ∃ d, CheckAC ladder1Q d) (h2 : ∃ d, CheckAC ladder2Q d)
    (h3 : ∃ d, CheckAC ladder3Q d) : CapADataCheck := by
  obtain ⟨e1, e2, e3⟩ := ladderQ_toReal
  obtain ⟨d1, c1⟩ := h1
  obtain ⟨d2, c2⟩ := h2
  obtain ⟨d3, c3⟩ := h3
  refine ⟨fun k => ?_, ⟨_, d1, e1, c1⟩, ⟨_, d2, e2, c2⟩, ⟨_, d3, e3, c3⟩⟩
  obtain ⟨d, c⟩ := hc k
  exact ⟨_, d, cellPQ_toReal k, c⟩

end SpherePackingDimensionFour.Capture
