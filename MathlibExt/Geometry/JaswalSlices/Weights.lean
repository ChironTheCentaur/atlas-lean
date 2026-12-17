/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The instance `saMv` and the definitions from `pevP1` to `WeightOK` are ported from
`D4Packing/Capture/Naturality.lean` and `D4Packing/Capture/Weights.lean` of M. Jaswal, "The sphere
packing problem in dimension 4" (2026), Lean package, doi:10.5281/zenodo.25255650, copyright (c)
2026 Manvir Jaswal, released under the Apache License 2.0; they are token-identical to the source
(checked by script). The lemmas are new.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Decode
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The allowed weights of the multipliers of Jaswal's slice certificates

The sums of squares of a certificate of Proposition 5.7 on triples and quadruples carry weights,
polynomials in the inner products. A weight `w` of family `k` is accepted (`WeightOK`) when `w = 0`
or `w = c·g` with `c ≥ 0` and `g` in a fixed list (`allowed1`, `allowed3`, `allowed4`). These
are the fields `w1`, `w3`, `w4` of Jaswal's `SliceCoeffCheck`.

New here: `scaleS c p` multiplies the coefficients of a file polynomial by `c`, and
`pev_scaleS` shows that it multiplies its value by `C c`, so `weightOK_of_scaleS` reduces
`WeightOK` of a weight that is a stored multiple of a reference polynomial to one identity per
reference polynomial.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open MvPolynomial SA Matrix

/-- Polynomials over `ℚ` as scalars of the certificates, with the constants from `ℚ`. -/
noncomputable instance saMv {σ : Type} : SA (MvPolynomial σ ℚ) := ⟨MvPolynomial.C⟩

local notation "aQ" => (1003 / 2000 : ℚ)

/-- The weight of a part of family 1 as a polynomial in one variable. -/
noncomputable def pevP1 (w : SPoly) : MvPolynomial (Fin 1) ℚ := pev w [X 0]
/-- The weight of a part of family 3 as a polynomial in the three inner products. -/
noncomputable def pevP3 (w : SPoly) : MvPolynomial (Fin 3) ℚ := pev w [X 0, X 1, X 2]
/-- The weight of a part of family 4 as a polynomial in the six inner products. -/
noncomputable def pevP4 (w : SPoly) : MvPolynomial (Fin 6) ℚ := pev w [X 0, X 1, X 2, X 3, X 4, X 5]

/-- `[[1,a,b],[a,1,c],[b,c,1]]`. -/
def tri3 {R : Type*} [One R] (a b c : R) : Matrix (Fin 3) (Fin 3) R := !![1, a, b; a, 1, c; b, c, 1]

/-- The `3 × 3` matrix `T` with the variables as entries. -/
noncomputable def T3P : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) := tri3 (X 0) (X 1) (X 2)

/-- The `4 × 4` matrix `T` with the variables as entries. -/
noncomputable def T4P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 6) ℚ) :=
  !![1, X 0, X 1, X 2; X 0, 1, X 3, X 4; X 1, X 3, 1, X 5; X 2, X 4, X 5, 1]

/-- The edge factor `(x + 1)(a − x)`. -/
noncomputable def edgeF {σ : Type} (i : σ) : MvPolynomial σ ℚ := (X i + 1) * (C aQ - X i)

/-- The allowed weights of family 1. -/
noncomputable def allowed1 : List (MvPolynomial (Fin 1) ℚ) := [1]

/-- The allowed weights of family 3. -/
noncomputable def allowed3 : List (MvPolynomial (Fin 3) ℚ) :=
  [1, T3P.det] ++ (List.range 3).map fun c =>
    Multiset.esymm (↑[(edgeF 0 : MvPolynomial (Fin 3) ℚ), edgeF 1,
        edgeF 2] : Multiset (MvPolynomial (Fin 3) ℚ)) (c + 1)

/-- The four `3 × 3` principal minors of `T`. -/
noncomputable def minors4 : List (MvPolynomial (Fin 6) ℚ) :=
  [(tri3 (X 0) (X 1) (X 3)).det, (tri3 (X 0) (X 2) (X 4)).det, (tri3 (X 1) (X 2) (X 5)).det,
    (tri3 (X 3) (X 4) (X 5)).det]

/-- The allowed weights of family 4. -/
noncomputable def allowed4 : List (MvPolynomial (Fin 6) ℚ) :=
  [1, T4P.det] ++
    (List.range 6).map (fun c => Multiset.esymm
      (↑[(edgeF 0 : MvPolynomial (Fin 6) ℚ), edgeF 1, edgeF 2, edgeF 3, edgeF 4,
          edgeF 5] : Multiset (MvPolynomial (Fin 6) ℚ)) (c + 1)) ++
    (List.range 4).map (fun c => Multiset.esymm (↑minors4 : Multiset (MvPolynomial (Fin 6) ℚ))
      (c + 1))

/-- An accepted weight: `0` or a nonnegative multiple of an allowed weight. -/
def WeightOK {σ : Type} (allowed : List (MvPolynomial σ ℚ)) (P : MvPolynomial σ ℚ) : Prop :=
  P = 0 ∨ ∃ c : ℚ, 0 ≤ c ∧ ∃ g ∈ allowed, P = C c * g

/-! ### Stored multiples of a reference polynomial -/

/-- The file polynomial `p` with its coefficients multiplied by `c`. -/
def scaleS (c : ℚ) (p : SPoly) : SPoly := p.map fun ce => (c * ce.1, ce.2)

lemma foldl_pev_scaleS {σ : Type} (c : ℚ) (xs : List (MvPolynomial σ ℚ)) :
    ∀ (p : SPoly) (a : MvPolynomial σ ℚ),
      (scaleS c p).foldl (fun acc ce =>
          acc + ofRat ce.1 * (xs.zip ce.2).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1))
        (C c * a) =
      C c * p.foldl (fun acc ce =>
          acc + ofRat ce.1 * (xs.zip ce.2).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1)) a
  | [], a => rfl
  | ce :: p, a => by
    simp only [scaleS, List.map_cons, List.foldl_cons] at *
    rw [← foldl_pev_scaleS c xs p]
    congr 1
    change C c * a + C (c * ce.1) * _ = C c * (a + C ce.1 * _)
    rw [C_mul]; ring

lemma pev_scaleS {σ : Type} (c : ℚ) (p : SPoly) (xs : List (MvPolynomial σ ℚ)) :
    pev (scaleS c p) xs = C c * pev p xs := by
  unfold pev
  have h0 : (ofRat 0 : MvPolynomial σ ℚ) = C c * ofRat 0 := by
    change C 0 = C c * C 0; simp
  conv_lhs => rw [h0]
  rw [foldl_pev_scaleS]

/-- A weight that is a stored nonnegative multiple of a reference polynomial whose value is an
allowed polynomial passes `WeightOK`. -/
lemma weightOK_of_scaleS {σ : Type} {allowed : List (MvPolynomial σ ℚ)}
    {xs : List (MvPolynomial σ ℚ)} {w g : SPoly} {c : ℚ} (hc : 0 ≤ c) (hw : w = scaleS c g)
    (hg : pev g xs ∈ allowed) : WeightOK allowed (pev w xs) :=
  Or.inr ⟨c, hc, pev g xs, hg, by rw [hw, pev_scaleS]⟩

end MathlibExt.Geometry.JaswalSlices
