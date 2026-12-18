/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Weights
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

open D4Packing.Capture.Files

open MvPolynomial SA Matrix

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
