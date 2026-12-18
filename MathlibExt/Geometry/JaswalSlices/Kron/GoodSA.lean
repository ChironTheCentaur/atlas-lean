/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Kron.L1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Naturality

/-!
# Bounds of Jaswal's polynomials written over `SA`

Jaswal writes the sums of squares and the identity columns of a certificate once over any type
with `+`, `−`, `×` and the rationals (`SA`). Bounds (`Bnd`) form such a type, and so do pairs
`(P, b)` of a polynomial and bounds that it satisfies (`GP σ`). Both projections of `GP σ` respect
the operations (`SAHom`), so Jaswal's naturality lemmas (`SAHom.map_sosFam`, `map_gIdg`, `map_h3`,
`map_pW`, ...) show that any of his functions, computed on bounds, bounds the same function
computed on polynomials (`good_of_GP`). The bounds are computable, so the kernel evaluates them.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.Kron

open MvPolynomial D4Packing.Capture.Files SA

/-- Bounds with Jaswal's operations: a sum or difference adds, a product multiplies. -/
instance instSABnd : SA Bnd where
  add := Bnd.add
  mul := Bnd.mul
  sub := Bnd.add
  ofRat := Bnd.ofRat

/-- Polynomials paired with bounds they satisfy. -/
def GP (σ : Type) : Type := {p : MvPolynomial σ ℚ × Bnd // Good p.2 p.1}

variable {σ : Type}

noncomputable instance instSAGP : SA (GP σ) where
  add a b := ⟨(a.1.1 + b.1.1, a.1.2.add b.1.2), a.2.add b.2⟩
  mul a b := ⟨(a.1.1 * b.1.1, a.1.2.mul b.1.2), a.2.mul b.2⟩
  sub a b := ⟨(a.1.1 - b.1.1, a.1.2.add b.1.2), a.2.sub b.2⟩
  ofRat q := ⟨(C q, Bnd.ofRat q), Good.C q⟩

/-- The polynomial of a pair. -/
def GP.poly (a : GP σ) : MvPolynomial σ ℚ := a.1.1
/-- The bounds of a pair. -/
def GP.bnd (a : GP σ) : Bnd := a.1.2

lemma GP.good (a : GP σ) : Good a.bnd a.poly := a.2

lemma saHom_poly : SAHom (GP.poly : GP σ → MvPolynomial σ ℚ) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma saHom_bnd : SAHom (GP.bnd : GP σ → Bnd) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The variable `X i` with its bounds. -/
noncomputable def GP.X (i : σ) : GP σ := ⟨(MvPolynomial.X i, ⟨1, 1, 1⟩), Good.X i⟩

/-- Transfer: if `F` commutes with both projections, the bounds computed by `F` bound the
polynomial computed by `F`. -/
lemma good_of_GP {P : MvPolynomial σ ℚ} {b : Bnd} (a : GP σ) (hP : a.poly = P)
    (hb : a.bnd = b) : Good b P := hP ▸ hb ▸ a.good

end MathlibExt.Geometry.JaswalSlices.Kron
