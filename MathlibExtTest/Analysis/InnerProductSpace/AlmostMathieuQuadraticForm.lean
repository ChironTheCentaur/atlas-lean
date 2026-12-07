/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuQuadraticForm

/-!
# Tests for the quadratic form of the almost Mathieu operator

* Axiom audits for the shift adjoint, the discrete Dirichlet factorization and energy, the
  almost Mathieu energy identity, the Rayleigh-quotient bounds, and the eigenvalue window.
* The eigenvalue window specialised to `|V| ≤ 2 |λ|` gives `-2 |λ| - 2 ≤ E ≤ 2 |λ| + 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.adjoint_bilateralBackwardCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_bilateralBackwardCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.discreteDirichlet_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discreteDirichlet_factorization

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.inner_discreteNegLaplacian_eq_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_discreteNegLaplacian_eq_norm_sq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.re_inner_almostMathieuCLM_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_almostMathieuCLM_eq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.re_inner_almostMathieuCLM_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_almostMathieuCLM_bounds

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.eigenvalue_bounds_of_potential_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_bounds_of_potential_bounds

/-- Every `ℓ²` eigenvalue of `H_{α, λ, θ}` lies in `[-2 |λ| - 2, 2 |λ| + 2]`. -/
example {α coupling θ E : ℝ} {u : EllTwo} (hu : u ≠ 0)
    (heig : almostMathieuCLM α coupling θ u = (E : ℂ) • u) :
    -(2 * |coupling|) - 2 ≤ E ∧ E ≤ 2 * |coupling| + 2 :=
  eigenvalue_bounds_of_potential_bounds hu
    (fun n => neg_le_of_abs_le (abs_almostMathieuPotential_le α coupling θ n))
    (fun n => le_of_abs_le (abs_almostMathieuPotential_le α coupling θ n)) heig

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
