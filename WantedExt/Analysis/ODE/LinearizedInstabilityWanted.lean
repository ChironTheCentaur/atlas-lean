/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lyapunov's indirect method: instability

Let `f : ℝⁿ → ℝⁿ` be `C¹` with `f(x⋆) = 0` and Jacobian matrix `A` at `x⋆`. If `A` has an
eigenvalue with positive real part, then `x⋆` is an unstable equilibrium of `x' = f(x)`.

This module re-exports `exists_unstable_of_hasFDerivAt`, proved in
`MathlibExt.Analysis.ODE.LinearizedInstability`, under the preserved namespace
`MathlibExt.Analysis.ODE.LinearizedInstabilityWanted`.
-/
module

public import MathlibExt.Analysis.ODE.LinearizedInstability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace MathlibExt.Analysis.ODE.LinearizedInstabilityWanted

end MathlibExt.Analysis.ODE.LinearizedInstabilityWanted
