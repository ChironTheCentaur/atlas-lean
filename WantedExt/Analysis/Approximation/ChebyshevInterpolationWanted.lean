/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.ChebyshevInterpolation
public import MathlibExt.Analysis.Approximation.ChebyshevLebesgue
public import MathlibExt.Analysis.Approximation.ChebyshevSeries
public import MathlibExt.Analysis.Approximation.Equioscillation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Chebyshev series and Chebyshev interpolation

The convergence theory of Chebyshev series and Chebyshev interpolants on `[-1, 1]`, as in
L. N. Trefethen, *Approximation Theory and Approximation Practice* (ATAP), SIAM, 2013.

All five theorems (`norm_chebCoeff_le_of_analytic`, `norm_sub_chebProj_le_of_analytic`,
`norm_sub_chebInterp_le_of_analytic`, `exists_equioscillates_of_continuousOn`, and
`abs_sub_chebInterp_le_of_near_best`) are proved in
`MathlibExt.Analysis.Approximation.ChebyshevInterpolation` and re-exported here under the same
namespace `MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

end MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
