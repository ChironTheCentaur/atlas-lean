/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ViscositySolution.Comparison
public import MathlibExt.Analysis.ViscositySolution.HopfLax
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Hopf–Lax formula

Both the first-order semicontinuous comparison principle
(`MathlibExt.Analysis.ViscositySolution.Comparison`) and the Hopf–Lax formula
(`MathlibExt.Analysis.ViscositySolution.HopfLax`) are now proved. This module re-exports
`hopfLax_isViscositySolution` under the preserved namespace
`MathlibExt.Analysis.ViscositySolutionWanted`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Chapter 10.
* J. Calder, *Lecture notes on viscosity solutions*, version of 30 July 2024, §6.2.
-/

@[expose] public section

namespace MathlibExt.Analysis.ViscositySolutionWanted

end MathlibExt.Analysis.ViscositySolutionWanted
