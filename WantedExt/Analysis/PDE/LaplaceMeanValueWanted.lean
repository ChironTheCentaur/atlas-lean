/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HarnackInequality
public import MathlibExt.Analysis.PDE.LaplaceMeanValue
public import MathlibExt.Analysis.PDE.LaplaceStrongMaximumPrinciple
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Harnack's inequality for harmonic functions

This module re-exports Harnack's inequality (`harnack_inequality`), proved in
`MathlibExt.Analysis.PDE.HarnackInequality`, alongside the ball mean-value property and its
converse (`MathlibExt.Analysis.PDE.LaplaceMeanValue`) and the strong maximum principle
(`MathlibExt.Analysis.PDE.LaplaceStrongMaximumPrinciple`).

## References

* M. Schmidt, *Partial Differential Equations*, lecture notes, Universität Mannheim, HWS 2025,
  Chapter 3 (Laplace equation),
  https://www.wim.uni-mannheim.de/media/Lehrstuehle/wim/schmidt/HWS2025/chapter_3.pdf: Mean Value
  Property 3.3, Harnack's Inequality 3.8 and Strong Maximum Principle 3.10.
* L. C. Evans, *Entropy and Partial Differential Equations*, lecture notes,
  https://math.berkeley.edu/~evans/entropy.and.PDE.pdf, Chapter IV.A.3, Theorem 3 (Harnack's
  inequality) and Corollary (strong maximum principle) for `-∑ (aⁱʲ u_{xᵢ})_{xⱼ} = 0`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.LaplaceMeanValueWanted

end MathlibExt.Analysis.PDE.LaplaceMeanValueWanted
