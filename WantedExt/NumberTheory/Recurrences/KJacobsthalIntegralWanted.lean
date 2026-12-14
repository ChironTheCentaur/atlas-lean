/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integral representations of k-Jacobsthal and k-Jacobsthal-Lucas numbers

Statements from Weerayuth Nilsrakoo and Achariya Nilsrakoo, "An Integral Representation of
k-Jacobsthal and k-Jacobsthal-Lucas Numbers", *INTEGERS* 25 (2025), Article A74
(<https://math.colgate.edu/~integers/z74/z74.pdf>).

All theorems previously requested in this module are proved in
`MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralClosed` and re-exported below.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.NumberTheory.Recurrences.JacobsthalOffsetIntegral
public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
public import MathlibExt.NumberTheory.Recurrences.KJacobsthalGeneratingFunction
public import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
public import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalCatalan
public import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralClosed
