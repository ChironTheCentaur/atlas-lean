/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The 2-complexity of even positive integers

Statements from Pengcheng Zhang, "The 2-Complexity of Even
Positive Integers", *INTEGERS* 24 (2024), Article A109
(<https://math.colgate.edu/~integers/vol24.html>).

All wanted results in this file have been proved in
`MathlibExt.NumberTheory.TwoComplexityClosed` and the sibling `TwoComplexity*` modules.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.TwoComplexityClosed
public import MathlibExt.NumberTheory.TwoComplexityLowerBound
public import MathlibExt.NumberTheory.TwoComplexitySum
public import MathlibExt.NumberTheory.TwoComplexityComplexityLDecomp
public import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddOneIff
public import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm
public import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow
public import MathlibExt.NumberTheory.TwoComplexityLogbTwoBounds
