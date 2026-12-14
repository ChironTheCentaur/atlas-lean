/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Infinite sums involving powers of gibonacci polynomials

Statements from Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024.

All theorems previously requested in this module are proved in
`MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsClosed` and re-exported below.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.FibonacciPolynomialOddPowerSub
public import MathlibExt.NumberTheory.GibonacciPolynomialEvenPowerOddIndex
public import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeEvenIndex
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.GibonacciPolynomialEvenPowerEvenIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsFibPolyPowEvenSub
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex
public import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsClosed
