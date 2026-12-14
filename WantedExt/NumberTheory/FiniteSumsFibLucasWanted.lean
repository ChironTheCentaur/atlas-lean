/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite sums involving Fibonacci and Lucas numbers

All statements from Fatima Zohra Bensaci, Rachid Boumahdi, and Laala Khaldi,
"Finite Sums Involving Fibonacci and Lucas Numbers", *Journal of Integer Sequences* 27 (2024),
Article 24.7.2, are now proved in `MathlibExt.NumberTheory.FiniteSumsFibLucasClosed`.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Bernoulli
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import MathlibExt.NumberTheory.BernoulliFibonacciExpansion
public import MathlibExt.NumberTheory.BernoulliFibonacciMultinomial
public import MathlibExt.NumberTheory.BernoulliFibonacciVanishing
public import MathlibExt.NumberTheory.EulerLucasBinomialSum
public import MathlibExt.NumberTheory.FiniteSumsFibLucasClosed
public import MathlibExt.NumberTheory.ForwardDiffPow
public import MathlibExt.NumberTheory.GenocchiNumber
public import MathlibExt.NumberTheory.LucasSequence
