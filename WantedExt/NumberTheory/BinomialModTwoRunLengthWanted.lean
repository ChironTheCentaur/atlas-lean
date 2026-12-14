/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.NarayanaSequence
public import MathlibExt.NumberTheory.BinomialParitySum
public import MathlibExt.NumberTheory.BinomialParitySumFive
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PadovanSequence
public import MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence
public import MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseAddSubSucc
public import MathlibExt.NumberTheory.BinomialModTwoRunLengthClosed

/-!
# Sums of products of binomial coefficients mod 2 as run length transforms

All eleven target theorems from Narad Rampersad and Max Wiebe, *Sums of Products of Binomial
Coefficients Mod 2 and 2-Regular Sequences*, INTEGERS 24 (2024), Article A73, are proved in
`MathlibExt.NumberTheory.BinomialModTwoRunLengthClosed` and re-exported here.
-/
