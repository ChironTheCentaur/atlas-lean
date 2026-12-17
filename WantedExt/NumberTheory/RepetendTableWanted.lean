/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Repetend tables

All statements from R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26, are now proved: the ones closed earlier in the modules imported
below, the remaining 29 in `MathlibExt.NumberTheory.RepetendTableClosed`.
-/
module

public import MathlibExt.NumberTheory.RepetendTable
public import MathlibExt.NumberTheory.RepetendTable.BaseShift
public import MathlibExt.NumberTheory.RepetendTable.DigitDifference
public import MathlibExt.NumberTheory.RepetendTable.TwoRowColumns
public import MathlibExt.NumberTheory.RepetendTable.InverseColumns
public import MathlibExt.NumberTheory.RepetendTable.InversePairs
public import MathlibExt.NumberTheory.RepetendTable.LastDigit
public import MathlibExt.NumberTheory.RepetendTable.OrderCount
public import MathlibExt.NumberTheory.RepetendTable.OrderSix
public import MathlibExt.NumberTheory.RepetendTable.PrimePowerValuation
public import MathlibExt.Analysis.Series.InversePowerTail
public import MathlibExt.NumberTheory.RepetendTableSmallBaseConstraint
public import MathlibExt.NumberTheory.RepetendTableClosed
