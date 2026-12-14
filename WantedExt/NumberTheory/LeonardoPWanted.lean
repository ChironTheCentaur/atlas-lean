/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# On generalized Leonardo `p`-numbers

Statements from Kantaphon Kuhapatanakul and Pongpol Ruankong
as presented in "On Generalized Leonardo `p`-Numbers",
*Journal of Integer Sequences* 27 (2024), Article 24.4.6
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Kuhapatanakul/kuha13.pdf>).

All wanted theorems previously declared here, together with `rMatrix`, are proved in
`MathlibExt.NumberTheory.LeonardoPClosed` and re-exported here under their original names.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPClosed
public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
public import MathlibExt.NumberTheory.LeonardoPFibonacciSum
