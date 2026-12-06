/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Wilson's theorem modulo `p^2` from Faulhaber polynomials

Statements from Claire Levaillant, "Wilson's Theorem Modulo `p^2` Derived from Faulhaber
Polynomials", *INTEGERS* 24 (2024), Article A87
(<https://math.colgate.edu/~integers/vol24.html>).

All statements are proved and re-exported from `MathlibExt.NumberTheory.WilsonFermatQuotient`,
`MathlibExt.NumberTheory.WilsonFaulhaberHenselDigit`,
`MathlibExt.NumberTheory.WilsonFaulhaberCoefficients`,
`MathlibExt.NumberTheory.WilsonFermatQuotientCubeDigits`,
`MathlibExt.NumberTheory.WilsonFermatQuotientCubePowerSums`, and
`MathlibExt.NumberTheory.WilsonGlaisherCongruence`.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.NumberTheory.FermatQuotient
public import MathlibExt.NumberTheory.WilsonFermatQuotient
public import MathlibExt.NumberTheory.WilsonFaulhaberHenselDigit
public import MathlibExt.NumberTheory.WilsonFaulhaberCoefficients
public import MathlibExt.NumberTheory.WilsonFermatQuotientCubeDigits
public import MathlibExt.NumberTheory.WilsonFermatQuotientCubePowerSums
public import MathlibExt.NumberTheory.WilsonGlaisherCongruence
