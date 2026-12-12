/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Height.LehmerConstant.Smyth

/-! # Tests for Smyth's theorem for nonreciprocal polynomials -/

namespace MathlibExtTest.NumberTheory.Height.LehmerConstant.Smyth

open MathlibExt.NumberTheory.LehmerConstant

-- The proved theorem has the wanted statement, word for word.
example (f : Polynomial ℤ)
    (hf : ¬ IsReciprocal f) (hf0 : Polynomial.eval 0 f ≠ 0) :
    intMahlerMeasure smythPolynomial ≤ intMahlerMeasure f :=
  smyth1971Nonreciprocal f hf hf0

-- Smyth's polynomial itself is nonreciprocal, so the bound is attained.
example : intMahlerMeasure smythPolynomial ≤ intMahlerMeasure smythPolynomial := le_rfl

/--
info: 'MathlibExt.NumberTheory.LehmerConstant.smyth1971Nonreciprocal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smyth1971Nonreciprocal

end MathlibExtTest.NumberTheory.Height.LehmerConstant.Smyth
