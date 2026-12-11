/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumset
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumsetInt
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumsetZMod
public import MathlibExt.Combinatorics.Additive.DiasDaSilvaHamidoune
public import MathlibExt.Combinatorics.Additive.LevIteratedSumset
public import MathlibExt.Combinatorics.Additive.NathansonRestrictedSumset
public import MathlibExt.Combinatorics.Additive.PlagneMinNsmul
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
public import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTerms
public import MathlibExt.Combinatorics.Additive.VosperNsmul

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise

/-- **Restricted twofold sumset of {0, 1, 2}.** In the integers, the restricted sumset
$2^{\wedge}\{0, 1, 2\}$, the set of sums of two distinct elements of $\{0, 1, 2\}$, equals
$\{1, 2, 3\}$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Section 1 (definition of `h^A`). -/
theorem restrictedSumset_two_zero_one_two :
    restrictedSumset 2 ({0, 1, 2} : Finset ℤ) = {1, 2, 3} := by
  decide

/-- **Example of a sumset with at least two distinct terms.** In the integers, the set of sums of
three elements of $\{0, 1, 2\}$, repetitions allowed, in which at least two distinct elements
occur is $3^{(\ge 2)}\{0, 1, 2\} = \{1, 2, 3, 4, 5\}$; the sums $0$ and $6$ need a single
repeated term.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Section 1, Definition 1. -/
theorem atLeastDistinctSumset_three_two_zero_one_two :
    atLeastDistinctSumset 3 2 ({0, 1, 2} : Finset ℤ) = {1, 2, 3, 4, 5} := by
  decide

end

end MetaMathlibExt
