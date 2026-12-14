/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexClosed

namespace MetaMathlibExt

/--
info: 'MetaMathlibExt.isLexMinimalExtensionOf_of_greedy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isLexMinimalExtensionOf_of_greedy

/--
info: 'MetaMathlibExt.isLexMinimalExtensionOf_periodic_of_monotoneOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isLexMinimalExtensionOf_periodic_of_monotoneOn

/--
info: 'MetaMathlibExt.isLexMinimalExtension_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isLexMinimalExtension_of_periodic

/--
info: 'MetaMathlibExt.IsLexMinimalExtensionOf.exists_nomid_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsLexMinimalExtensionOf.exists_nomid_eq_one

/--
info: 'MetaMathlibExt.IsLexMinimalExtension.binomidAverageCondition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsLexMinimalExtension.binomidAverageCondition

/--
info: 'MetaMathlibExt.IsBinomidIndex.isLexMinimalExtension_and_eventually_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBinomidIndex.isLexMinimalExtension_and_eventually_periodic

/--
info: 'MetaMathlibExt.infinite_setOf_prime_dvd_fibonomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms infinite_setOf_prime_dvd_fibonomial

end MetaMathlibExt
