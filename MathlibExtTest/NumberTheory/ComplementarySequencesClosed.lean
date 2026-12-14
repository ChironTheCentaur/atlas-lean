/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ComplementarySequencesClosed

namespace MetaMathlibExt

/--
info: 'MetaMathlibExt.nthNonValue_secondPolygonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nthNonValue_secondPolygonal

/--
info: 'MetaMathlibExt.nthNonValue_sumPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nthNonValue_sumPow

/--
info: 'MetaMathlibExt.nthNonValue_simplex_le_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nthNonValue_simplex_le_fifteen

/--
info: 'MetaMathlibExt.nthNonValue_simplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nthNonValue_simplex

end MetaMathlibExt
