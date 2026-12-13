/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.FiniteTraceDetermination

/-!
# Tests for finite trace determination (Deligne Lemma 2.9)
-/

namespace MathlibExtTest.LinearAlgebra.FiniteTraceDetermination

/--
info: 'MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted.charpoly_eq_of_trace_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted.charpoly_eq_of_trace_powers

/--
info: 'MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted.trace_powers_iff_linear_conjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted.trace_powers_iff_linear_conjugate

end MathlibExtTest.LinearAlgebra.FiniteTraceDetermination
