/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.PowerSumMatrixWFormula

/-!
# Tests for power-sum trace formula and asymptotic equivalence
-/

namespace MathlibExtTest.LinearAlgebra.PowerSumMatrixWFormula

/--
info: 'MathlibExt.LinearAlgebra.PowerSumMatrixWanted.sum_pow_eq_W_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.LinearAlgebra.PowerSumMatrixWanted.sum_pow_eq_W_formula

/--
info: 'MathlibExt.LinearAlgebra.PowerSumMatrixWanted.sum_pow_isEquivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.LinearAlgebra.PowerSumMatrixWanted.sum_pow_isEquivalent

end MathlibExtTest.LinearAlgebra.PowerSumMatrixWFormula
