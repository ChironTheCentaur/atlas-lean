/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.Control.RecursiveLeastSquaresWanted

/-! # Tests for RLS strong consistency and logarithmic regret -/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Control.RecursiveLeastSquaresConvergence

/--
info: 'MathlibExt.Analysis.Control.RecursiveLeastSquaresWanted.rls_error_sq_le_log_div_lambdaMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Control.RecursiveLeastSquaresWanted.rls_error_sq_le_log_div_lambdaMin

/--
info: 'MathlibExt.Analysis.Control.RecursiveLeastSquaresWanted.rls_regret_sum_le_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Control.RecursiveLeastSquaresWanted.rls_regret_sum_le_log

end MathlibExtTest.Analysis.Control.RecursiveLeastSquaresConvergence
