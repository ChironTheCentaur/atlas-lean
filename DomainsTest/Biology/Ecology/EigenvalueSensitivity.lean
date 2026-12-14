/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EigenvalueSensitivity

/-! # Tests for eigenvalue sensitivity and elasticity -/

namespace DomainsTest.Biology.Ecology.EigenvalueSensitivity

open Domains.Biology.Ecology.EigenvalueSensitivity

/-- info: 'Domains.Biology.Ecology.EigenvalueSensitivity.eigenvalue_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eigenvalue_sensitivity

/-- info: 'Domains.Biology.Ecology.EigenvalueSensitivity.sum_elasticities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_elasticities

end DomainsTest.Biology.Ecology.EigenvalueSensitivity
