/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FisherReproductiveValue

/-! # Tests for Fisher's reproductive value -/

namespace DomainsTest.Biology.Ecology.FisherReproductiveValue

open Domains.Biology.Ecology.FisherReproductiveValue

/-- info: 'Domains.Biology.Ecology.FisherReproductiveValue.reproductiveValue_zero_and_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms reproductiveValue_zero_and_hasDerivAt

/-- info: 'Domains.Biology.Ecology.FisherReproductiveValue.totalReproductiveValue_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms totalReproductiveValue_eq

end DomainsTest.Biology.Ecology.FisherReproductiveValue
