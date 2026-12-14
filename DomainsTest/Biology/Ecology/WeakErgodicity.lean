/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.WeakErgodicity

/-! # Tests for weak ergodicity and Hilbert projective contraction -/

namespace DomainsTest.Biology.Ecology.WeakErgodicity

open Domains.Biology.Ecology.WeakErgodicity

/-- info: 'Domains.Biology.Ecology.WeakErgodicity.hilbertMetric_forwardProduct_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hilbertMetric_forwardProduct_le

/-- info: 'Domains.Biology.Ecology.WeakErgodicity.tendsto_normalize_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_normalize_sub

end DomainsTest.Biology.Ecology.WeakErgodicity
