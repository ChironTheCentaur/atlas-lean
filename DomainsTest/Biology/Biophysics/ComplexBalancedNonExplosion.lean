/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ComplexBalancedNonExplosion

set_option autoImplicit false

namespace DomainsTest.Biology.Biophysics.ComplexBalancedNonExplosion

open Domains.Biology.Biophysics.ComplexBalancedNonExplosion

/--
info: 'Domains.Biology.Biophysics.ComplexBalancedNonExplosion.ae_tendsto_jumpTime_of_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_tendsto_jumpTime_of_invariant

/--
info: 'Domains.Biology.Biophysics.ComplexBalancedNonExplosion.ae_tendsto_jumpTime_of_stationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_tendsto_jumpTime_of_stationary

/--
info: 'Domains.Biology.Biophysics.ComplexBalancedNonExplosion.ae_tendsto_jumpTime_of_isComplexBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_tendsto_jumpTime_of_isComplexBalanced

end DomainsTest.Biology.Biophysics.ComplexBalancedNonExplosion
