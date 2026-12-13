/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MyhillBackAndForth
import WantedExt.TheoryOfComputation.MyhillBackAndForth

set_option autoImplicit false

namespace CslibTest.Decidability.MyhillBackAndForth

/--
info: 'Cslib.Decidability.oneOneEquiv_to_recursiveIsomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Decidability.oneOneEquiv_to_recursiveIsomorphic

/--
info: 'Cslib.MyhillBackAndForthWanted.myhill_back_and_forth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.MyhillBackAndForthWanted.myhill_back_and_forth

end CslibTest.Decidability.MyhillBackAndForth
