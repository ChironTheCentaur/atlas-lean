/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Combinatorics.CayleyConnectedWanted

namespace MathlibExtTest.Combinatorics.CayleyConnected

open MathlibExt.Combinatorics.CayleyConnectedWanted.Combinatorics

example {G : Type*} [Group G] (S : Set G) :
    (SimpleGraph.mulCayley S).Connected ↔ Subgroup.closure S = ⊤ :=
  mulCayley_connected_iff_closure_eq_top S

/--
info: 'MathlibExt.Combinatorics.CayleyConnectedWanted.Combinatorics.mulCayley_connected_iff_closure_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulCayley_connected_iff_closure_eq_top

end MathlibExtTest.Combinatorics.CayleyConnected
