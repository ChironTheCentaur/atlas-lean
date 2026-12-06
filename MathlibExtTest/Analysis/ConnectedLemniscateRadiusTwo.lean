/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import WantedExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted

open MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted

example : connectedLemniscateInDiscRadiusTwo :=
  connectedLemniscateInDiscRadiusTwo_holds

/--
info: 'MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted.connectedLemniscateInDiscRadiusTwo_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms connectedLemniscateInDiscRadiusTwo_holds
