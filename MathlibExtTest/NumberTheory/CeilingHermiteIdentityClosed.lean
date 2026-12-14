/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CeilingHermiteIdentityClosed

namespace MetaMathlibExt

/--
info: 'MetaMathlibExt.tverbergSum_eq_inclExclLikeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergSum_eq_inclExclLikeSum

/--
info: 'MetaMathlibExt.tverbergSum_floor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergSum_floor_bounds

/--
info: 'MetaMathlibExt.inclExclLikeSum_floor_extrema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inclExclLikeSum_floor_extrema

/--
info: 'MetaMathlibExt.inclExclLikeSum_round_extrema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inclExclLikeSum_round_extrema

/--
info: 'MetaMathlibExt.inclExclLikeSum_roundDown_extrema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inclExclLikeSum_roundDown_extrema

/--
info: 'MetaMathlibExt.tverbergSum_ceil_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergSum_ceil_bounds

/--
info: 'MetaMathlibExt.tverbergSum_roundDown_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergSum_roundDown_bounds

/--
info: 'MetaMathlibExt.tverbergTailSum_ceil_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergTailSum_ceil_two_bounds

/--
info: 'MetaMathlibExt.tverbergTailSum_ceil_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergTailSum_ceil_bounds

/--
info: 'MetaMathlibExt.tverbergPartialSum_round_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergPartialSum_round_two_bounds

/--
info: 'MetaMathlibExt.tverbergTailSum_roundDown_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tverbergTailSum_roundDown_two_bounds

end MetaMathlibExt
