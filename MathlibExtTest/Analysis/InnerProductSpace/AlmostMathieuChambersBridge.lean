/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChambersBridge

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuChambersBridge

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.almostMathieuCLM_eq_almostMathieuOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms almostMathieuCLM_eq_almostMathieuOp

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_ten_martini_nonempty_compact_perfect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ten_martini_nonempty_compact_perfect

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.isTotallyDisconnected_of_volume_real_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTotallyDisconnected_of_volume_real_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.isHermitian_floquetMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isHermitian_floquetMatrix

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.mem_spectrum_almostMathieuCLM_of_chambersQ_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_spectrum_almostMathieuCLM_of_chambersQ_le_two

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuChambersBridge
