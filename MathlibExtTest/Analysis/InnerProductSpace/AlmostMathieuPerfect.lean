/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuPerfect

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuPerfect

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.shiftConjStarAlgHom_almostMathieuCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftConjStarAlgHom_almostMathieuCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.perfect_spectrum_almostMathieuCLM_of_irrational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perfect_spectrum_almostMathieuCLM_of_irrational

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.ten_martini_nonempty_compact_perfect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ten_martini_nonempty_compact_perfect

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuPerfect
