/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChiralRational

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuChiralRational

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.det_chiralFloquetMatrix_eq_chiralChambers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_chiralFloquetMatrix_eq_chiralChambers

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_chiral_rational_interval_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_chiral_rational_interval_cover

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_chiral_rational_interval_cover_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_chiral_rational_interval_cover_int

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuChiralRational
