/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuHolder

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuHolder

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_approx_eigen_of_mem_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_approx_eigen_of_mem_spectrum

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_mem_spectrum_dist_le_of_approx_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_mem_spectrum_dist_le_of_approx_eigen

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_phase_mem_spectrum_dist_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_phase_mem_spectrum_dist_le_holder

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_mem_spectrum_dist_le_holder_of_irrational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_mem_spectrum_dist_le_holder_of_irrational

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuHolder
