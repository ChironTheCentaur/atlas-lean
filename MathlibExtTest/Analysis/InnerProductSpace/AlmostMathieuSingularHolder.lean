/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSingularHolder

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuSingularHolder

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_odd_dirichlet_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_odd_dirichlet_approx

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_uniform_chiralWeight_sum_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_chiralWeight_sum_ge

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_chiral_singular_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_chiral_singular_approx

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_odd_rational_chiral_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_odd_rational_chiral_approx

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuSingularHolder
