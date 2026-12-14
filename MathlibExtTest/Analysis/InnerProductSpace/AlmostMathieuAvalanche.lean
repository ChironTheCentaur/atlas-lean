/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuAvalanche

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.sl2SVD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sl2SVD

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.frobenius_sq_mul_eq_svd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frobenius_sq_mul_eq_svd

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.det_finMatProd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_finMatProd

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.avalanche_principle_sl2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avalanche_principle_sl2

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuAvalanche
