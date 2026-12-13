/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.HadamardCubeFibers

/-!
# Tests for order-six complex Hadamard cube-fiber cancellation
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.HadamardCubeFibers

/--
info: 'Matrix.sum_rowRatio_eq_zero_of_two_cube_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.sum_rowRatio_eq_zero_of_two_cube_values

end MathlibExtTest.LinearAlgebra.Matrix.HadamardCubeFibers
