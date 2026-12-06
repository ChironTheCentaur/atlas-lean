/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Algebra.OppenheimWanted

namespace MathlibExtTest.Algebra.Oppenheim

open MathlibExt.Algebra.OppenheimWanted.LinearAlgebra
open scoped MatrixOrder Matrix

example {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * ∏ i, B i i ≤ (A ⊙ B).det :=
  oppenheim_inequality hA hB

/--
info: 'MathlibExt.Algebra.OppenheimWanted.LinearAlgebra.oppenheim_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oppenheim_inequality

end MathlibExtTest.Algebra.Oppenheim
