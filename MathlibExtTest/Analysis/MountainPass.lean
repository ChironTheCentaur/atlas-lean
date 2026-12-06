/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.MountainPassWanted

namespace MathlibExtTest.Analysis.MountainPass

open MathlibExt.Analysis.MountainPassWanted.Analysis.MountainPassProblem

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hps : PalaisSmale f)
    {a b : E} {ε r : ℝ} (hmr : MountainRange f a b ε r) :
    ∃ x : E, IsCriticalPoint f x ∧
      f x = mountainPassLevel f a b ∧ ε ≤ mountainPassLevel f a b :=
  mountain_pass f hf hps hmr

/--
info: 'MathlibExt.Analysis.MountainPassWanted.Analysis.MountainPassProblem.mountain_pass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mountain_pass

end MathlibExtTest.Analysis.MountainPass
