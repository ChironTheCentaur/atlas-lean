/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.MinkowskiCaratheodoryWanted

namespace MathlibExtTest.Geometry.MinkowskiCaratheodory

open MathlibExt.Geometry.MinkowskiCaratheodoryWanted.ConvexGeometry

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {x : E} (hscomp : IsCompact s) (hsconv : Convex ℝ s) (hx : x ∈ s) :
    ∃ t : Finset E,
      (↑t : Set E) ⊆ s.extremePoints ℝ ∧
      t.card ≤ Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (↑t : Set E) :=
  mem_convexHull_finset_extremePoints_of_mem_compact_convex hscomp hsconv hx

/--
info: 'MathlibExt.Geometry.MinkowskiCaratheodoryWanted.ConvexGeometry.mem_convexHull_finset_extremePoints_of_mem_compact_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_convexHull_finset_extremePoints_of_mem_compact_convex

end MathlibExtTest.Geometry.MinkowskiCaratheodory
