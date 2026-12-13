/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingSectorCapstone

namespace StatMech.Ising.Criticality.Bootstrap3D.SectorCapstoneTest

open StatMech.Ising.Criticality.Bootstrap3D.SectorCapstone

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.SectorCapstone.IsingIslandSlabExclusions.toSectorClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsingIslandSlabExclusions.toSectorClosed

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.SectorCapstone.isingIsland_six_exponents_of_sector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isingIsland_six_exponents_of_sector

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.SectorCapstone.isingIsland_universality_separation_of_sector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isingIsland_universality_separation_of_sector

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.SectorCapstone.three_dim_ising_sector_unified_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_dim_ising_sector_unified_capstone

-- Exact scaling relation checks at the numerical 3D Ising point `(0.5181489, 1.412625)`.
example : alpha (1412625 / 1000000) + 3 * nu (1412625 / 1000000) = 2 :=
  josephson_hyperscaling _

example : alpha (1412625 / 1000000) + 2 * beta (5181489 / 10000000) (1412625 / 1000000) +
    gamma (5181489 / 10000000) (1412625 / 1000000) = 2 :=
  rushbrooke_scaling _ _

example : gamma (5181489 / 10000000) (1412625 / 1000000) =
    beta (5181489 / 10000000) (1412625 / 1000000) *
      (delta (5181489 / 10000000) - 1) :=
  widom_scaling (by norm_num)

example : 3 * (delta (5181489 / 10000000) - 1) / (delta (5181489 / 10000000) + 1) =
    2 - eta (5181489 / 10000000) :=
  buckingham_gunton (by norm_num)

-- Non-vacuity check: the numerical 3D Ising point lies strictly inside the target box.
example : boxSLo < (5181489 : ℝ) / 10000000 ∧ (5181489 : ℝ) / 10000000 ≤ frameSHi ∧
    boxELo < (1412625 : ℝ) / 1000000 ∧ (1412625 : ℝ) / 1000000 < boxEHi := by
  unfold boxSLo frameSHi boxELo boxEHi
  norm_num

-- Planted negative control: 4D Gaussian (0.5, 1.0) is outside the closed target box.
example : ¬ (boxSLo < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < boxSHi ∧ boxELo < (1 : ℝ) ∧ (1 : ℝ) < boxEHi) := by
  unfold boxSLo
  norm_num

end StatMech.Ising.Criticality.Bootstrap3D.SectorCapstoneTest
