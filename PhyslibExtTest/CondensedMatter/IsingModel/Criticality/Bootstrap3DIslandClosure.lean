/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIslandClosure
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DIslandClosure`

* Types of the closure theorems and of the top slab (covered by landed tiles alone).
* Controls on the singleton system at the 3D Ising point `(0.5181489, 1.412625)`: gluing does
  not manufacture an exclusion through that point, and each of the five pending boxes misses it.
* `#guard_msgs` axiom checks for the glue lemmas and the closure theorems.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DIslandClosure

open StatMech.Ising.Criticality.Bootstrap3D

example (P : IslandPendingBoxes.{0, 0}) :
    MixedIslandEnclosure
      (isingIslandSysPDE (isingMixedODE.{0, 0} 15 (by decide)))
      islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi :=
  isingIsland_enclosure_of_pending P

example :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{0, 0} 15 (by decide)))
      islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50) :=
  ising_top_slab_excluded.{0, 0}

/-- Singleton system at the physical 3D Ising point `(0.5181489, 1.412625)`. -/
def isingCenterPoint (ds de : ℝ) : Prop :=
  ds = (5181489 : ℝ) / 10000000 ∧ de = (1412625 : ℝ) / 1000000

/-- Control: the glue lemma does not manufacture exclusions. Gluing along `Δ_ε = 1.41` the two
halves of a slab through the 3D Ising point, the lower half is excluded for the singleton
system but the glued slab is not. -/
example :
    SlabExcluded isingCenterPoint (517 / 1000) (5184 / 10000) (1 / 2) (141 / 100) ∧
      ¬ SlabExcluded isingCenterPoint (517 / 1000) (5184 / 10000) (1 / 2) (73 / 50) := by
  refine ⟨?_, fun h => h _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨rfl, rfl⟩⟩
  rintro ds de - - - h ⟨-, rfl⟩
  norm_num at h

/-- Control: the five pending boxes all miss the 3D Ising point, so the singleton system
excludes each of them; the closure is not vacuous on that system. -/
example :
    SlabExcluded isingCenterPoint (517 / 1000) (324 / 625) (6 / 5) (7 / 5) ∧
      SlabExcluded isingCenterPoint (253 / 500) (509 / 1000) (23 / 20) (127 / 100) ∧
      SlabExcluded isingCenterPoint (509 / 1000) (64 / 125) (23 / 20) (133 / 100) ∧
      SlabExcluded isingCenterPoint (64 / 125) (103 / 200) (6 / 5) (69 / 50) ∧
      SlabExcluded isingCenterPoint (103 / 200) (517 / 1000) (6 / 5) (141 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro ds de h0 h1 h2 h3 ⟨rfl, rfl⟩ <;> norm_num at *

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.slabExcluded_glue_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms slabExcluded_glue_s

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.slabExcluded_glue_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms slabExcluded_glue_e

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.ising_top_slab_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising_top_slab_excluded

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.ising_left_slab_excluded_of_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising_left_slab_excluded_of_pending

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.ising_bottom_slab_excluded_of_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising_bottom_slab_excluded_of_pending

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.isingIsland_enclosure_of_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isingIsland_enclosure_of_pending

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.isingIsland_capstone_of_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isingIsland_capstone_of_pending

end PhyslibExtTest.Criticality.Bootstrap3DIslandClosure
