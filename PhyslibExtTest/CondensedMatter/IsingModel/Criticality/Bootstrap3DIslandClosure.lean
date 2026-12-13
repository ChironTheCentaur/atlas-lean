/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIslandClosure
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIslandCellIneqs
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DIslandClosure`

* Types of the closure theorems and of the top slab (covered by landed tiles alone).
* Controls on the singleton system at the 3D Ising point `(0.5181489, 1.412625)`: gluing does
  not manufacture an exclusion through that point, and each uncovered cell of `IslandHoles`
  misses it.
* `#guard_msgs` axiom checks for the glue lemmas and the closure theorems.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DIslandClosure

open StatMech.Ising.Criticality.Bootstrap3D

example (P : IslandHoles.{0, 0}) :
    MixedIslandEnclosure
      (isingIslandSysPDE (isingMixedODE.{0, 0} 15 (by decide)))
      islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi :=
  isingIsland_enclosure_of_holes P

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

/-- Control: every uncovered cell of `IslandHoles` (bottom cells, then left cells) misses the
3D Ising point, so the singleton system excludes each of them; the closure is not vacuous on
that system. -/
example :
    SlabExcluded isingCenterPoint (517 / 1000) (41367 / 80000) (11187 / 8000) (7 / 5) ∧
      SlabExcluded isingCenterPoint (517 / 1000) (20687 / 40000) (22359 / 16000) (559 / 400) ∧
      SlabExcluded isingCenterPoint (517 / 1000) (5177 / 10000) (349 / 250) (2793 / 2000) ∧
      SlabExcluded isingCenterPoint (82727 / 160000) (41367 / 80000)
        (11179 / 8000) (22359 / 16000) ∧
      SlabExcluded isingCenterPoint (41367 / 80000) (20687 / 40000)
        (5589 / 4000) (22359 / 16000) ∧
      SlabExcluded isingCenterPoint (41367 / 80000) (10347 / 20000) (5593 / 4000) (7 / 5) ∧
      SlabExcluded isingCenterPoint (20687 / 40000) (10347 / 20000) (699 / 500) (5593 / 4000) ∧
      SlabExcluded isingCenterPoint (20687 / 40000) (3313 / 6400) (1397 / 1000) (559 / 400) ∧
      SlabExcluded isingCenterPoint (10347 / 20000) (3313 / 6400) (2797 / 2000) (7 / 5) ∧
      SlabExcluded isingCenterPoint (10347 / 20000) (5177 / 10000) (33187 / 24000) (2767 / 2000) ∧
      SlabExcluded isingCenterPoint (20701 / 40000) (41409 / 80000) (5591 / 4000) (699 / 500) ∧
      SlabExcluded isingCenterPoint (41409 / 80000) (5177 / 10000) (11181 / 8000) (699 / 500) ∧
      SlabExcluded isingCenterPoint (3313 / 6400) (5177 / 10000) (1397 / 1000) (11181 / 8000) ∧
      SlabExcluded isingCenterPoint (3313 / 6400) (324 / 625) (11187 / 8000) (7 / 5) ∧
      SlabExcluded isingCenterPoint (5177 / 10000) (324 / 625) (559 / 400) (11187 / 8000) ∧
      SlabExcluded isingCenterPoint (20729 / 40000) (82937 / 160000) (5587 / 4000) (1397 / 1000) ∧
      SlabExcluded isingCenterPoint (8293 / 16000) (82937 / 160000) (11173 / 8000) (5587 / 4000) ∧
      SlabExcluded isingCenterPoint (82937 / 160000) (324 / 625) (2793 / 2000) (1397 / 1000) ∧
      SlabExcluded isingCenterPoint (129 / 250) (1033 / 2000) (1379 / 1000) (4417 / 3200) ∧
      SlabExcluded isingCenterPoint (129 / 250) (517 / 1000) (4427 / 3200) (277 / 200) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro ds de h0 h1 h2 h3 ⟨rfl, rfl⟩ <;> norm_num at *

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
info: 'StatMech.Ising.Criticality.Bootstrap3D.ising_left_slab_excluded_of_holes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising_left_slab_excluded_of_holes

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.ising_bottom_slab_excluded_of_holes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising_bottom_slab_excluded_of_holes

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.ising_left_slab_of_holes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising_left_slab_of_holes

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.ising_bottom_slab_of_holes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising_bottom_slab_of_holes

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.isingIsland_enclosure_of_holes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isingIsland_enclosure_of_holes

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.isingIsland_capstone_of_holes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isingIsland_capstone_of_holes

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.not_isingMixedODE_of_cellIneq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isingMixedODE_of_cellIneq

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.slabExcluded_of_cellIneq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slabExcluded_of_cellIneq

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.isingIsland_capstone_of_cellIneqs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isingIsland_capstone_of_cellIneqs

end PhyslibExtTest.Criticality.Bootstrap3DIslandClosure
