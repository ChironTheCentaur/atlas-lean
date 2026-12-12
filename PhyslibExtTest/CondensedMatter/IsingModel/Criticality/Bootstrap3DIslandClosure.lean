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
    SlabExcluded isingCenterPoint (517 / 1000) (10347 / 20000) (2767 / 2000) (174 / 125) ∧
      SlabExcluded isingCenterPoint (517 / 1000) (5177 / 10000) (349 / 250) (2793 / 2000) ∧
      SlabExcluded isingCenterPoint (517 / 1000) (324 / 625) (6 / 5) (627 / 500) ∧
      SlabExcluded isingCenterPoint (517 / 1000) (324 / 625) (63 / 50) (33 / 25) ∧
      SlabExcluded isingCenterPoint (517 / 1000) (324 / 625) (33 / 25) (11 / 8) ∧
      SlabExcluded isingCenterPoint (517 / 1000) (324 / 625) (2793 / 2000) (7 / 5) ∧
      SlabExcluded isingCenterPoint (10347 / 20000) (5177 / 10000) (33187 / 24000) (174 / 125) ∧
      SlabExcluded isingCenterPoint (5177 / 10000) (324 / 625) (2767 / 2000) (174 / 125) ∧
      SlabExcluded isingCenterPoint (5177 / 10000) (324 / 625) (174 / 125) (557 / 400) ∧
      SlabExcluded isingCenterPoint (253 / 500) (5089 / 10000) (249 / 200) (127 / 100) ∧
      SlabExcluded isingCenterPoint (253 / 500) (509 / 1000) (23 / 20) (979 / 800) ∧
      SlabExcluded isingCenterPoint (509 / 1000) (64 / 125) (23 / 20) (979 / 800) ∧
      SlabExcluded isingCenterPoint (253 / 500) (509 / 1000) (979 / 800) (249 / 200) ∧
      SlabExcluded isingCenterPoint (509 / 1000) (64 / 125) (979 / 800) (31 / 25) ∧
      SlabExcluded isingCenterPoint (509 / 1000) (64 / 125) (31 / 25) (249 / 200) ∧
      SlabExcluded isingCenterPoint (64 / 125) (1027 / 2000) (979 / 800) (249 / 200) ∧
      SlabExcluded isingCenterPoint (5089 / 10000) (509 / 1000) (1007 / 800) (127 / 100) ∧
      SlabExcluded isingCenterPoint (5089 / 10000) (509 / 1000) (249 / 200) (1007 / 800) ∧
      SlabExcluded isingCenterPoint (509 / 1000) (64 / 125) (249 / 200) (1007 / 800) ∧
      SlabExcluded isingCenterPoint (64 / 125) (1027 / 2000) (249 / 200) (1007 / 800) ∧
      SlabExcluded isingCenterPoint (509 / 1000) (64 / 125) (41 / 32) (133 / 100) ∧
      SlabExcluded isingCenterPoint (509 / 1000) (64 / 125) (1007 / 800) (41 / 32) ∧
      SlabExcluded isingCenterPoint (64 / 125) (1027 / 2000) (1007 / 800) (41 / 32) ∧
      SlabExcluded isingCenterPoint (64 / 125) (2053 / 4000) (6 / 5) (979 / 800) ∧
      SlabExcluded isingCenterPoint (64 / 125) (1027 / 2000) (41 / 32) (257 / 200) ∧
      SlabExcluded isingCenterPoint (64 / 125) (103 / 200) (129 / 100) (267 / 200) ∧
      SlabExcluded isingCenterPoint (2053 / 4000) (1027 / 2000) (121 / 100) (979 / 800) ∧
      SlabExcluded isingCenterPoint (2053 / 4000) (103 / 200) (6 / 5) (121 / 100) ∧
      SlabExcluded isingCenterPoint (103 / 200) (2063 / 4000) (6 / 5) (121 / 100) ∧
      SlabExcluded isingCenterPoint (1027 / 2000) (2057 / 4000) (63 / 50) (257 / 200) ∧
      SlabExcluded isingCenterPoint (2057 / 4000) (103 / 200) (63 / 50) (41 / 32) ∧
      SlabExcluded isingCenterPoint (2057 / 4000) (103 / 200) (41 / 32) (257 / 200) ∧
      SlabExcluded isingCenterPoint (103 / 200) (129 / 250) (41 / 32) (257 / 200) ∧
      SlabExcluded isingCenterPoint (103 / 200) (2063 / 4000) (121 / 100) (969 / 800) ∧
      SlabExcluded isingCenterPoint (103 / 200) (129 / 250) (251 / 200) (32 / 25) ∧
      SlabExcluded isingCenterPoint (103 / 200) (129 / 250) (32 / 25) (41 / 32) ∧
      SlabExcluded isingCenterPoint (103 / 200) (129 / 250) (4329 / 3200) (34 / 25) ∧
      SlabExcluded isingCenterPoint (103 / 200) (129 / 250) (277 / 200) (139 / 100) ∧
      SlabExcluded isingCenterPoint (103 / 200) (129 / 250) (174 / 125) (557 / 400) ∧
      SlabExcluded isingCenterPoint (103 / 200) (1033 / 2000) (697 / 500) (703 / 500) ∧
      SlabExcluded isingCenterPoint (103 / 200) (517 / 1000) (969 / 800) (251 / 200) ∧
      SlabExcluded isingCenterPoint (103 / 200) (517 / 1000) (257 / 200) (4329 / 3200) ∧
      SlabExcluded isingCenterPoint (2063 / 4000) (517 / 1000) (6 / 5) (969 / 800) ∧
      SlabExcluded isingCenterPoint (129 / 250) (1033 / 2000) (1379 / 1000) (4417 / 3200) ∧
      SlabExcluded isingCenterPoint (129 / 250) (1033 / 2000) (1393 / 1000) (697 / 500) ∧
      SlabExcluded isingCenterPoint (129 / 250) (517 / 1000) (251 / 200) (32 / 25) ∧
      SlabExcluded isingCenterPoint (129 / 250) (517 / 1000) (4329 / 3200) (271 / 200) ∧
      SlabExcluded isingCenterPoint (129 / 250) (517 / 1000) (4427 / 3200) (2781 / 2000) ∧
      SlabExcluded isingCenterPoint (129 / 250) (517 / 1000) (1391 / 1000) (1393 / 1000) ∧
      SlabExcluded isingCenterPoint (1033 / 2000) (517 / 1000) (1393 / 1000) (703 / 500) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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
