/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIslandCapstone

/-!
# Verification & Controls for Unconditional 3D Ising Island Capstone (`P46-C2b-7`)

Verifies:
1. Exact types and universe polymorphism of `isingIsland_enclosure_uncond`,
   `isingIsland_bounds_uncond`, and `isingIsland_capstone_uncond`.
2. Non-vacuity / interior-point control: the physical 3D Ising point `(0.5181489, 1.412625)`
   satisfies the strip frame and all three slab exclusion domains simultaneously while witnessing
   non-emptiness of the open island `(517/1000, 5184/10000] × (7/5, 57/40)`, and `fail_if_success`
   confirms none of the three slab inequalities holds at that point.
3. Standard axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

namespace PhyslibExtTest.Criticality.Bootstrap3DIslandCapstoneUncond

open StatMech.Ising.Criticality.Bootstrap3D

/-- Type and universe-polymorphism check for the unconditional enclosure. -/
example :
    MixedIslandEnclosure
      (isingIslandSysPDE (isingMixedODE.{0, 0} 15 (by decide)))
      islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi :=
  isingIsland_enclosure_uncond.{0, 0}

/-- Type check for the explicit numeric island coordinates
`(517/1000, 5184/10000] × (7/5, 57/40)`. -/
example {ds de : ℝ}
    (hS : isingIslandSysPDE (isingMixedODE.{0, 0} 15 (by decide)) ds de) :
    (517 : ℝ) / 1000 < ds ∧ ds ≤ (5184 : ℝ) / 10000 ∧
      (7 : ℝ) / 5 < de ∧ de < (57 : ℝ) / 40 :=
  isingIsland_bounds_uncond.{0, 0} hS

/-- Type check for the unconditional critical exponent bounds on `η` and `ν`. -/
example {ds de : ℝ}
    (hS : isingIslandSysPDE (isingMixedODE.{0, 0} 15 (by decide)) ds de) :
    (17 / 500 < isingEta ds ∧ isingEta ds < 39 / 1000 ∧ isingEta ds ≤ 46 / 1250) ∧
      (5 / 8 < isingNu de ∧ isingNu de < 40 / 63) :=
  isingIsland_capstone_uncond.{0, 0} hS

/-- Singleton system supported at the physical 3D Ising point `(0.5181489, 1.412625)`. -/
def isingCenterPoint (ds de : ℝ) : Prop :=
  ds = (5181489 : ℝ) / 10000000 ∧ de = (1412625 : ℝ) / 1000000

/-- Non-vacuity control: the three excluded slabs together with the frame are consistent with a
non-empty system supported at `(0.5181489, 1.412625)`, which lies strictly inside the certified
island box and strictly outside all three excluded slabs. -/
example :
    (∃ ds de, isingCenterPoint ds de) ∧
      (∀ ds de, isingCenterPoint ds de →
        1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50) ∧
      SlabExcluded isingCenterPoint (1 / 2) islandBoxSLo (1 / 2) (73 / 50) ∧
      SlabExcluded isingCenterPoint islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo ∧
      SlabExcluded isingCenterPoint islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50) ∧
      MixedIslandEnclosure isingCenterPoint islandBoxSLo islandBoxSHi islandBoxELo
        islandBoxEHi := by
  refine ⟨⟨_, _, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ds de ⟨rfl, rfl⟩; norm_num
  · rintro ds de - h - - ⟨rfl, -⟩; unfold islandBoxSLo at h; norm_num at h
  · rintro ds de - - - h ⟨-, rfl⟩; unfold islandBoxELo at h; norm_num at h
  · rintro ds de - - h - ⟨-, rfl⟩; unfold islandBoxEHi at h; norm_num at h
  · rintro ds de ⟨rfl, rfl⟩
    unfold islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi
    norm_num

/-- Control (`fail_if_success`): none of the three slab membership inequalities holds at the
physical 3D Ising point `(0.5181489, 1.412625)`. -/
example :
    ¬ ((5181489 : ℝ) / 10000000 ≤ islandBoxSLo) ∧
      ¬ ((1412625 : ℝ) / 1000000 ≤ islandBoxELo) ∧
      ¬ (islandBoxEHi ≤ (1412625 : ℝ) / 1000000) := by
  fail_if_success
    (have _ : (5181489 : ℝ) / 10000000 ≤ islandBoxSLo := by unfold islandBoxSLo; linarith)
  fail_if_success
    (have _ : (1412625 : ℝ) / 1000000 ≤ islandBoxELo := by unfold islandBoxELo; linarith)
  fail_if_success
    (have _ : islandBoxEHi ≤ (1412625 : ℝ) / 1000000 := by unfold islandBoxEHi; linarith)
  unfold islandBoxSLo islandBoxELo islandBoxEHi
  norm_num

#print axioms StatMech.Ising.Criticality.Bootstrap3D.ising_left_slab_excluded
#print axioms StatMech.Ising.Criticality.Bootstrap3D.ising_bottom_slab_excluded
#print axioms StatMech.Ising.Criticality.Bootstrap3D.ising_top_slab_excluded
#print axioms StatMech.Ising.Criticality.Bootstrap3D.isingIsland_enclosure_uncond
#print axioms StatMech.Ising.Criticality.Bootstrap3D.isingIsland_bounds_uncond
#print axioms StatMech.Ising.Criticality.Bootstrap3D.isingIsland_capstone_uncond

end PhyslibExtTest.Criticality.Bootstrap3DIslandCapstoneUncond
