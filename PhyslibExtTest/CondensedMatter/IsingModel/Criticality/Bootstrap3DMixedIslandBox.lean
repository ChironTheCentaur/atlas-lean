/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandBox
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedIslandBox`

* Two-variable Bernstein bound, and a control showing a negative coefficient can make the form
  negative.
* The enclosure Prop discriminates: a system with a solution in the box is enclosed, one with a
  solution outside is not.
* The target-box reduction, its converse and the capstone.
* The identity term of the P9 certificate on a rectangle, and its negative corner.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedIslandBox

open StatMech.Ising.Criticality.Bootstrap3D

example {c : Fin 3 → Fin 2 → ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    0 ≤ bern2 2 1 c (1 / 3) (1 / 2) :=
  bern2_nonneg hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Control: with a negative corner coefficient the form is negative at that corner. -/
example : bern2 1 1 ![![-1, 1], ![1, 1]] 0 0 < 0 := by
  simp [bern2, bern, Fin.sum_univ_two]

/-- A system whose only solution is inside the box is enclosed, through the slab reduction. -/
example : MixedIslandEnclosure (fun ds de => ds = 518 / 1000 ∧ de = 141 / 100)
    islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi := by
  intro ds de ⟨h1, h2⟩
  subst h1; subst h2
  unfold islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi
  norm_num

/-- Control: a system with a solution outside the box is not enclosed, and the slab Prop that
fails is the left one. -/
example : ¬ MixedIslandEnclosure (fun ds de => ds = 1 / 2 ∧ de = 1)
    islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi := by
  intro h
  have := (h (1 / 2) 1 ⟨rfl, rfl⟩).1
  unfold islandBoxSLo at this
  norm_num at this

example : ¬ SlabExcluded (fun ds de => ds = 1 / 2 ∧ de = 1) (1 / 2) islandBoxSLo (1 / 2)
    (73 / 50) := by
  intro h
  exact h (1 / 2) 1 le_rfl (by unfold islandBoxSLo; norm_num) (by norm_num) (by norm_num)
    ⟨rfl, rfl⟩

example (x : ℕ → ℝ) (t : ℝ) (h0 : x 0 ≤ t) (h1 : t ≤ x 5) :
    ∃ k < 5, x k ≤ t ∧ t ≤ x (k + 1) :=
  exists_cell_of_mem x 5 (by norm_num) t h0 h1

example {Mix : ℝ → ℝ → Prop}
    (hL : SlabExcluded (isingIslandSys Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (hB : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (hT : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50)) :
    MixedIslandEnclosure (isingIslandSys Mix) islandBoxSLo islandBoxSHi islandBoxELo
      islandBoxEHi :=
  isingIslandBox_enclosure_iff.2 ⟨hL, hB, hT⟩

example {Mix : ℝ → ℝ → Prop} {ds de : ℝ}
    (hL : SlabExcluded (isingIslandSys Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (hB : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (hT : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50))
    (hS : isingIslandSys Mix ds de) (D : IsingIslandData ds de) :
    5 / 8 < isingNu de ∧ isingNu de < 40 / 63 :=
  (isingIslandBox_capstone hL hB hT hS D).2.1

example : (3 / 20 : ℝ) ≤ mixedPair mixedCert1Alpha (mixedIdentityVec (51815 / 100000) 1) :=
  mixedCert1Alpha_identity_rect (by unfold cert1IdentityRect IslandRect.Mem; norm_num)

example : mixedPair mixedCert1Alpha (mixedIdentityVec (1 / 2) 1) < 0 :=
  mixedCert1Alpha_identity_neg_corner

end PhyslibExtTest.Criticality.Bootstrap3DMixedIslandBox
