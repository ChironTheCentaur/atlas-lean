/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatBoxPartition3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatBoxPartition3D`
-/

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D

/-- The rung-4a statement, with the absolute gradient constant. -/
example : ∃ Cg : ℝ, 0 < Cg ∧ ∀ R δ : ℝ, 1 ≤ R → δ * R ≤ 1 / 4 →
    ∃ (ι : Type) (_ : Countable ι) (base : ι → ℝ × (Fin 2 → ℝ))
      (φ : ι → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ j, ContDiff ℝ 2 (φ j)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), 0 < z 0 → z 0 < δ → HasSum (fun j => φ j z ^ 2) 1) ∧
      (∀ j, tsupport (φ j) ⊆ scatBox (base j) (2 * R)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), {j | z ∈ scatBox (base j) (2 * R)}.encard ≤ 64) ∧
      (∀ j z, ‖scatGrad (base j) (φ j) z‖ ≤ Cg / R) ∧
      (∀ j, 0 < (base j).1) ∧
      (∀ j, ∀ z ∈ scatBox (base j) (2 * R), (base j).1 / 2 ≤ z 0 ∧ z 0 ≤ 2 * (base j).1) :=
  exists_scatBoxPartition

/-- The `tsum` form of the partition identity. -/
example {L : ℝ} (hL : 0 < L) {z : EuclideanSpace ℝ (Fin 3)} (hv : 3 ≤ 1 / (L * z 0)) :
    ∑' j : Idx, phiOf L j z ^ 2 = 1 :=
  (hasSum_phiOf_sq hL hv).tsum_eq

/-- The one-dimensional bumps square-sum to one. -/
example (t : ℝ) : HasSum (fun m : ℤ => bump (t - m) ^ 2) 1 := hasSum_bump_sq t

/-- Overlap: the family's own count is `63`. -/
example {L : ℝ} (hL : 0 < L) (z : EuclideanSpace ℝ (Fin 3)) :
    {j : Idx | z ∈ scatBox (baseOf L j) (3 * L / 2)}.encard ≤ 63 := encard_boxes_le hL z

/-- Control: `8` in place of `64` is false. -/
example : ¬ ∀ z : EuclideanSpace ℝ (Fin 3),
    {j : Idx | z ∈ scatBox (baseOf (4 / 3) j) (3 * (4 / 3) / 2)}.encard ≤ 8 :=
  not_encard_boxes_le_eight

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxPartition3D.exists_scatBoxPartition'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_scatBoxPartition

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxPartition3D.not_encard_boxes_le_eight'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_encard_boxes_le_eight
