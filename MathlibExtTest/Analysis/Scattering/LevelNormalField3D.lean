/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LevelNormalField3D
public import MathlibExtTest.Analysis.Scattering.SphereNormalExpMap3D

/-!
# Tests for `LevelNormalField3D` (BR-NL-2 part 3, piece G1)

Non-vacuity on the Euclidean metric and the unit sphere: near `S_1` the normal field is a unit
vector, so it is not the zero field (control for review finding J2: `N = 0` made the gauge
condition vacuous). Axiom guards on the main theorems.
-/

@[expose] public section

open Set Metric
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.LevelNormalField3D
open MathlibExtTest.Analysis.Scattering.SphereNormalExpMap3D

namespace MathlibExtTest.Analysis.Scattering.LevelNormalField3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **Non-vacuity, and the field is not zero.** For the Euclidean metric, near `S_1` the normal
field has Euclidean length `1`. -/
theorem euclid_normalField_unit :
    ∃ ε > 0, ∀ z ∈ annulus 1 ε, ‖normalField euclid 1 z‖ = 1 := by
  obtain ⟨e, he, -⟩ := exists_goodInverse euclid_setting
  obtain ⟨ε, hε, hspec⟩ := normalField_spec he
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨-, -, -, hu, -⟩ := hspec z hz
  rw [euclid_apply, real_inner_self_eq_norm_sq] at hu
  nlinarith [norm_nonneg (normalField euclid 1 z)]

theorem euclid_normalField_ne_zero :
    ∃ ε > 0, ∀ z ∈ annulus 1 ε, normalField euclid 1 z ≠ 0 := by
  obtain ⟨ε, hε, h⟩ := euclid_normalField_unit
  exact ⟨ε, hε, fun z hz h0 => by simpa [h0] using h z hz⟩

/--
info: 'MathlibExt.Analysis.Scattering.LevelNormalField3D.normalField_spec' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalField_spec

/--
info: 'MathlibExt.Analysis.Scattering.LevelNormalField3D.fieldOf_eq' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fieldOf_eq

/--
info: 'MathlibExtTest.Analysis.Scattering.LevelNormalField3D.euclid_normalField_ne_zero' depends
 on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclid_normalField_ne_zero

end MathlibExtTest.Analysis.Scattering.LevelNormalField3D
