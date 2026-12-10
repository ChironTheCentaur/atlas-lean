/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingEightTwentyFourUpper

/-!
# Upper bounds for `Δ 8` and `Δ 24`: API checks

The two bounds stated with the Kepler file's definitions unfolded, the AIM statement from its
lower halves, and an axiom audit of every headline.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingEightTwentyFourUpper

open WantedExt.Geometry.SpherePackingEightTwentyFourUpper
open MathlibExt.Geometry.KeplerConjectureWanted.Geometry.KeplerConjectureProblem
open MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted

noncomputable section

/-- `Δ 8 ≤ π⁴/384`, with `Δ` unfolded to the supremum over Kepler packings. -/
example : sSup {δ : ℝ | ∃ X : Set (E 8), IsPacking X ∧ density X = δ} ≤ Real.pi ^ 4 / 384 :=
  Δ_eight_le

/-- `Δ 24 ≤ π¹²/12!`, with `Δ` unfolded. -/
example : sSup {δ : ℝ | ∃ X : Set (E 24), IsPacking X ∧ density X = δ} ≤
    Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  Δ_twentyFour_le

/-- The AIM statement is the Wanted file's own `spherePackingDensityEightTwentyFour`. -/
example (h8 : Real.pi ^ 4 / 384 ≤ Δ 8) (h24 : Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ≤ Δ 24) :
    Δ 8 = Real.pi ^ 4 / 384 ∧ Δ 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  spherePackingDensityEightTwentyFour_of_lowerBounds h8 h24

/-- info: 'WantedExt.Geometry.SpherePackingEightTwentyFourUpper.kepler_Δ_le_of_cohnElkies' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kepler_Δ_le_of_cohnElkies

/-- info: 'WantedExt.Geometry.SpherePackingEightTwentyFourUpper.Δ_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Δ_eight_le

/-- info: 'WantedExt.Geometry.SpherePackingEightTwentyFourUpper.Δ_twentyFour_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Δ_twentyFour_le

/-- info:
'WantedExt.Geometry.SpherePackingEightTwentyFourUpper.spherePackingDensityEightTwentyFour_of_lowerBounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spherePackingDensityEightTwentyFour_of_lowerBounds

end

end MathlibExtTest.Geometry.SpherePackingEightTwentyFourUpper
