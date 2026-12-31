/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingDimensionFourJaswal

-- Moved from MathlibExtTest (which may not import WantedExt); keep that library's options.
set_option linter.mathlibStandardSet false
set_option pp.mvars.anonymous false

/-!
# Jaswal 2026 dimension-four bridge: axiom guards and API checks

Every theorem of `WantedExt.Geometry.SpherePackingDimensionFourJaswal` depends on the standard
axioms only. The Wanted statements and the capstone are `Prop` definitions; the examples check
their shape and that the capstone follows from the unconditional statements for every `C`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFourJaswal

open WantedExt.Geometry.SpherePackingDimensionFourJaswal
open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

/-- The capstone holds for every family of check propositions once Theorems 1.1 and 1.2 hold. -/
example (C : JaswalCheckProps) (h : Theorem11 ∧ Theorem12) : JaswalCapstone C := fun _ => h

/-- The package statement of Theorem 1.1 implies its bound in ATLAS terms for unit balls. -/
example (h : Theorem11) (S : SpherePacking 4) (hS : S.separation = 2) :
    S.density ≤ ENNReal.ofReal (Real.pi ^ 2 / 16) := h.1 S hS

/-- `toPacking` and `ofPacking` keep the centres and invert radius and separation. -/
example (S : SpherePacking 4) : (ofPacking (toPacking S)).centers = S.centers := rfl
example (S : SpherePacking 4) : (ofPacking (toPacking S)).separation = S.separation := by
  simp; ring
example (P : Packing) : (toPacking (ofPacking P)).radius = P.radius := by simp

/-- The constant statement is the exact value of `Δ₄`. -/
example : SpherePackingConstantFour ↔
    spherePackingDensity4 = ENNReal.ofReal (Real.pi ^ 2 / 16) := spherePackingConstantFour_iff

end

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.two_mul_radius_le_dist'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_mul_radius_le_dist

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.toPacking_centers'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toPacking_centers

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.toPacking_radius'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toPacking_radius

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.ofPacking_centers'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofPacking_centers

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.ofPacking_separation'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofPacking_separation

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.balls_subset_packingRegion'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balls_subset_packingRegion

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.volume_packingRegion_inter_le'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms volume_packingRegion_inter_le

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.tendsto_val_atTop'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_val_atTop

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.atTop_le_map_val'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms atTop_le_map_val

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.density_le_upperDensity'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_le_upperDensity

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.spherePackingConstant_four_le'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spherePackingConstant_four_le

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.add_mem_centers'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_mem_centers

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.preimage_add_packingRegion'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preimage_add_packingRegion

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.exists_volume_inter_ball_le'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_volume_inter_ball_le

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.volume_ball_div_volume_ball'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms volume_ball_div_volume_ball

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.upperDensity_le_density_of_isPeriodic'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms upperDensity_le_density_of_isPeriodic

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.spherePackingConstant_four_eq'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spherePackingConstant_four_eq

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.spherePackingConstantFour_iff'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spherePackingConstantFour_iff

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.spherePackingDensity4_eq_of'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spherePackingDensity4_eq_of

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswal.upperBound_dLOV2014_of'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms upperBound_dLOV2014_of

end MathlibExtTest.Geometry.SpherePackingDimensionFourJaswal
