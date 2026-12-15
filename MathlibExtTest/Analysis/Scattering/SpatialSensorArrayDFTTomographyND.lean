/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

/-!
# Axiom-Hygiene Tests for `SpatialSensorArrayDFTTomographyND`

Verifies that all eight flagship theorems of Track A Step 29 (exact `d`-dimensional spatial DFT
root-of-unity orthogonality, torus pullback continuity, real-exponent lattice zeta summability,
exact periodic Poisson aliasing, quantitative spatial-DFT error law, and 100% spatial-sensor-in →
finite-dim-out triple-adaptive literal 3D Helmholtz tomography) depend solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.spatialDFTND_orthogonality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialDFTND_orthogonality

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.continuous_comp_torusToBoxND_of_supp_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_comp_torusToBoxND_of_supp_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.summable_latticeSupNorm_rpow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_latticeSupNorm_rpow_neg

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.hasSum_spatialDFTND_aliasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_spatialDFTND_aliasing

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.norm_spatialDFTND_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialDFTND_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.norm_spatialArraySensorSynthND_sub_forwardMap_ND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialArraySensorSynthND_sub_forwardMap_ND_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.spatialArray_oracleFree_patchMorozov_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialArray_oracleFree_patchMorozov_ND

/--
info: 'MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND.helmholtz3D_spatialArray_tripleAdaptive_recon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_spatialArray_tripleAdaptive_recon

end MathlibExtTest.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
