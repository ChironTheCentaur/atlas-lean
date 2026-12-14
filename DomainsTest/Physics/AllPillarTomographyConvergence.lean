/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.AllPillarTomographyConvergence

/-!
# All-Six-Pillars Physical Convergence & Live CRNT-Coupled 3D Tomography: API & Axiom Checks

Verifies the headline theorems of `Domains.Physics.AllPillarTomographyConvergence` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace DomainsTest.Physics.AllPillarTomographyConvergence

open Domains.Physics.AllPillarTomographyConvergence

/--
info: 'Domains.Physics.AllPillarTomographyConvergence.continuous_gladstoneDaleContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_gladstoneDaleContrast

/--
info: 'Domains.Physics.AllPillarTomographyConvergence.crnt_highDim_gac_to_helmholtz3D_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_helmholtz3D_superResolution

/--
info: 'Domains.Physics.AllPillarTomographyConvergence.crnt_finrank_le_four_to_helmholtz3D_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_finrank_le_four_to_helmholtz3D_superResolution

/--
info: 'Domains.Physics.AllPillarTomographyConvergence.pillar3_operator_algebra_disorder_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pillar3_operator_algebra_disorder_bundle

/--
info: 'Domains.Physics.AllPillarTomographyConvergence.pillar4_fourDim_packing_twoSided_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pillar4_fourDim_packing_twoSided_bracket

/--
info: 'Domains.Physics.AllPillarTomographyConvergence.all_six_pillars_diffraction_tomography_convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms all_six_pillars_diffraction_tomography_convergence

end DomainsTest.Physics.AllPillarTomographyConvergence
