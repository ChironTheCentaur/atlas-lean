/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

/-!
# Verification & Standard-Axiom Audit for `DistortedBornBeyondRadiusTomographyND`

Track A Central Spine **Step 30**: verifies that every flagship beyond-Born theorem — exact
distorted-Born re-centering isomorphism, global non-resonant Fréchet calculus, quadratic DBIM
convergence basin, uniform-norm-bound Galerkin DBIM + bi-Lipschitz equivalence, observable
beyond-Born Morozov stopping, perturbation handoff transfer, constructive arbitrary-`B` beyond-Born
witness, and global arbitrary-contrast CGO → beyond-Born Galerkin DBIM + Morozov synthesis
(`∀ d ≥ 3`) — depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.distortedBornSystem_forwardMap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms distortedBornSystem_forwardMap_eq

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.hasFDerivAt_resolventForwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_resolventForwardMap

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.exists_beyondBorn_dbim_quadratic_basin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_beyondBorn_dbim_quadratic_basin

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.uniform_galerkin_and_biLipschitz_of_norm_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniform_galerkin_and_biLipschitz_of_norm_bounds

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.dbimMorozov_terminates_and_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dbimMorozov_terminates_and_optimal

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.exists_beyondBorn_handoff_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_beyondBorn_handoff_transfer

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.exists_beyondBorn_dbim_witness_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_beyondBorn_dbim_witness_gt

/-- info: 'MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND.global_cgo_to_beyondBorn_galerkinDbim_morozov_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms global_cgo_to_beyondBorn_galerkinDbim_morozov_ND

end MathlibExtTest.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
