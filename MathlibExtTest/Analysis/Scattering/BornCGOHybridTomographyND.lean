/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND

/-!
# Tests for `MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND`

Axiom hygiene and regression checks for the all-dimension `d ≥ 3` hybrid Born–CGO nonlinear
diffraction tomography theorems.
-/

namespace MathlibExtTest.Analysis.Scattering.BornCGOHybridTomographyND

open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.lInfToSupportedL2ND_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lInfToSupportedL2ND_injective

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.norm_rieszVolumeBilinND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rieszVolumeBilinND_le

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.rieszNonlinearFarField_eq_fourier_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rieszNonlinearFarField_eq_fourier_ND

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.multiAngle_rieszND_exact_and_noisy_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_rieszND_exact_and_noisy_optimal_rate

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.born_cgo_exact_fourier_agreement_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_cgo_exact_fourier_agreement_ND

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.born_cgo_noisy_overlap_direct_consistency_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_cgo_noisy_overlap_direct_consistency_ND

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.born_cgo_noisy_overlap_alessandrini_consistency_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_cgo_noisy_overlap_alessandrini_consistency_ND

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.global_two_regime_closedForm_ND_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_two_regime_closedForm_ND_tomography

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.exists_smooth_twoView_superEwald_regime_separation_pair_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_twoView_superEwald_regime_separation_pair_ND

/--
info: 'MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND.global_hybrid_closedForm_ND_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_hybrid_closedForm_ND_tomography_capstone

end MathlibExtTest.Analysis.Scattering.BornCGOHybridTomographyND
