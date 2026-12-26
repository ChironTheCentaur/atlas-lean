/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzFixedDomainStability3D

open MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.norm_frameC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_frameC_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.sum_frameC_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_frameC_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.fderiv_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_frame

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.sum_frame_bilin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_frame_bilin

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.domMeasure_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domMeasure_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.DomH1.ofBox_u' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DomH1.ofBox_u

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.domH1Norm_ofBox_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domH1Norm_ofBox_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.domBounded_of_boxBounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domBounded_of_boxBounded

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.isDomWeakSol_ofBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDomWeakSol_ofBox

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.norm_fourier_contrast_le_of_domData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_contrast_le_of_domData

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.norm_fourier_le_of_domData_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_le_of_domData_band

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.norm_contrastL2_le_of_domData_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrastL2_le_of_domData_free

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.helmholtz_log_stability_fixedDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_log_stability_fixedDomain

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.helmholtz_increasing_stability_KU_fixedDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_increasing_stability_KU_fixedDomain

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.helmholtz_log_stability_fixedDomain_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_log_stability_fixedDomain_hyps_consistent

end MathlibExtTest.Analysis.Scattering.HelmholtzFixedDomainStability3D
