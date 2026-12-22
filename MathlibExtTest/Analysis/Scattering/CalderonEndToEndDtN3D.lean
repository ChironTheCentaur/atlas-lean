/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

set_option autoImplicit false

/-! # Axiom verification tests for `CalderonEndToEndDtN3D` (AH54) -/

open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.freq_div_norm_faddeevSignedEig3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_div_norm_faddeevSignedEig3D_le

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.h1Zeta_div_norm_faddeevSignedEig3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1Zeta_div_norm_faddeevSignedEig3D_le

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.h1Zeta_div_form_faddeevSignedEig3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1Zeta_div_form_faddeevSignedEig3D_le

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.liouville_bilin_identity_C' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_bilin_identity_C

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.cgo_fin_quasimode_exists_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_fin_quasimode_exists_3D

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.weak_dtn_to_fourier_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_dtn_to_fourier_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.calderon_end_to_end_uniqueness_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_end_to_end_uniqueness_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.calderon_end_to_end_log_stability_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_end_to_end_log_stability_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.calderon_end_to_end_dtn_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_end_to_end_dtn_3D_capstone
