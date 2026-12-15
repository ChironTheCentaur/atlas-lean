/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN`

Axiom hygiene and regression checks for the exact `d`-dimensional box Green's identities,
Alessandrini boundary identity, boundary-to-interior CGO scattering representation, and
dimension-free DtN boundary stability theorems.
-/

namespace MathlibExtTest.Analysis.Scattering.BoxGreensAlessandriniDtN

open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.integral_boxSetND_eq_iterated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_boxSetND_eq_iterated

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.box_greens_first_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_greens_first_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.box_greens_second_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_greens_second_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.box_alessandrini_boundary_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_alessandrini_boundary_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.cgo_scattering_eq_neg_boxBoundaryFlux_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_scattering_eq_neg_boxBoundaryFlux_ND

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.boxBoundaryFluxND_cgoPlaneWave_mul_shiftedMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxBoundaryFluxND_cgoPlaneWave_mul_shiftedMode

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.norm_boxBoundaryFluxND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxBoundaryFluxND_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.norm_cgo_boxBoundaryFluxND_perturbation_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgo_boxBoundaryFluxND_perturbation_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.boundary_dtn_noise_to_alessandrini_L2_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_dtn_noise_to_alessandrini_L2_ND

/--
info: 'MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.box_greens_alessandrini_dtn_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_greens_alessandrini_dtn_capstone_ND

end MathlibExtTest.Analysis.Scattering.BoxGreensAlessandriniDtN
