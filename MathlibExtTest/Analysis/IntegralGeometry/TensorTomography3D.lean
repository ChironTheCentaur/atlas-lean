/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.IntegralGeometry.TensorTomography3D

namespace MathlibExtTest.Analysis.IntegralGeometry.TensorTomography3D

open MathlibExt.Analysis.IntegralGeometry.TensorTomography3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.fourier_rayTransformM_eq_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_rayTransformM_eq_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.rayTransformM_symDeriv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rayTransformM_symDeriv_eq_zero

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.solProjM_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms solProjM_idempotent

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.solProjM_isSolenoidal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms solProjM_isSolenoidal

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.solProjM_symProd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms solProjM_symProd_eq_zero

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.tensorDiag_solProjM_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorDiag_solProjM_eq

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.helmholtzHodge_decomp_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms helmholtzHodge_decomp_ND

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.saintVenantM_eq_solProjM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms saintVenantM_eq_solProjM

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.saintVenantM_symProd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms saintVenantM_symProd_eq_zero

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.saintVenantM_frob_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms saintVenantM_frob_norm_sq

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.saintVenantM_eq_zero_iff_potential_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms saintVenantM_eq_zero_iff_potential_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.doppler_fourier_slice_and_curl_isometry_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms doppler_fourier_slice_and_curl_isometry_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.doppler_zero_iff_curl_zero_and_potential_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms doppler_zero_iff_curl_zero_and_potential_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.sharafutdinov_pointwise_exact_recon_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sharafutdinov_pointwise_exact_recon_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.sharafutdinov_pointwise_frob_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sharafutdinov_pointwise_frob_stability_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.rayTransformM_solenoidal_injective_and_kernel_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rayTransformM_solenoidal_injective_and_kernel_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.rayTransformM_potential_kernel_characterization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rayTransformM_potential_kernel_characterization_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.rayTransformM_solenoidal_L2_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rayTransformM_solenoidal_L2_stability_3D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.tensor_tomography_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensor_tomography_3D_capstone

end MathlibExtTest.Analysis.IntegralGeometry.TensorTomography3D
