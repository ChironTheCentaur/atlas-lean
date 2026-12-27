/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.traceRev3_anisoGaugeSym2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms traceRev3_anisoGaugeSym2_eq

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.linCalderonPair_cgoHarm_eq_tensorDiag_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linCalderonPair_cgoHarm_eq_tensorDiag_fourier

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.linearized_aniso_calderon_exact_recon_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_aniso_calderon_exact_recon_3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.linearized_aniso_calderon_kernel_characterization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_aniso_calderon_kernel_characterization_3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.linearized_aniso_calderon_solenoidal_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_aniso_calderon_solenoidal_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.linearized_aniso_calderon_tensor_tomography_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_aniso_calderon_tensor_tomography_3D_capstone
