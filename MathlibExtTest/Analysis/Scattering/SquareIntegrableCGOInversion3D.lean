/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SquareIntegrableCGOInversion3D

open MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D.cgoScatteringTransformL2_eq_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoScatteringTransformL2_eq_pairing

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D.exists_norm_cgoScatteringTransformL2_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_norm_cgoScatteringTransformL2_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D.physical_diffraction_tomography_3D_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_L2

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D.tendsto_cgoScatteringTransformL2_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgoScatteringTransformL2_eq_fourier

end MathlibExtTest.Analysis.Scattering.SquareIntegrableCGOInversion3D
