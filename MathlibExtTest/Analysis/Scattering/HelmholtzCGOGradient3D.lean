/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzCGOGradient3D

open MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D.gradMult_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradMult_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D.normSq_shiftedFreq_mul_inv_normSq_faddeevEigG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_shiftedFreq_mul_inv_normSq_faddeevEigG_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D.norm_I_shiftedFreq_mul_inv_faddeevEigG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_I_shiftedFreq_mul_inv_faddeevEigG_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D.gradCoeffOp_apply_and_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradCoeffOp_apply_and_norm_le

end MathlibExtTest.Analysis.Scattering.HelmholtzCGOGradient3D
