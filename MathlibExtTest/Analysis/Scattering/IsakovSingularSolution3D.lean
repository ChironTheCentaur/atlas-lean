/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IsakovSingularSolution3D

open MathlibExt.Analysis.Scattering.IsakovSingularSolution3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.embedGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms embedGrad

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.inner_embedGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_embedGrad

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.norm_embedGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_embedGrad

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.dotProduct_isoMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotProduct_isoMat

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.isMeasurableAnisoElliptic_isoMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMeasurableAnisoElliptic_isoMat

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.measurable_gradFund' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_gradFund

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.norm_gradFund' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gradFund

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.norm_corrSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_corrSource_le

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.memLp_corrSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_corrSource

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.norm_corrSourceLp_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_corrSourceLp_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.inner_corrSourceLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_corrSourceLp

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.exists_singular_correction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_singular_correction

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.lintegral_grad_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_grad_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.IsakovSingularSolution3D.exists_singular_correction_hcorr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_singular_correction_hcorr
