/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12WindowMajorant3D

open MathlibExt.Analysis.Scattering.W12WindowMajorant3D

/--
info: 'MathlibExt.Analysis.Scattering.W12WindowMajorant3D.lintegral_circleMeasure_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_circleMeasure_reflect

/--
info: 'MathlibExt.Analysis.Scattering.W12WindowMajorant3D.circleFreq_neg_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circleFreq_neg_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12WindowMajorant3D.window_majorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms window_majorant
