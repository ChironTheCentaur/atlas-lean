/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D

/-! Axiom checks for `SeparatePatchLogLogExample3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D.affineAprioriClass_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D.affineAprioriClass_const

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D.separate_patch_loglog_two_conductivities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D.separate_patch_loglog_two_conductivities
