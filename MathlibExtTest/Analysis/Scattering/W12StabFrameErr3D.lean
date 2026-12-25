/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabFrameErr3D

open MathlibExt.Analysis.Scattering.W12StabFrameErr3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameErr3D.compress_eq_add_compDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compress_eq_add_compDefect

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameErr3D.trNormW_le_of_compression_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormW_le_of_compression_err

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameErr3D.trNormQT_le_of_packages_split_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormQT_le_of_packages_split_err

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameErr3D.trNormQT_le_frameA_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormQT_le_frameA_err

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameErr3D.frameDataBound_zero_of_equalDtN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameDataBound_zero_of_equalDtN
