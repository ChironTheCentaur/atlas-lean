/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12SourceTailSplit3D

open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.trNormB_adjoint_split_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormB_adjoint_split_le

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.trNormB_compress_split_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormB_compress_split_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.srcPlus_add_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms srcPlus_add_tail

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.srcMinus_add_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms srcMinus_add_tail

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.besselBound_tailSrc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_tailSrc

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.besselBound_tailSrcConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_tailSrcConj

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.trNormW_le_of_compression_gen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormW_le_of_compression_gen

/--
info: 'MathlibExt.Analysis.Scattering.W12SourceTailSplit3D.trNormQT_le_of_packages_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormQT_le_of_packages_split
