/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLemma42Low3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.isNegFrame_habNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNegFrame_habNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.perpSq_neg_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpSq_neg_left

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.perpSq_neg_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpSq_neg_right

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habMod_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habMod_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.freq_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habConj_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConj_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_conj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_conj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habX_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habX_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habConj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_indicator_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_indicator_reflect

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.mem_habShell_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_habShell_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.mem_habLow_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_habLow_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habQ_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habQ_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLowPart_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLowPart_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_conj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habQ_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habQ_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habLowPart_of_isNegFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habLowPart_of_isNegFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma41_negFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma41_negFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma41_negFrame_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma41_negFrame_swap

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_convolution

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.convolution_fourierInv_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convolution_fourierInv_mul
