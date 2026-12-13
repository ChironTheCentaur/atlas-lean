/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneDOps

open MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.cantorSet_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantorSet_mono

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_mono_alphabet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_mono_alphabet

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_reflectAlphabet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_reflectAlphabet

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_antitone

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.tendsto_neg_log_fupNorm_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_neg_log_fupNorm_div

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupExponent_pos

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.rpow_neg_fupExponent_le_fupNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_neg_fupExponent_le_fupNorm
