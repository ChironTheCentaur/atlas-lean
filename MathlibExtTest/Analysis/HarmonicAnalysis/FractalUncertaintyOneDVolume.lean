/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneDVolume

open MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.norm_cantorDFT_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cantorDFT_sq_le

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.isFUPBound_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFUPBound_volume

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_le_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_le_volume

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_le_rpow_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_le_rpow_volume
