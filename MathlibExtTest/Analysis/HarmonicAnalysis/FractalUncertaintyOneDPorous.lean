/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneDPorous

open MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.digit_mem_of_mem_cantorSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms digit_mem_of_mem_cantorSet

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.half_le_abs_sub_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_abs_sub_of_mem

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.exists_gap_cantorNbhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gap_cantorNbhd

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.porousOnLines_cantorNbhdEuclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnLines_cantorNbhdEuclid

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.porousOnBalls_cantorNbhdEuclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnBalls_cantorNbhdEuclid
