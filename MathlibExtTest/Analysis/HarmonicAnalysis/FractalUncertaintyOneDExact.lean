/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneDExact

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_empty

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.sqrt_card_div_le_fupNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_card_div_le_fupNorm

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.rpow_le_fupNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_le_fupNorm

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_card_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_card_eq_one

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.cantorSet_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantorSet_range

/--
info: 'MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD.fupNorm_range_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fupNorm_range_eq_one

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
