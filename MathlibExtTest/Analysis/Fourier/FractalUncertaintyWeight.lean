/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FractalUncertaintyWeight

/-!
# Tests for `MathlibExt.Analysis.Fourier.FractalUncertaintyWeight`
-/

open MathlibExt.Analysis.Fourier.FractalUncertaintyWeight

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyWeight.volume_lineSlice_thickening_subdivide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_lineSlice_thickening_subdivide

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyWeight.iteratedFDeriv_convolution_lsmul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iteratedFDeriv_convolution_lsmul_right

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyWeight.exists_bmWeight_of_porousOnLines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bmWeight_of_porousOnLines

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyWeight.exists_bmWeight_of_porousOnLines_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bmWeight_of_porousOnLines_pos
