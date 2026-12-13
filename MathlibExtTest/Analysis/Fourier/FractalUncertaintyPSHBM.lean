/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM

/-!
# Tests for `MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM`
-/

open MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM.exists_psh_bm_of_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_psh_bm_of_two_le

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM.exists_psh_bm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_psh_bm
