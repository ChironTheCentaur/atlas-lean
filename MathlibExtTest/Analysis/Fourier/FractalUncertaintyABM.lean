/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FractalUncertaintyABM

/-!
# Tests for `MathlibExt.Analysis.Fourier.FractalUncertaintyABM`
-/

open MathlibExt.Analysis.Fourier.FractalUncertaintyABM

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyABM.exists_entire_bm_of_psh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_entire_bm_of_psh

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyABM.exists_analytic_bm_of_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_analytic_bm_of_radius

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyABM.exists_damping_of_porousOnLines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_damping_of_porousOnLines
