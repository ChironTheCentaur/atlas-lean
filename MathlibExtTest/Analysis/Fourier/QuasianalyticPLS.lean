/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.QuasianalyticPLS

/-!
# Tests for `MathlibExt.Analysis.Fourier.QuasianalyticPLS`
-/

open MathlibExt.Analysis.Fourier.QuasianalyticPLS

/--
info: 'MathlibExt.Analysis.Fourier.QuasianalyticPLS.exists_smooth_rep_plancherel_qa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_rep_plancherel_qa

/--
info: 'MathlibExt.Analysis.Fourier.QuasianalyticPLS.quasianalytic_pls_balls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quasianalytic_pls_balls
