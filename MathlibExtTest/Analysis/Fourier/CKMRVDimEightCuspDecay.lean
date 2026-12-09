/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay

namespace MathlibExtTest.Analysis.Fourier.CKMRVDimEightCuspDecay

open MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay.exists_plus_AB_tau_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_plus_AB_tau_decay

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay.exists_minus_AB_tau_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minus_AB_tau_decay

end MathlibExtTest.Analysis.Fourier.CKMRVDimEightCuspDecay
