/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ApproximateIdentityReal

/-!
# Tests for `MathlibExt.Analysis.Fourier.ApproximateIdentityReal`
-/

namespace MathlibExtTest.Analysis.Fourier.ApproximateIdentityReal

open MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

/--
info: 'MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted.tendsto_eLpNorm_convolution_rescale_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_eLpNorm_convolution_rescale_sub

/--
info: 'MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted.tendsto_eLpNorm_sub_fejerMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_eLpNorm_sub_fejerMean

end MathlibExtTest.Analysis.Fourier.ApproximateIdentityReal
