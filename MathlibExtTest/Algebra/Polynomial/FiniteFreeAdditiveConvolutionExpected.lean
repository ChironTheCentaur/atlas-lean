/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolutionExpected

/-! # Tests for expected characteristic polynomials and finite free additive convolution -/

namespace MathlibExtTest.Algebra.Polynomial.FiniteFreeAdditiveConvolutionExpected

open MathlibExt.Algebra.Polynomial

/-- info: 'MathlibExt.Algebra.Polynomial.finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm

/-- info: 'MathlibExt.Algebra.Polynomial.finiteFreeAdditiveConvolution_charpoly_coeff_haar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finiteFreeAdditiveConvolution_charpoly_coeff_haar

end MathlibExtTest.Algebra.Polynomial.FiniteFreeAdditiveConvolutionExpected
