/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.RealRootedTrigPolynomialIntegral

namespace MathlibExtTest.Analysis.Polynomial.RealRootedTrigPolynomialIntegral

/-- info: 'MathlibExt.Analysis.Polynomial.RealRootedTrigPolynomialIntegral.realRootedTrigPolynomialIntegralLeFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Polynomial.RealRootedTrigPolynomialIntegral.realRootedTrigPolynomialIntegralLeFour

end MathlibExtTest.Analysis.Polynomial.RealRootedTrigPolynomialIntegral
