/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CovarianceBandingRate

/-!
# Bickel–Levina Banded Sample Covariance Rate: API and Soundness Checks

Verifies that `banded_sampleCovariance_rate` depends only on standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.CovarianceBandingRate

open MathlibExt.Probability.Statistics.CovarianceBandingRate

/--
info: 'MathlibExt.Probability.Statistics.CovarianceBandingRate.banded_sampleCovariance_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms banded_sampleCovariance_rate

end MathlibExtTest.Probability.Statistics.CovarianceBandingRate
