/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted

namespace MathlibExtTest.Algebra.ShapiroConjecture12Refutation

open MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted

example : ¬ evenDegreeWeightedLaguerreRealZero :=
  evenDegreeWeightedLaguerreRealZero_refuted

/-- info: 'MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted.evenDegreeWeightedLaguerreRealZero_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted.evenDegreeWeightedLaguerreRealZero_refuted

end MathlibExtTest.Algebra.ShapiroConjecture12Refutation
