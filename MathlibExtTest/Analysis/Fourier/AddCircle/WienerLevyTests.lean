/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.WienerLevyWanted

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Fourier.AddCircle.WienerLevyTests

open MathlibExt.Analysis.Fourier.AddCircle

/--
info: 'MathlibExt.Analysis.Fourier.AddCircle.WienerLevy.wiener_levy_analytic_calculus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WienerLevy.wiener_levy_analytic_calculus

open MathlibExt.Analysis.WienerLevyWanted

/--
info: 'MathlibExt.Analysis.WienerLevyWanted.Analysis.WienerLevy.wiener_levy_analytic_calculus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Analysis.WienerLevy.wiener_levy_analytic_calculus

end MathlibExtTest.Analysis.Fourier.AddCircle.WienerLevyTests
