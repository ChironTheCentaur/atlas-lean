/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Fourier.FractalUncertaintyPrelims

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims.porousOnBalls_of_porousOnLines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnBalls_of_porousOnLines

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims.volume_porousOnBalls_le_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_porousOnBalls_le_power

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims.fup_plancherel_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fup_plancherel_base

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims.fup_porous_volume_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fup_porous_volume_bound

end MathlibExtTest.Analysis.Fourier.FractalUncertaintyPrelims
