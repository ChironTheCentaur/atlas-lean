/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SobolevFatouLimit

/-!
# Axiom Verification for `SobolevFatouLimit` (AH79B rung 3c, part 1)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.SobolevFatouLimit

open MathlibExt.Analysis.Scattering.SobolevFatouLimit

/-- info: 'MathlibExt.Analysis.Scattering.SobolevFatouLimit.eLpNorm_le_of_ae_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_le_of_ae_tendsto

/-- info: 'MathlibExt.Analysis.Scattering.SobolevFatouLimit.eLpNorm_six_le_of_ae_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_six_le_of_ae_tendsto

/-- info: 'MathlibExt.Analysis.Scattering.SobolevFatouLimit.eLpNorm_four_restrict_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_four_restrict_le

end MathlibExtTest.Analysis.Scattering.SobolevFatouLimit
