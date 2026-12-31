/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedConformalUniformStabilityProof3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedConformalUniformStabilityProof3D`

* the theorem proves exactly `ConformalUniformStabilityStatement` (no rate; the `C⁵` bound is a
  hypothesis of the statement);
* axiom guards for the proof and for the step-2 chord limit.
-/

namespace MathlibExtTest.Analysis.Scattering.CurvedConformalUniformStabilityProof3D

open MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D
open MathlibExt.Analysis.Scattering.CurvedConformalChordLimit3D
open MathlibExt.Analysis.Scattering.CurvedConformalUniformStabilityProof3D

example : ConformalUniformStabilityStatement := conformalUniformStability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalUniformStabilityProof3D.conformalUniformStability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformalUniformStability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalChordLimit3D.sameShellLensData_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sameShellLensData_of_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalChordLimit3D.christoffel_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms christoffel_close

end MathlibExtTest.Analysis.Scattering.CurvedConformalUniformStabilityProof3D
