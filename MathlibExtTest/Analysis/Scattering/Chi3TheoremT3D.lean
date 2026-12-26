/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3TheoremT3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Chi3TheoremT3D`

Theorem T holds with no hypotheses and uses only the standard axioms.
-/

open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3TheoremT3D

/--
info: 'MathlibExt.Analysis.Scattering.Chi3TheoremT3D.chi3StabThmT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chi3StabThmT

/-! The conclusion is R0's frozen statement. -/
example : Chi3StabThmT := chi3StabThmT
