/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticThmA3D`: the statements, re-applied, and their axioms. -/

example : UnboundedMagneticA24Cutoffs3D.HQTheoremR :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D.hqTheoremR_holds 

example : UnboundedMagStabThmA :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D.unboundedMagStabThmA 

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D.hqTheoremR_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D.hqTheoremR_holds

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D.unboundedMagStabThmA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D.unboundedMagStabThmA
