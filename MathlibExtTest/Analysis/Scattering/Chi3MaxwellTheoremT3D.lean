/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3MaxwellTheoremT3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Chi3MaxwellTheoremT3D`

Axiom guards for the assembly (rung R5 of the χ⁽³⁾ line): R0's frozen `Chi3StabThmT` follows
from R4's `lemmaT2Stmt` and nothing else beyond the standard axioms.
-/

open Set Real
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D
open MathlibExt.Analysis.Scattering.Chi3R4

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.IT_planeWave_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IT_planeWave_real

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.norm_cf_diffT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cf_diffT_le

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.chi3Stab_of_T2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chi3Stab_of_T2

/-! The assembly's only hypothesis is R4's statement, and its conclusion is R0's frozen one. -/
example : lemmaT2Stmt → Chi3StabThmT := chi3Stab_of_T2

/-! R4's constant is the frozen one. -/
example : KT = 10000000 := rfl
