/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.PassiveNonResonance2D

/-!
# 2D Lippmann-Schwinger solvability for passive media: API checks

Every theorem of `PassiveNonResonance2D` uses only the standard axioms.
-/

/-- info: 'MathlibExt.Analysis.Scattering.PassiveNonResonance2D.eq_zero_of_lsOp2D_eq_self_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PassiveNonResonance2D.eq_zero_of_lsOp2D_eq_self_of_passive

/-- info: 'MathlibExt.Analysis.Scattering.PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive

/-- info: 'MathlibExt.Analysis.Scattering.PassiveNonResonance2D.existsUnique_lippmannSchwinger2D_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PassiveNonResonance2D.existsUnique_lippmannSchwinger2D_of_passive
