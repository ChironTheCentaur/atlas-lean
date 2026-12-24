/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlowChordAverage

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.FlowChordAverage

/--
info: 'MathlibExt.Analysis.Scattering.FlowChordAverage.visitTime_flow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms visitTime_flow

/--
info: 'MathlibExt.Analysis.Scattering.FlowChordAverage.setIntegral_chord_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setIntegral_chord_le
