/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapA10Window3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CapA10Window3D`
-/

namespace MathlibExtTest.CapA10Window3D

open MathlibExt.Analysis.Scattering.CapA10Window3D

/--
info: 'MathlibExt.Analysis.Scattering.CapA10Window3D.capBFw_capRead_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capBFw_capRead_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CapA10Window3D.inner_symPair_eq_symBil'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_symPair_eq_symBil

end MathlibExtTest.CapA10Window3D
