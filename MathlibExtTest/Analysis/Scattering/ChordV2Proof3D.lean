/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordV2Proof3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordV2Proof3D`

* An `example`: `v2` proves `V2Statement` exactly as stated in `VecThinCapHybrid3D`.
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.ChordV2Proof3D

example : V2Statement := v2

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordV2Proof3D.dir_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordV2Proof3D.dir_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordV2Proof3D.exists_consts'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordV2Proof3D.exists_consts

/--
info: 'MathlibExt.Analysis.Scattering.ChordV2Proof3D.kernel_form'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordV2Proof3D.kernel_form

/--
info: 'MathlibExt.Analysis.Scattering.ChordV2Proof3D.v2_of_kernelReg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordV2Proof3D.v2_of_kernelReg

/--
info: 'MathlibExt.Analysis.Scattering.ChordV2Proof3D.v2'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordV2Proof3D.v2
