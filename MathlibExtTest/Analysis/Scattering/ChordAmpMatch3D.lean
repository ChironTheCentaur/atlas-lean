/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordAmpMatch3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordAmpMatch3D`

* Axiom guards for every theorem of the module.
-/

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordAmpMatch3D.chartAmp_fwd'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordAmpMatch3D.chartAmp_fwd

/--
info: 'MathlibExt.Analysis.Scattering.ChordAmpMatch3D.chartAmp_bwd'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordAmpMatch3D.chartAmp_bwd

/--
info: 'MathlibExt.Analysis.Scattering.ChordAmpMatch3D.inner_clm_integral'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordAmpMatch3D.inner_clm_integral

/--
info: 'MathlibExt.Analysis.Scattering.ChordAmpMatch3D.projP_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordAmpMatch3D.projP_sum

/--
info: 'MathlibExt.Analysis.Scattering.ChordAmpMatch3D.entry_eq_ampEntry'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ChordAmpMatch3D.entry_eq_ampEntry
