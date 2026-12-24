/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalDiffeo3D

/-!
# Axiom Verification for `LocalDiffeo3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.LocalDiffeo3D.exists_inverse_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.LocalDiffeo3D.exists_inverse_of_small

/-- info: 'MathlibExt.Analysis.Scattering.LocalDiffeo3D.exists_global_diffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.LocalDiffeo3D.exists_global_diffeo
